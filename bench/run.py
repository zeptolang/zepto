#!/usr/bin/env python3
"""
bench/run.py - Real-service correctness & performance benchmark runner for Zepto.

Compares two Zepto compilers (--a baseline vs --b candidate) across the service
suite in bench/services/:
  1. Compiles each service with both compilers (records compile time & binary size;
     if --b rejects an unsupported feature, records exact compiler error and continues).
  2. Runs a full functional correctness check against both binaries in fresh empty
     data directories; any mismatch stops benchmarking that service and reports a bug.
  3. Seeds a prepared dataset through each service's own HTTP routes (--rows, default 10000).
  4. Runs N alternating repeats (default 5) under the same CPU limit, measuring:
     - Closed-loop max RPS & latency (p50, p99, p99.9, max)
     - Open-loop latency at 50% and 80% of max RPS (coordinated-omission-free)
     - Peak memory (RSS), CPU ms per 1,000 requests, start-up time, data file size
  5. Outputs results.json and a concise Markdown table with per-service b/a ratios
     and geometric means.

Python 3.9+ stdlib only. Zero external dependencies.
"""
from __future__ import annotations

import argparse
import atexit
import concurrent.futures
import ctypes
import datetime
import fnmatch
import http.client
import http.server
import json
import math
import os
import re
import shlex
import shutil
import signal
import socket
import statistics
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
from typing import Any, Dict, List, Optional, Tuple

BENCH_DIR = os.path.dirname(os.path.abspath(__file__))
SERVICES_DIR = os.path.join(BENCH_DIR, "services")
LOAD_C = os.path.join(BENCH_DIR, "load.c")

_ACTIVE_PROCS: List[subprocess.Popen] = []
_ACTIVE_TMPDIRS: List[str] = []
_ACTIVE_SERVERS: List[http.server.ThreadingHTTPServer] = []


def _cleanup_all() -> None:
    for srv in list(_ACTIVE_SERVERS):
        try:
            srv.shutdown()
            srv.server_close()
        except Exception:
            pass
    _ACTIVE_SERVERS.clear()
    for p in list(_ACTIVE_PROCS):
        if p.poll() is None:
            try:
                p.terminate()
                p.wait(timeout=2.0)
            except Exception:
                try:
                    p.kill()
                    p.wait(timeout=2.0)
                except Exception:
                    pass
    _ACTIVE_PROCS.clear()
    for d in list(_ACTIVE_TMPDIRS):
        shutil.rmtree(d, ignore_errors=True)
    _ACTIVE_TMPDIRS.clear()


atexit.register(_cleanup_all)


def _sig_handler(signum: int, _frame: Any) -> None:
    _cleanup_all()
    sys.exit(128 + signum)


signal.signal(signal.SIGINT, _sig_handler)
signal.signal(signal.SIGTERM, _sig_handler)


# ---------------- Platform process CPU & RSS helpers ----------------

if sys.platform == "darwin":
    _LIBC = ctypes.CDLL("/usr/lib/libSystem.B.dylib")

    class _ProcTaskInfo(ctypes.Structure):
        _fields_ = [
            ("pti_virtual_size", ctypes.c_uint64),
            ("pti_resident_size", ctypes.c_uint64),
            ("pti_total_user", ctypes.c_uint64),
            ("pti_total_system", ctypes.c_uint64),
            ("pti_threads_user", ctypes.c_uint64),
            ("pti_threads_system", ctypes.c_uint64),
            ("pti_policy", ctypes.c_int32),
            ("pti_faults", ctypes.c_int32),
            ("pti_pageins", ctypes.c_int32),
            ("pti_cow_faults", ctypes.c_int32),
            ("pti_messages_sent", ctypes.c_int32),
            ("pti_messages_received", ctypes.c_int32),
            ("pti_syscalls_mach", ctypes.c_int32),
            ("pti_syscalls_unix", ctypes.c_int32),
            ("pti_csw", ctypes.c_int32),
            ("pti_threadnum", ctypes.c_int32),
            ("pti_numrunning", ctypes.c_int32),
            ("pti_priority", ctypes.c_int32),
        ]

    class _MachTimebase(ctypes.Structure):
        _fields_ = [("numer", ctypes.c_uint32), ("denom", ctypes.c_uint32)]

    _TB = _MachTimebase()
    _LIBC.mach_timebase_info(ctypes.byref(_TB))
    _MACH_TO_MS = (_TB.numer / _TB.denom) / 1e6
else:
    _CLK_TCK = float(os.sysconf("SC_CLK_TCK"))


def proc_cpu_ms(pid: int) -> float:
    """Return process user+system CPU time in milliseconds."""
    if sys.platform == "darwin":
        info = _ProcTaskInfo()
        ret = _LIBC.proc_pidinfo(pid, 4, 0, ctypes.byref(info), ctypes.sizeof(info))
        if ret == ctypes.sizeof(info):
            return (info.pti_total_user + info.pti_total_system) * _MACH_TO_MS
        return 0.0
    try:
        raw = open(f"/proc/{pid}/stat", "r").read()
        rparen = raw.rfind(")")
        fields = raw[rparen + 2:].split()
        utime = int(fields[11])
        stime = int(fields[12])
        return (utime + stime) * 1000.0 / _CLK_TCK
    except Exception:
        return 0.0


def proc_peak_rss_kb_live(pid: int) -> int:
    """Read live peak RSS (VmHWM on Linux; resident size fallback on macOS)."""
    if sys.platform.startswith("linux"):
        try:
            for line in open(f"/proc/{pid}/status"):
                if line.startswith("VmHWM:"):
                    return int(line.split()[1])
        except Exception:
            return 0
    if sys.platform == "darwin":
        info = _ProcTaskInfo()
        ret = _LIBC.proc_pidinfo(pid, 4, 0, ctypes.byref(info), ctypes.sizeof(info))
        if ret == ctypes.sizeof(info):
            return int(info.pti_resident_size // 1024)
    return 0


def stop_server_and_rusage(proc: subprocess.Popen) -> Tuple[int, float]:
    """Terminate server cleanly and return (peak_rss_kb, total_cpu_ms)."""
    live_rss = proc_peak_rss_kb_live(proc.pid)
    peak_rss_kb = live_rss
    cpu_ms = 0.0
    if proc.poll() is None:
        try:
            proc.terminate()
        except Exception:
            pass
    deadline = time.monotonic() + 3.0
    ru = None
    while True:
        try:
            wpid, _status, rusage = os.wait4(proc.pid, os.WNOHANG)
            if wpid == proc.pid:
                ru = rusage
                proc.returncode = 0
                break
        except ChildProcessError:
            break
        if time.monotonic() >= deadline:
            try:
                proc.kill()
            except Exception:
                pass
            try:
                _, _, ru = os.wait4(proc.pid, 0)
                proc.returncode = -9
            except ChildProcessError:
                pass
            break
        time.sleep(0.01)
    if proc in _ACTIVE_PROCS:
        _ACTIVE_PROCS.remove(proc)
    if ru is not None:
        ru_rss = int(ru.ru_maxrss // 1024) if sys.platform == "darwin" else int(ru.ru_maxrss)
        if sys.platform.startswith("linux"):
            # On Linux, wait4 ru_maxrss inherits the forked parent's RSS prior to execve;
            # /proc/<pid>/status VmHWM is reset on execve and gives the exact child peak RSS.
            if peak_rss_kb == 0:
                peak_rss_kb = ru_rss
        else:
            peak_rss_kb = max(peak_rss_kb, ru_rss)
        cpu_ms = (ru.ru_utime + ru.ru_stime) * 1000.0
    return peak_rss_kb, cpu_ms


def dir_size_bytes(path: str) -> int:
    total = 0
    if not os.path.isdir(path):
        return 0
    for dp, _, fns in os.walk(path):
        for fn in fns:
            fp = os.path.join(dp, fn)
            try:
                total += os.path.getsize(fp)
            except OSError:
                pass
    return total


def pick_free_port() -> int:
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    s.bind(("127.0.0.1", 0))
    port = s.getsockname()[1]
    s.close()
    return port


# ---------------- Local Mock HTTP Server for fetch() services ----------------

class _MockHandler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    disable_nagle_algorithm = True
    routes_cfg: Dict[str, Any] = {}

    def log_message(self, _fmt: str, *_args: Any) -> None:
        pass

    def _send_bytes(self, status: int, ctype: str, data: bytes) -> None:
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Connection", "keep-alive")
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self) -> None:
        parsed = urllib.parse.urlsplit(self.path)
        qs = urllib.parse.parse_qs(parsed.query)
        if parsed.path == "/quote":
            sym = qs.get("symbol", ["ZPT"])[0]
            price = 42.5 + (sum(ord(c) for c in sym) % 100) * 0.25
            body = json.dumps({"symbol": sym, "price": price, "volume": 1000}).encode()
            self._send_bytes(200, "application/json", body)
            return
        entry = self.routes_cfg.get(parsed.path)
        if entry is not None:
            status = int(entry.get("status", 200))
            ctype = entry.get("type", "application/json")
            body = entry.get("body", "{}").encode()
            self._send_bytes(status, ctype, body)
            return
        self._send_bytes(404, "application/json", b'{"error":"not found"}')

    def do_POST(self) -> None:
        cl = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(cl) if cl > 0 else b""
        parsed = urllib.parse.urlsplit(self.path)
        if parsed.path == "/echo":
            self._send_bytes(200, "text/plain", body)
            return
        self._send_bytes(200, "application/json", b'{"ok":true}')


class _MockServer(http.server.ThreadingHTTPServer):
    request_queue_size = 256
    allow_reuse_address = True


def start_mock_server(cfg: Dict[str, Any], load_bin: Optional[str] = None, cpus: int = 1) -> Tuple[Any, str]:
    if load_bin and not cfg.get("routes"):
        cmd = [load_bin, "--host", "127.0.0.1", "--mock-port", "0"]
        if sys.platform.startswith("linux") and shutil.which("taskset"):
            ncpu = os.cpu_count() or 2
            if ncpu > cpus:
                cmd = ["taskset", "-c", str(min(cpus, ncpu - 1))] + cmd
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        _ACTIVE_PROCS.append(proc)
        line = proc.stdout.readline().strip() if proc.stdout else ""
        if not line.startswith("MOCK_READY "):
            stop_server_and_rusage(proc)
            raise RuntimeError(f"C mock server failed to start: {line!r}")
        port = int(line.split()[1])
        return proc, f"http://127.0.0.1:{port}"

    class Handler(_MockHandler):
        routes_cfg = cfg.get("routes", {})

    srv = _MockServer(("127.0.0.1", 0), Handler)
    srv.daemon_threads = True
    port = srv.server_address[1]
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    _ACTIVE_SERVERS.append(srv)
    return srv, f"http://127.0.0.1:{port}"


def stop_mock_server(srv: Any) -> None:
    if srv is None:
        return
    if isinstance(srv, subprocess.Popen):
        stop_server_and_rusage(srv)
        return
    try:
        srv.shutdown()
        srv.server_close()
    except Exception:
        pass
    if srv in _ACTIVE_SERVERS:
        _ACTIVE_SERVERS.remove(srv)


# ---------------- Compiler wrapper (host + optional dx cross-compile) ----------------

def is_elf_binary(path: str) -> bool:
    try:
        with open(path, "rb") as f:
            return f.read(4) == b"\x7fELF"
    except OSError:
        return False


def find_dx() -> Optional[str]:
    cand = os.path.abspath(os.path.join(BENCH_DIR, "..", "..", "bin", "dx"))
    if os.path.isfile(cand) and os.access(cand, os.X_OK):
        return cand
    return None


def parse_env_list(items: List[str]) -> Dict[str, str]:
    out: Dict[str, str] = {}
    for item in items:
        if "=" in item:
            k, v = item.split("=", 1)
            out[k] = v
    return out


def compile_service(
    compiler: str,
    extra_args: List[str],
    extra_env: Dict[str, str],
    use_dx: bool,
    src_path: str,
    out_path: str,
    dx_path: Optional[str],
) -> Dict[str, Any]:
    """Compile a Zepto service and return dict with ok, compile_ms, binary_bytes, error."""
    src_abs = os.path.abspath(src_path)
    compiler_abs = os.path.abspath(compiler) if os.path.exists(compiler) else compiler

    if use_dx:
        if not dx_path:
            return {"ok": False, "compile_ms": 0.0, "binary_bytes": 0, "error": "dx not found for cross-build"}
        c_out = f"/tmp/zbench-out-{os.getpid()}-{threading.get_ident()}-{int(time.time()*1e6)}"
        env_prefix = dict(extra_env)
        if sys.platform == "darwin":
            if "--native" in extra_args or env_prefix.get("ZEPTO_NATIVE", "") not in ("", "0"):
                env_prefix.setdefault("ZEPTO_TARGET", "darwin/arm64")
            else:
                env_prefix.setdefault("GOOS", "darwin")
                env_prefix.setdefault("GOARCH", "arm64")
                env_prefix.setdefault("CGO_ENABLED", "0")
        cmd_list = [compiler_abs, "build"] + list(extra_args) + [src_abs, "-o", c_out]
        py_inline = (
            "import os, subprocess, sys, time, json; "
            "env = os.environ.copy(); env.update(json.loads(sys.argv[1])); "
            "cmd = json.loads(sys.argv[2]); "
            "t0 = time.monotonic(); p = subprocess.run(cmd, env=env, capture_output=True, text=True); "
            "dt = (time.monotonic() - t0) * 1000.0; "
            "print(json.dumps({'rc': p.returncode, 'ms': dt, 'stderr': p.stderr, 'stdout': p.stdout}))"
        )
        proc = subprocess.run(
            [dx_path, "python3", "-c", py_inline, json.dumps(env_prefix), json.dumps(cmd_list)],
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0 or not proc.stdout.strip():
            subprocess.run([dx_path, "rm", "-f", c_out], capture_output=True)
            return {
                "ok": False,
                "compile_ms": 0.0,
                "binary_bytes": 0,
                "error": (proc.stderr or proc.stdout or f"dx exit {proc.returncode}").strip(),
            }
        info = json.loads(proc.stdout.strip().splitlines()[-1])
        if info["rc"] != 0:
            subprocess.run([dx_path, "rm", "-f", c_out], capture_output=True)
            err = (info["stderr"] or info["stdout"] or f"exit {info['rc']}").strip()
            return {
                "ok": False,
                "compile_ms": round(info["ms"], 2),
                "binary_bytes": 0,
                "error": err.splitlines()[0] if err else f"exit {info['rc']}",
                "error_full": err,
                "exit_code": info["rc"],
            }
        # Copy binary back to host and delete container temp file
        with open(out_path, "wb") as f:
            cp = subprocess.run([dx_path, "cat", c_out], stdout=f, stderr=subprocess.PIPE)
        subprocess.run([dx_path, "rm", "-f", c_out], capture_output=True)
        if cp.returncode != 0:
            return {"ok": False, "compile_ms": round(info["ms"], 2), "binary_bytes": 0, "error": "failed copying binary from dx"}
        os.chmod(out_path, 0o755)
        return {
            "ok": True,
            "compile_ms": round(info["ms"], 2),
            "binary_bytes": os.path.getsize(out_path),
            "error": None,
        }

    # Direct compilation on current platform
    if os.path.exists(out_path):
        try:
            os.unlink(out_path)
        except OSError:
            pass
    env = os.environ.copy()
    env.update(extra_env)
    cmd = [compiler_abs, "build"] + list(extra_args) + [src_abs, "-o", out_path]
    t0 = time.monotonic()
    p = subprocess.run(cmd, env=env, capture_output=True, text=True)
    dt_ms = (time.monotonic() - t0) * 1000.0
    if p.returncode != 0:
        err = (p.stderr or p.stdout or f"exit {p.returncode}").strip()
        return {
            "ok": False,
            "compile_ms": round(dt_ms, 2),
            "binary_bytes": 0,
            "error": err.splitlines()[0] if err else f"exit {p.returncode}",
            "error_full": err,
            "exit_code": p.returncode,
        }
    return {
        "ok": True,
        "compile_ms": round(dt_ms, 2),
        "binary_bytes": os.path.getsize(out_path),
        "error": None,
    }


def compile_load_binary(out_path: str) -> str:
    cc = "clang" if sys.platform == "darwin" else (shutil.which("gcc") or shutil.which("cc") or "cc")
    cmd = [cc, "-O2", "-Wall", "-Wextra", "-pthread", "-o", out_path, LOAD_C, "-lm"]
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"Failed to compile load.c:\n{p.stderr}")
    return out_path


# ---------------- Scenario template rendering & HTTP helpers ----------------

_PADS = {
    "pad_1k": "a" * 1024,
    "pad_4k": "a" * 4096,
    "pad_16k": "a" * 16384,
    "pad_32k": "a" * 32768,
    "pad_64k": "a" * 65536,
    "pad_128k": "a" * 131072,
    "pad_256k": "a" * 262144,
}


def subst_str(s: str, ctx: Dict[str, Any]) -> str:
    if "${" not in s:
        return s

    def repl(m: re.Match) -> str:
        k = m.group(1)
        if k in ctx:
            return str(ctx[k])
        if k in _PADS:
            return _PADS[k]
        return m.group(0)

    return re.sub(r"\$\{([A-Za-z0-9_]+)\}", repl, s)


def subst_obj(obj: Any, ctx: Dict[str, Any]) -> Any:
    if isinstance(obj, str):
        # Exact int substitution if entire string is "${i}" or "${id}" and key is int
        m = re.fullmatch(r"\$\{([A-Za-z0-9_]+)\}", obj)
        if m and m.group(1) in ctx and isinstance(ctx[m.group(1)], (int, float, bool)):
            return ctx[m.group(1)]
        return subst_str(obj, ctx)
    if isinstance(obj, list):
        return [subst_obj(x, ctx) for x in obj]
    if isinstance(obj, dict):
        return {subst_str(k, ctx): subst_obj(v, ctx) for k, v in obj.items()}
    return obj


def build_body_and_headers(spec: Dict[str, Any], ctx: Dict[str, Any]) -> Tuple[bytes, Dict[str, str]]:
    hdrs: Dict[str, str] = {}
    for k, v in spec.get("headers", {}).items():
        hdrs[k] = subst_str(str(v), ctx)
    body = b""
    if "json" in spec:
        payload = subst_obj(spec["json"], ctx)
        body = json.dumps(payload, separators=(",", ":")).encode("utf-8")
        hdrs.setdefault("Content-Type", "application/json")
    elif "json_items" in spec:
        ji = spec["json_items"]
        count = int(ji["count"])
        tmpl = ji["template"]
        arr = []
        for idx in range(count):
            c2 = dict(ctx)
            c2["i"] = idx
            c2["i_mod10"] = idx % 10
            c2["i_mod100"] = idx % 100
            arr.append(subst_obj(tmpl, c2))
        body = json.dumps(arr, separators=(",", ":")).encode("utf-8")
        hdrs.setdefault("Content-Type", "application/json")
    elif "json_batch" in spec:
        jb = spec["json_batch"]
        count = int(jb["count"])
        key = jb["key"]
        tmpl = jb["template"]
        base_idx = int(ctx.get("batch_offset", 0))
        arr = []
        for idx in range(count):
            gidx = base_idx + idx
            c2 = dict(ctx)
            c2["j"] = idx
            c2["g"] = gidx
            c2["g_time"] = 1700000000 + gidx * 60
            c2["g_val"] = round(15.0 + (gidx % 100) * 0.5, 2)
            arr.append(subst_obj(tmpl, c2))
        body = json.dumps({key: arr}, separators=(",", ":")).encode("utf-8")
        hdrs.setdefault("Content-Type", "application/json")
    elif "csv_batch" in spec:
        cb = spec["csv_batch"]
        count = int(cb["count"])
        base_idx = int(ctx.get("batch_offset", 0))
        lines = [cb["header"]]
        row_tmpl = cb["row"]
        for idx in range(count):
            gidx = base_idx + idx
            c2 = dict(ctx)
            c2["j"] = idx
            c2["g"] = gidx
            c2["g_mod10"] = gidx % 10
            c2["g_day"] = f"{(gidx % 28) + 1:02d}"
            c2["g_month"] = f"{(gidx % 12) + 1:02d}"
            lines.append(subst_str(row_tmpl, c2))
        body = ("\n".join(lines) + "\n").encode("utf-8")
        hdrs.setdefault("Content-Type", "text/csv")
    elif "form" in spec:
        pairs: List[Tuple[str, str]] = []
        for k, v in spec["form"].items():
            if isinstance(v, list):
                for item in v:
                    pairs.append((k, subst_str(str(item), ctx)))
            else:
                pairs.append((k, subst_str(str(v), ctx)))
        body = urllib.parse.urlencode(pairs).encode("utf-8")
        hdrs.setdefault("Content-Type", "application/x-www-form-urlencoded")
    elif "multipart" in spec:
        mp = spec["multipart"]
        boundary = "----ZeptoBenchBoundary7MA4YWxkTrZu0gW"
        parts: List[bytes] = []
        for k, v in mp.get("fields", {}).items():
            val = subst_str(str(v), ctx)
            parts.append(
                f"--{boundary}\r\n"
                f'Content-Disposition: form-data; name="{k}"\r\n\r\n'
                f"{val}\r\n".encode("utf-8")
            )
        for fl in mp.get("files", []):
            pat = fl.get("pattern", "0123456789abcdef").encode("utf-8")
            nbytes = int(fl.get("bytes", 1024))
            reps = (nbytes + len(pat) - 1) // len(pat)
            fdata = (pat * reps)[:nbytes]
            parts.append(
                f"--{boundary}\r\n"
                f'Content-Disposition: form-data; name="{fl["field"]}"; filename="{fl["filename"]}"\r\n'
                f'Content-Type: {fl.get("content_type", "application/octet-stream")}\r\n\r\n'.encode("utf-8")
                + fdata
                + b"\r\n"
            )
        parts.append(f"--{boundary}--\r\n".encode("utf-8"))
        body = b"".join(parts)
        hdrs["Content-Type"] = f"multipart/form-data; boundary={boundary}"
    elif "body_repeat" in spec:
        br = spec["body_repeat"]
        pat = br.get("pattern", "abcdefgh01234567").encode("utf-8")
        nbytes = int(br.get("bytes", 1024))
        reps = (nbytes + len(pat) - 1) // len(pat)
        body = (pat * reps)[:nbytes]
        hdrs.setdefault("Content-Type", br.get("content_type", "text/plain"))
    elif "body" in spec:
        body = subst_str(str(spec["body"]), ctx).encode("utf-8")
        hdrs.setdefault("Content-Type", "text/plain")
    return body, hdrs


def format_raw_http(method: str, path: str, headers: Dict[str, str], body: bytes) -> bytes:
    lines = [f"{method} {path} HTTP/1.1", "Host: 127.0.0.1", "Connection: keep-alive"]
    has_cl = False
    for k, v in headers.items():
        if k.lower() == "content-length":
            has_cl = True
        lines.append(f"{k}: {v}")
    if body or method in ("POST", "PUT", "PATCH"):
        if not has_cl:
            lines.append(f"Content-Length: {len(body)}")
    return ("\r\n".join(lines) + "\r\n\r\n").encode("utf-8") + body


def _read_stderr_tail(path: str, max_bytes: int = 4096) -> str:
    try:
        with open(path, "rb") as f:
            f.seek(0, os.SEEK_END)
            size = f.tell()
            f.seek(max(0, size - max_bytes))
            return f.read().decode("utf-8", errors="replace").strip()
    except OSError:
        return ""


def start_server(
    binary: str,
    port: int,
    data_dir: str,
    scenario: Dict[str, Any],
    cpus: int,
    upstream_url: Optional[str] = None,
) -> Tuple[subprocess.Popen, float]:
    """Start Zepto service binary, wait until ready, return (proc, startup_ms)."""
    os.makedirs(data_dir, exist_ok=True)
    cmd = [binary, str(port), data_dir]
    if upstream_url and scenario.get("mock_server", {}).get("pass_arg", True):
        cmd.append(upstream_url)

    env = os.environ.copy()
    env["GOMAXPROCS"] = str(max(1, cpus))
    for k, v in scenario.get("env", {}).items():
        env[k] = str(v)
    if upstream_url and scenario.get("mock_server", {}).get("env"):
        env[scenario["mock_server"]["env"]] = upstream_url

    if sys.platform.startswith("linux") and shutil.which("taskset"):
        cpu_spec = "0" if cpus <= 1 else f"0-{cpus - 1}"
        cmd = ["taskset", "-c", cpu_spec] + cmd

    health_path = scenario.get("health", "/health")
    health_any = bool(scenario.get("health_any_status", False))

    stderr_path = os.path.join(os.path.dirname(os.path.abspath(data_dir)), os.path.basename(data_dir) + ".stderr")
    stderr_f = open(stderr_path, "wb")
    t0 = time.monotonic()
    try:
        proc = subprocess.Popen(cmd, env=env, stdout=subprocess.DEVNULL, stderr=stderr_f)
    finally:
        stderr_f.close()
    _ACTIVE_PROCS.append(proc)

    deadline = t0 + 15.0
    last_err = ""
    while time.monotonic() < deadline:
        if proc.poll() is not None:
            stderr = _read_stderr_tail(stderr_path, 400)
            raise RuntimeError(f"Server exited early (rc={proc.returncode}): {stderr}")
        try:
            conn = http.client.HTTPConnection("127.0.0.1", port, timeout=1.0)
            conn.request("GET", health_path)
            resp = conn.getresponse()
            resp.read()
            conn.close()
            if resp.status == 200 or (health_any and resp.status < 500):
                startup_ms = (time.monotonic() - t0) * 1000.0
                return proc, startup_ms
            last_err = f"HTTP {resp.status}"
        except Exception as e:
            last_err = str(e)
            time.sleep(0.002)
    stop_server_and_rusage(proc)
    stderr = _read_stderr_tail(stderr_path, 400)
    raise RuntimeError(f"Server did not become ready on 127.0.0.1:{port}{health_path} within 15s (last_err={last_err!r}, stderr={stderr!r})")


def http_call(
    conn: http.client.HTTPConnection,
    method: str,
    path: str,
    headers: Dict[str, str],
    body: bytes,
) -> Tuple[int, Dict[str, List[str]], bytes]:
    hdrs = dict(headers)
    if body or method in ("POST", "PUT", "PATCH"):
        hdrs["Content-Length"] = str(len(body))
    conn.request(method, path, body=body if body else None, headers=hdrs)
    resp = conn.getresponse()
    data = resp.read()
    rmap: Dict[str, List[str]] = {}
    for k, v in resp.getheaders():
        rmap.setdefault(k.lower(), []).append(v)
    return resp.status, rmap, data


def make_isbn13(idx: int) -> str:
    base = f"9780{idx:08d}"
    total = sum(int(c) * (1 if j % 2 == 0 else 3) for j, c in enumerate(base))
    chk = (10 - (total % 10)) % 10
    return base + str(chk)


def run_setup(
    port: int,
    scenario: Dict[str, Any],
    rows: int,
    correctness_mode: bool,
) -> Tuple[Dict[str, Any], List[Tuple[str, int, Dict[str, List[str]], bytes]]]:
    """Execute scenario setup steps. Returns (context_vars, recorded_responses_if_correctness)."""
    ctx: Dict[str, Any] = {}
    recorded: List[Tuple[str, int, Dict[str, List[str]], bytes]] = []
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=30.0)
    try:
        for step_idx, step in enumerate(scenario.get("setup", [])):
            method = step["method"]
            expect = step.get("expect_status", [200, 201, 204])
            if isinstance(expect, int):
                expect = [expect]

            rep_spec = step.get("repeat")
            if rep_spec is None:
                path = subst_str(step["path"], ctx)
                body, hdrs = build_body_and_headers(step, ctx)
                status, rhdrs, rdata = http_call(conn, method, path, hdrs, body)
                if status not in expect:
                    raise RuntimeError(
                        f"Setup step {step_idx} ({method} {path}) got {status}, expected {expect}: {rdata[:300]!r}"
                    )
                if correctness_mode:
                    recorded.append((f"setup[{step_idx}] {method} {step['path']}", status, rhdrs, rdata))
                if "save_json" in step:
                    parsed = json.loads(rdata.decode("utf-8"))
                    for var_name, field_path in step["save_json"].items():
                        val = parsed
                        for part in str(field_path).split("."):
                            val = val[int(part)] if isinstance(val, list) else val[part]
                        ctx[var_name] = val
            else:
                if correctness_mode:
                    n = int(step.get("correctness_repeat", 20))
                elif rep_spec == "rows":
                    cap = step.get("max_rows")
                    batch = int(step.get("batch_size", 1))
                    target_rows = min(rows, int(cap)) if cap is not None else rows
                    n = max(1, (target_rows + batch - 1) // batch)
                else:
                    n = int(rep_spec)

                batch = int(step.get("batch_size", 1))
                parallel = (not correctness_mode) and bool(step.get("parallel", True)) and n >= 32
                ids: List[int] = []

                def do_one(idx: int, c_local: http.client.HTTPConnection) -> Tuple[int, Dict[str, List[str]], bytes, Optional[int]]:
                    c2 = dict(ctx)
                    c2["i"] = idx
                    c2["i1"] = idx + 1
                    c2["mod10"] = idx % 10
                    c2["mod20"] = idx % 20
                    c2["mod50"] = idx % 50
                    c2["day"] = f"{(idx % 28) + 1:02d}"
                    c2["month"] = f"{(idx % 12) + 1:02d}"
                    c2["hour"] = f"{7 + (idx % 12):02d}"
                    c2["hour_end"] = f"{8 + (idx % 12):02d}"
                    c2["isbn13"] = make_isbn13(idx)
                    d_off = datetime.date(2031, 1, 1) + datetime.timedelta(days=idx // 2)
                    c2["slot_date"] = d_off.isoformat()
                    sh = 9 if (idx % 2 == 0) else 11
                    c2["slot_start"] = f"{d_off.isoformat()}T{sh:02d}:00"
                    c2["slot_end"] = f"{d_off.isoformat()}T{sh + 1:02d}:00"
                    c2["batch_offset"] = idx * batch
                    p = subst_str(step["path"], c2)
                    b, h = build_body_and_headers(step, c2)
                    st, rh, rd = http_call(c_local, method, p, h, b)
                    if st not in expect:
                        raise RuntimeError(
                            f"Setup repeat {step_idx}[{idx}] ({method} {p}) got {st}, expected {expect}: {rd[:300]!r}"
                        )
                    rid = None
                    if ("save_first_id" in step or "save_last_id" in step) and rd:
                        try:
                            j = json.loads(rd.decode("utf-8"))
                            if isinstance(j, list) and j and isinstance(j[0], dict) and "id" in j[0]:
                                rid = j[0]["id"]
                            elif isinstance(j, dict) and "id" in j:
                                rid = j["id"]
                        except Exception:
                            pass
                    return st, rh, rd, rid

                if parallel:
                    # Run first item sequentially to guarantee deterministic first_id if needed
                    st0, _rh0, _rd0, rid0 = do_one(0, conn)
                    if rid0 is not None:
                        ids.append(rid0)
                    rem = n - 1
                    workers = min(64, max(1, rem))
                    chunk = (rem + workers - 1) // workers

                    def worker_fn(start_i: int, end_i: int) -> List[int]:
                        wconn = http.client.HTTPConnection("127.0.0.1", port, timeout=60.0)
                        wids: List[int] = []
                        try:
                            for ii in range(start_i, end_i):
                                _, _, _, r_id = do_one(ii, wconn)
                                if r_id is not None:
                                    wids.append(r_id)
                        finally:
                            wconn.close()
                        return wids

                    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
                        futs = []
                        for w in range(workers):
                            s_i = 1 + w * chunk
                            e_i = min(n, s_i + chunk)
                            if s_i < e_i:
                                futs.append(ex.submit(worker_fn, s_i, e_i))
                        for f in futs:
                            ids.extend(f.result())
                else:
                    for idx in range(n):
                        st, rh, rd, rid = do_one(idx, conn)
                        if rid is not None:
                            ids.append(rid)
                        if correctness_mode and idx < 3:
                            recorded.append((f"setup[{step_idx}][{idx}] {method} {step['path']}", st, rh, rd))

                if ids:
                    if "save_first_id" in step:
                        ctx[step["save_first_id"]] = min(ids) if all(isinstance(x, int) for x in ids) else ids[0]
                    if "save_last_id" in step:
                        ctx[step["save_last_id"]] = max(ids) if all(isinstance(x, int) for x in ids) else ids[-1]
                ctx[f"seeded_count_{step_idx}"] = n
    finally:
        conn.close()
    return ctx, recorded


def normalize_json(obj: Any, ignore_fields: set) -> Any:
    if isinstance(obj, dict):
        out = {}
        for k, v in obj.items():
            if k in ignore_fields:
                if v is None:
                    out[k] = None
                elif isinstance(v, bool):
                    out[k] = "<VOLATILE_BOOL>"
                elif isinstance(v, (int, float)):
                    out[k] = "<VOLATILE_NUM>"
                elif isinstance(v, str):
                    out[k] = "<VOLATILE_STR>" if len(v) > 0 else ""
                else:
                    out[k] = "<VOLATILE>"
            else:
                out[k] = normalize_json(v, ignore_fields)
        return out
    if isinstance(obj, list):
        return [normalize_json(x, ignore_fields) for x in obj]
    return obj


def normalize_response(
    status: int,
    headers: Dict[str, List[str]],
    body: bytes,
    scenario: Dict[str, Any],
) -> Dict[str, Any]:
    ct_raw = headers.get("content-type", [""])[0]
    ct_base = ct_raw.split(";")[0].strip().lower()
    loc = headers.get("location", [""])[0]
    cookies = sorted(headers.get("set-cookie", []))

    ignore_fields = set(scenario.get("ignore_json_fields", []))
    ignore_regexes = scenario.get("ignore_regex", [])

    norm_body: Any
    if ct_base == "application/json" and body:
        try:
            parsed = json.loads(body.decode("utf-8"))
            norm_body = json.dumps(normalize_json(parsed, ignore_fields), sort_keys=True, separators=(",", ":"))
        except Exception:
            norm_body = body.decode("utf-8", errors="replace")
    else:
        txt = body.decode("utf-8", errors="replace")
        for pat in ignore_regexes:
            txt = re.sub(pat, "<VOLATILE>", txt)
        norm_body = txt

    return {
        "status": status,
        "content_type": ct_base,
        "location": loc,
        "set_cookie": cookies if scenario.get("check_cookies", False) else [],
        "body": norm_body,
    }


def expand_load_requests(scenario: Dict[str, Any], ctx: Dict[str, Any]) -> List[Tuple[int, int, bytes]]:
    """Return list of (weight, is_head, raw_http_bytes) for load.c."""
    out: List[Tuple[int, int, bytes]] = []
    for req in scenario["requests"]:
        weight = int(req.get("weight", 1))
        method = req["method"]
        is_head = 1 if method.upper() == "HEAD" else 0
        if "id_range" in req:
            lo_k, hi_k = req["id_range"]
            lo = int(ctx[lo_k])
            hi = int(ctx[hi_k])
            samples = min(int(req.get("samples", 32)), max(1, hi - lo + 1))
            w_each = max(1, (weight * 100) // samples)
            for s in range(samples):
                if samples == 1:
                    val = lo
                else:
                    val = lo + (s * (hi - lo)) // (samples - 1)
                c2 = dict(ctx)
                c2["id_sample"] = val
                path = subst_str(req["path"], c2)
                body, hdrs = build_body_and_headers(req, c2)
                out.append((w_each, is_head, format_raw_http(method, path, hdrs, body)))
        elif "sample_count" in req:
            sc_n = int(req["sample_count"])
            samples = min(int(req.get("samples", 32)), max(1, sc_n))
            w_each = max(1, (weight * 100) // samples)
            for s in range(samples):
                val = (s * sc_n) // samples
                c2 = dict(ctx)
                c2["sample"] = val
                path = subst_str(req["path"], c2)
                body, hdrs = build_body_and_headers(req, c2)
                out.append((w_each, is_head, format_raw_http(method, path, hdrs, body)))
        else:
            path = subst_str(req["path"], ctx)
            body, hdrs = build_body_and_headers(req, ctx)
            out.append((weight * 100, is_head, format_raw_http(method, path, hdrs, body)))
    return out


def write_requests_file(entries: List[Tuple[int, int, bytes]], path: str) -> None:
    with open(path, "wb") as f:
        for w, is_head, raw in entries:
            f.write(f"REQ {w} {is_head} {len(raw)}\n".encode("ascii"))
            f.write(raw)
            f.write(b"\n")


def run_correctness_sequence(
    port: int,
    scenario: Dict[str, Any],
    rows: int,
) -> List[Tuple[str, Dict[str, Any]]]:
    """Run deterministic setup + correctness_extra + every workload request once."""
    ctx, setup_rec = run_setup(port, scenario, rows=rows, correctness_mode=True)
    results: List[Tuple[str, Dict[str, Any]]] = []
    for label, st, rh, rd in setup_rec:
        results.append((label, normalize_response(st, rh, rd, scenario)))

    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=30.0)
    seq = 1
    try:
        # Extra correctness checks
        for idx, req in enumerate(scenario.get("correctness_extra", [])):
            path = subst_str(req["path"], ctx)
            body, hdrs = build_body_and_headers(req, ctx)
            st, rh, rd = http_call(conn, req["method"], path, hdrs, body)
            results.append((f"extra[{idx}] {req['method']} {req['path']}", normalize_response(st, rh, rd, scenario)))

        # Every request template from the workload mix (with deterministic SEQ substitution)
        for idx, req in enumerate(scenario["requests"]):
            c2 = dict(ctx)
            if "id_range" in req:
                c2["id_sample"] = ctx[req["id_range"][0]]
            if "sample_count" in req:
                c2["sample"] = 0
            path = subst_str(req["path"], c2)
            body, hdrs = build_body_and_headers(req, c2)
            seq_str = f"{seq:013d}"
            seq += 1
            path = path.replace("{{SEQ000000}}", seq_str)
            body = body.replace(b"{{SEQ000000}}", seq_str.encode("ascii"))
            hdrs = {k: v.replace("{{SEQ000000}}", seq_str) for k, v in hdrs.items()}
            st, rh, rd = http_call(conn, req["method"], path, hdrs, body)
            allowed = set(scenario.get("expected_status_classes", ["2xx"]))
            cls = f"{st // 100}xx"
            if cls not in allowed:
                raise RuntimeError(
                    f"Workload request[{idx}] ({req['method']} {path}) returned unexpected status {st}: {rd[:300]!r}"
                )
            results.append((f"req[{idx}] {req['method']} {req['path']}", normalize_response(st, rh, rd, scenario)))
    finally:
        conn.close()
    return results


def check_correctness(
    bin_a: str,
    bin_b: str,
    scenario: Dict[str, Any],
    tmpdir: str,
    cpus: int,
    rows: int,
    load_bin: Optional[str] = None,
) -> Dict[str, Any]:
    """Run full correctness gate comparing A and B in fresh empty temp folders."""
    mock_srv = None
    upstream_url = None
    if scenario.get("mock_server"):
        mock_srv, upstream_url = start_mock_server(scenario["mock_server"], load_bin=load_bin, cpus=cpus)

    try:
        outs = {}
        empty_startups = {}
        for tag, binary in (("a", bin_a), ("b", bin_b)):
            port = pick_free_port()
            ddir = os.path.join(tmpdir, f"corr_{tag}")
            proc, st_ms = start_server(binary, port, ddir, scenario, cpus, upstream_url)
            empty_startups[tag] = round(st_ms, 2)
            try:
                outs[tag] = run_correctness_sequence(port, scenario, rows=rows)
            finally:
                stop_server_and_rusage(proc)

        ra, rb = outs["a"], outs["b"]
        if len(ra) != len(rb):
            return {"ok": False, "reason": f"different response counts ({len(ra)} vs {len(rb)})", "empty_startup_ms": empty_startups}
        for (la, va), (lb, vb) in zip(ra, rb):
            if va != vb:
                diff = {}
                for k in ("status", "content_type", "location", "set_cookie", "body"):
                    if va[k] != vb[k]:
                        a_s = str(va[k])
                        b_s = str(vb[k])
                        diff[k] = {"a": a_s[:300], "b": b_s[:300]}
                return {
                    "ok": False,
                    "reason": f"mismatch at {la}",
                    "diff": diff,
                    "empty_startup_ms": empty_startups,
                }
        return {"ok": True, "checks": len(ra), "empty_startup_ms": empty_startups}
    except Exception as e:
        return {"ok": False, "reason": str(e)}
    finally:
        stop_mock_server(mock_srv)


# ---------------- Load runner & single benchmark repeat ----------------

def invoke_load(
    load_bin: str,
    port: int,
    req_file: str,
    conns: int,
    threads: int,
    warmup_s: float,
    duration_s: float,
    rate: float,
    seed: int,
    cpus: int,
) -> Dict[str, Any]:
    cmd = [
        load_bin,
        "--host", "127.0.0.1",
        "--port", str(port),
        "--requests", req_file,
        "--conns", str(conns),
        "--threads", str(threads),
        "--warmup", f"{warmup_s:.3f}",
        "--duration", f"{duration_s:.3f}",
        "--rate", f"{rate:.2f}",
        "--seed", str(seed),
    ]
    if sys.platform.startswith("linux") and shutil.which("taskset"):
        ncpu = os.cpu_count() or 2
        if ncpu > cpus:
            lo = min(cpus + 1, ncpu - 1) if ncpu >= cpus + 2 else cpus
            cmd = ["taskset", "-c", f"{lo}-{ncpu - 1}"] + cmd
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"load failed (rc={p.returncode}): {p.stderr}")
    return json.loads(p.stdout)


def prepare_seed_dir(
    binary: str,
    scenario: Dict[str, Any],
    seed_dir: str,
    cpus: int,
    rows: int,
    upstream_url: Optional[str],
) -> Tuple[Dict[str, Any], int]:
    """Seed prepared dataset through the service's own HTTP routes. Returns (ctx, seed_data_bytes)."""
    port = pick_free_port()
    proc, _ = start_server(binary, port, seed_dir, scenario, cpus, upstream_url)
    try:
        ctx, _ = run_setup(port, scenario, rows=rows, correctness_mode=False)
    finally:
        stop_server_and_rusage(proc)
    return ctx, dir_size_bytes(seed_dir)


def measure_one_repeat(
    binary: str,
    scenario: Dict[str, Any],
    seed_dir: str,
    req_file: str,
    run_dir: str,
    load_bin: str,
    args: argparse.Namespace,
    rep_idx: int,
    upstream_url: Optional[str],
) -> Dict[str, Any]:
    if os.path.exists(run_dir):
        shutil.rmtree(run_dir)
    shutil.copytree(seed_dir, run_dir)
    eff_conns = min(args.conns, int(scenario.get("max_conns", args.conns)))
    eff_threads = min(args.threads, eff_conns)
    port = pick_free_port()
    proc, startup_ms = start_server(binary, port, run_dir, scenario, args.cpus, upstream_url)
    try:
        cpu_before = proc_cpu_ms(proc.pid)
        closed = invoke_load(
            load_bin, port, req_file,
            conns=eff_conns, threads=eff_threads,
            warmup_s=args.warmup, duration_s=args.duration,
            rate=0.0, seed=100 + rep_idx, cpus=args.cpus,
        )
        cpu_after = proc_cpu_ms(proc.pid)
        cpu_delta_ms = max(0.0, cpu_after - cpu_before)
        tot_reqs = max(1, int(closed.get("total_requests", closed["requests"])))
        cpu_ms_per_1k = cpu_delta_ms / (tot_reqs / 1000.0)

        open50 = None
        open80 = None
        if not args.no_open_loop and closed["rps"] > 10.0:
            r50 = max(1.0, closed["rps"] * 0.50)
            r80 = max(1.0, closed["rps"] * 0.80)
            open50 = invoke_load(
                load_bin, port, req_file,
                conns=eff_conns, threads=eff_threads,
                warmup_s=min(0.5, args.warmup), duration_s=args.open_duration,
                rate=r50, seed=200 + rep_idx, cpus=args.cpus,
            )
            open80 = invoke_load(
                load_bin, port, req_file,
                conns=eff_conns, threads=eff_threads,
                warmup_s=min(0.5, args.warmup), duration_s=args.open_duration,
                rate=r80, seed=300 + rep_idx, cpus=args.cpus,
            )
    finally:
        peak_rss_kb, _total_cpu = stop_server_and_rusage(proc)

    data_bytes = dir_size_bytes(run_dir)
    shutil.rmtree(run_dir, ignore_errors=True)
    stderr_path = os.path.join(os.path.dirname(os.path.abspath(run_dir)), os.path.basename(run_dir) + ".stderr")
    try:
        os.unlink(stderr_path)
    except OSError:
        pass

    allowed = set(scenario.get("expected_status_classes", ["2xx"]))
    unexpected_status = 0
    for cls, key in (("2xx", "status_2xx"), ("3xx", "status_3xx"), ("4xx", "status_4xx"), ("5xx", "status_5xx"), ("other", "status_other")):
        if cls not in allowed:
            unexpected_status += int(closed.get(key, 0))

    return {
        "startup_ms": round(startup_ms, 2),
        "rps": closed["rps"],
        "requests": closed["requests"],
        "errors": closed["errors"],
        "non_2xx": closed["non_2xx"],
        "unexpected_status": unexpected_status,
        "p50_us": closed["latency_us"]["p50"],
        "p99_us": closed["latency_us"]["p99"],
        "p999_us": closed["latency_us"]["p999"],
        "max_us": closed["latency_us"]["max"],
        "mean_us": closed["latency_us"]["mean"],
        "open50_p50_us": open50["latency_us"]["p50"] if open50 else None,
        "open50_p99_us": open50["latency_us"]["p99"] if open50 else None,
        "open50_p999_us": open50["latency_us"]["p999"] if open50 else None,
        "open50_rate": open50["target_rate"] if open50 else None,
        "open50_achieved_rps": open50["rps"] if open50 else None,
        "open80_p50_us": open80["latency_us"]["p50"] if open80 else None,
        "open80_p99_us": open80["latency_us"]["p99"] if open80 else None,
        "open80_p999_us": open80["latency_us"]["p999"] if open80 else None,
        "open80_rate": open80["target_rate"] if open80 else None,
        "open80_achieved_rps": open80["rps"] if open80 else None,
        "peak_rss_kb": peak_rss_kb,
        "cpu_ms_per_1k": round(cpu_ms_per_1k, 3),
        "data_bytes": data_bytes,
    }


def summarize_metric(vals: List[Optional[float]]) -> Optional[Dict[str, Any]]:
    clean = [float(v) for v in vals if v is not None]
    if not clean:
        return None
    med = statistics.median(clean)
    lo = min(clean)
    hi = max(clean)
    spread_pct = ((hi - lo) / med * 100.0) if med > 0 else 0.0
    return {
        "median": round(med, 3),
        "min": round(lo, 3),
        "max": round(hi, 3),
        "spread_pct": round(spread_pct, 2),
        "values": [round(x, 3) for x in clean],
    }


def summarize_repeats(reps: List[Dict[str, Any]]) -> Dict[str, Any]:
    keys = [
        "rps", "p50_us", "p99_us", "p999_us", "max_us", "mean_us",
        "open50_p50_us", "open50_p99_us", "open50_p999_us",
        "open80_p50_us", "open80_p99_us", "open80_p999_us",
        "peak_rss_kb", "cpu_ms_per_1k", "startup_ms", "data_bytes",
    ]
    out: Dict[str, Any] = {k: summarize_metric([r.get(k) for r in reps]) for k in keys}
    out["total_errors"] = sum(int(r.get("errors", 0)) for r in reps)
    out["total_unexpected_status"] = sum(int(r.get("unexpected_status", 0)) for r in reps)
    return out


def geomean(ratios: List[float]) -> Optional[float]:
    pos = [r for r in ratios if r > 0]
    if not pos:
        return None
    return math.exp(sum(math.log(r) for r in pos) / len(pos))


# ---------------- Markdown Formatting ----------------

def fmt_md_code(text: str) -> str:
    clean = str(text).replace("\r", " ").replace("\n", " ").replace("|", "\\|")
    if "`" not in clean:
        return f"`{clean}`"
    max_run = max(len(m.group(0)) for m in re.finditer(r"`+", clean))
    delim = "`" * (max_run + 1)
    return f"{delim} {clean} {delim}"


def fmt_ratio(a: Optional[float], b: Optional[float]) -> Tuple[Optional[float], str]:
    if a is None or b is None or a <= 0 or b <= 0:
        return None, "-"
    r = b / a
    return r, f"{r:.2f}x"


def format_markdown(report: Dict[str, Any]) -> str:
    la = report["meta"]["a_label"]
    lb = report["meta"]["b_label"]
    lines: List[str] = []
    lines.append(f"### Benchmark Results ({report['meta']['platform']}, {report['meta']['cpus']} CPU, {report['meta']['repeats']} repeats)")
    lines.append(f"- **A (baseline)**: `{la}` | **B (candidate)**: `{lb}`")
    lines.append(f"- Higher `b/a` is better for **RPS**; lower `b/a` is better for **latency, RSS, CPU/1k, startup, compile, binary**.")
    lines.append("")

    measured = [s for s in report["services"] if s["status"] == "OK"]
    skipped = [s for s in report["services"] if s["status"] != "OK"]

    if measured:
        lines.append("| Service | RPS A | RPS B (spread) | RPS b/a | p50 A/B (us) | p99 A/B (us) | Open80 p99 A/B (us) | RSS A/B (MB) | CPU/1k A/B (ms) | Startup A/B (ms) | Compile A/B (ms) | Bin A/B (MB) |")
        lines.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        gm_buckets: Dict[str, List[float]] = {k: [] for k in ("rps", "p50", "p99", "open80_p99", "rss", "cpu", "startup", "compile", "bin")}
        for s in measured:
            sa, sb = s["summary"]["a"], s["summary"]["b"]
            ca, cb = s["compile"]["a"], s["compile"]["b"]
            rps_a = sa["rps"]["median"]
            rps_b = sb["rps"]["median"]
            sp_b = sb["rps"]["spread_pct"]
            r_rps, s_rps = fmt_ratio(rps_a, rps_b)
            if r_rps: gm_buckets["rps"].append(r_rps)

            p50_a, p50_b = sa["p50_us"]["median"], sb["p50_us"]["median"]
            p99_a, p99_b = sa["p99_us"]["median"], sb["p99_us"]["median"]
            r_p50, _ = fmt_ratio(p50_a, p50_b)
            r_p99, _ = fmt_ratio(p99_a, p99_b)
            if r_p50: gm_buckets["p50"].append(r_p50)
            if r_p99: gm_buckets["p99"].append(r_p99)

            o80_a = sa["open80_p99_us"]["median"] if sa.get("open80_p99_us") else None
            o80_b = sb["open80_p99_us"]["median"] if sb.get("open80_p99_us") else None
            r_o80, _ = fmt_ratio(o80_a, o80_b)
            if r_o80: gm_buckets["open80_p99"].append(r_o80)
            o80_str = f"{o80_a:.0f}/{o80_b:.0f}" if (o80_a is not None and o80_b is not None) else "-"

            rss_a = sa["peak_rss_kb"]["median"] / 1024.0
            rss_b = sb["peak_rss_kb"]["median"] / 1024.0
            r_rss, _ = fmt_ratio(rss_a, rss_b)
            if r_rss: gm_buckets["rss"].append(r_rss)

            cpu_a = sa["cpu_ms_per_1k"]["median"]
            cpu_b = sb["cpu_ms_per_1k"]["median"]
            r_cpu, _ = fmt_ratio(cpu_a, cpu_b)
            if r_cpu: gm_buckets["cpu"].append(r_cpu)

            st_a = sa["startup_ms"]["median"]
            st_b = sb["startup_ms"]["median"]
            r_st, _ = fmt_ratio(st_a, st_b)
            if r_st: gm_buckets["startup"].append(r_st)

            cmp_a = ca["compile_ms"]
            cmp_b = cb["compile_ms"]
            r_cmp, _ = fmt_ratio(cmp_a, cmp_b)
            if r_cmp: gm_buckets["compile"].append(r_cmp)

            bin_a = ca["binary_bytes"] / (1024.0 * 1024.0)
            bin_b = cb["binary_bytes"] / (1024.0 * 1024.0)
            r_bin, _ = fmt_ratio(bin_a, bin_b)
            if r_bin: gm_buckets["bin"].append(r_bin)

            lines.append(
                f"| {s['name']} | {rps_a:,.0f} | {rps_b:,.0f} (±{sp_b/2:.1f}%) | **{s_rps}** "
                f"| {p50_a:.0f}/{p50_b:.0f} | {p99_a:.0f}/{p99_b:.0f} | {o80_str} "
                f"| {rss_a:.1f}/{rss_b:.1f} | {cpu_a:.2f}/{cpu_b:.2f} | {st_a:.1f}/{st_b:.1f} "
                f"| {cmp_a:.0f}/{cmp_b:.0f} | {bin_a:.2f}/{bin_b:.2f} |"
            )

        gm = {k: geomean(v) for k, v in gm_buckets.items()}
        report["geomean_b_over_a"] = {k: (round(v, 4) if v is not None else None) for k, v in gm.items()}
        fmt_g = lambda k: f"**{gm[k]:.2f}x**" if gm[k] is not None else "-"
        lines.append(
            f"| **Geometric mean (b/a)** | - | - | {fmt_g('rps')} "
            f"| {fmt_g('p50')} | {fmt_g('p99')} | {fmt_g('open80_p99')} "
            f"| {fmt_g('rss')} | {fmt_g('cpu')} | {fmt_g('startup')} "
            f"| {fmt_g('compile')} | {fmt_g('bin')} |"
        )
        lines.append("")

    if skipped:
        lines.append("#### Unmeasured Services")
        lines.append("| Service | Status | Compile A (ms) | Reason |")
        lines.append("|---|---|---:|---|")
        for s in skipped:
            ca_ms = s.get("compile", {}).get("a", {}).get("compile_ms", 0)
            lines.append(f"| {s['name']} | {s['status']} | {ca_ms:.0f} | {fmt_md_code(s.get('reason', ''))} |")
        lines.append("")

    return "\n".join(lines)


# ---------------- Main ----------------

def discover_services(services_dir: str, patterns: Optional[str]) -> List[Tuple[str, str]]:
    all_svcs = []
    for name in sorted(os.listdir(services_dir)):
        sc_path = os.path.join(services_dir, name, "scenario.json")
        if os.path.isfile(sc_path):
            all_svcs.append((name, sc_path))
    if not patterns:
        return all_svcs
    pats = [p.strip() for p in patterns.split(",") if p.strip()]
    return [(n, p) for n, p in all_svcs if any(fnmatch.fnmatch(n, pat) for pat in pats)]


def main() -> int:
    ap = argparse.ArgumentParser(description="Real-service correctness & performance benchmark runner for Zepto.")
    ap.add_argument("--a", required=True, help="Baseline compiler binary (e.g. zepto-026)")
    ap.add_argument("--b", required=True, help="Candidate compiler binary (e.g. zepto native)")
    ap.add_argument("--a-args", default="", help="Extra build args for --a (e.g. '--native')")
    ap.add_argument("--b-args", default="", help="Extra build args for --b (e.g. '--native')")
    ap.add_argument("--a-env", action="append", default=[], help="Extra env KEY=VAL for --a")
    ap.add_argument("--b-env", action="append", default=[], help="Extra env KEY=VAL for --b")
    ap.add_argument("--a-label", default="", help="Display label for A")
    ap.add_argument("--b-label", default="", help="Display label for B")
    ap.add_argument("--a-dx", action="store_true", help="Invoke --a compiler inside Linux container via bin/dx")
    ap.add_argument("--b-dx", action="store_true", help="Invoke --b compiler inside Linux container via bin/dx")
    ap.add_argument("--services-dir", default=SERVICES_DIR, help="Directory containing service folders (default: bench/services)")
    ap.add_argument("--services", default="", help="Comma-separated service names or globs (default: all)")
    ap.add_argument("--repeats", type=int, default=5, help="Repeats per service (default: 5)")
    ap.add_argument("--warmup", type=float, default=1.0, help="Warm-up seconds per closed-loop run (default: 1.0)")
    ap.add_argument("--duration", type=float, default=3.0, help="Closed-loop measurement seconds (default: 3.0)")
    ap.add_argument("--open-duration", type=float, default=2.0, help="Open-loop (50%% & 80%%) seconds (default: 2.0)")
    ap.add_argument("--no-open-loop", action="store_true", help="Skip open-loop 50%%/80%% latency runs")
    ap.add_argument("--conns", type=int, default=16, help="Concurrent keep-alive connections (default: 16)")
    ap.add_argument("--threads", type=int, default=2, help="Load generator threads (default: 2)")
    ap.add_argument("--rows", type=int, default=10000, help="Prepared table rows for table services (default: 10000)")
    ap.add_argument("--cpus", type=int, default=1, help="CPU limit enforced equally for both servers (default: 1)")
    ap.add_argument("--compile-only", action="store_true", help="Only measure compile time & binary size")
    ap.add_argument("--compile-repeats", type=int, default=1, help="Compile repeats for compile timing (default: 1)")
    ap.add_argument("--load-bin", default="", help="Pre-compiled load binary (default: compile bench/load.c)")
    ap.add_argument("--out", default="results.json", help="JSON output path (default: results.json)")
    ap.add_argument("--md", default="", help="Optional Markdown summary output path")
    args = ap.parse_args()

    a_args = shlex.split(args.a_args)
    b_args = shlex.split(args.b_args)
    a_env = parse_env_list(args.a_env)
    b_env = parse_env_list(args.b_env)
    dx_path = find_dx()

    # Auto-detect dx requirement on macOS when given ELF binary or Go build without host go
    def auto_dx(flag: bool, bin_path: str, cargs: List[str], cenv: Dict[str, str]) -> bool:
        if flag:
            return True
        if sys.platform != "darwin":
            return False
        if is_elf_binary(bin_path):
            return True
        is_native = "--native" in cargs or cenv.get("ZEPTO_NATIVE", "") not in ("", "0")
        if not is_native and shutil.which("go") is None and dx_path is not None:
            return True
        return False

    use_a_dx = auto_dx(args.a_dx, args.a, a_args, a_env)
    use_b_dx = auto_dx(args.b_dx, args.b, b_args, b_env)

    svcs = discover_services(args.services_dir, args.services)
    if not svcs:
        print("No matching services found.", file=sys.stderr)
        return 2

    tmpdir = tempfile.mkdtemp(prefix="zbench-run-")
    _ACTIVE_TMPDIRS.append(tmpdir)

    load_bin = args.load_bin
    if not load_bin and not args.compile_only:
        load_bin = compile_load_binary(os.path.join(tmpdir, "load"))

    a_label = args.a_label or (os.path.basename(args.a) + (" " + args.a_args if args.a_args else ""))
    b_label = args.b_label or (os.path.basename(args.b) + (" " + args.b_args if args.b_args else ""))

    report: Dict[str, Any] = {
        "meta": {
            "platform": f"{sys.platform}/{os.uname().machine}",
            "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "a": args.a,
            "b": args.b,
            "a_args": a_args,
            "b_args": b_args,
            "a_label": a_label,
            "b_label": b_label,
            "a_dx": use_a_dx,
            "b_dx": use_b_dx,
            "cpus": args.cpus,
            "repeats": args.repeats,
            "warmup_s": args.warmup,
            "duration_s": args.duration,
            "open_duration_s": args.open_duration if not args.no_open_loop else 0.0,
            "conns": args.conns,
            "threads": args.threads,
            "rows": args.rows,
        },
        "services": [],
        "geomean_b_over_a": {},
    }

    any_bug = False
    for name, sc_path in svcs:
        scenario = json.load(open(sc_path))
        svc_dir = os.path.dirname(sc_path)
        src_path = os.path.join(svc_dir, scenario.get("src", "src"))
        svc_tmp = os.path.join(tmpdir, name)
        os.makedirs(svc_tmp, exist_ok=True)
        bin_a = os.path.join(svc_tmp, "bin_a")
        bin_b = os.path.join(svc_tmp, "bin_b")

        print(f"[{name}] compiling...", flush=True)
        # Compile (optionally multiple repeats for compile timing)
        comp_a_runs = []
        comp_b_runs = []
        for _ in range(max(1, args.compile_repeats)):
            ca = compile_service(args.a, a_args, a_env, use_a_dx, src_path, bin_a, dx_path)
            comp_a_runs.append(ca)
            if not ca["ok"]:
                break
        for _ in range(max(1, args.compile_repeats)):
            cb = compile_service(args.b, b_args, b_env, use_b_dx, src_path, bin_b, dx_path)
            comp_b_runs.append(cb)
            if not cb["ok"]:
                break

        comp_a = dict(comp_a_runs[-1])
        if comp_a["ok"] and len(comp_a_runs) > 1:
            comp_a["compile_ms"] = round(statistics.median(x["compile_ms"] for x in comp_a_runs), 2)
            comp_a["compile_ms_all"] = [x["compile_ms"] for x in comp_a_runs]
        comp_b = dict(comp_b_runs[-1])
        if comp_b["ok"] and len(comp_b_runs) > 1:
            comp_b["compile_ms"] = round(statistics.median(x["compile_ms"] for x in comp_b_runs), 2)
            comp_b["compile_ms_all"] = [x["compile_ms"] for x in comp_b_runs]

        entry: Dict[str, Any] = {
            "name": name,
            "category": scenario.get("category", ""),
            "source": scenario.get("source", ""),
            "compile": {"a": comp_a, "b": comp_b},
        }

        if not comp_a["ok"]:
            entry["status"] = "BUILD_A_FAIL"
            entry["reason"] = comp_a["error"]
            print(f"  -> BUILD_A_FAIL: {comp_a['error']}", flush=True)
            report["services"].append(entry)
            shutil.rmtree(svc_tmp, ignore_errors=True)
            continue

        if not comp_b["ok"]:
            entry["status"] = "BUILD_B_UNSUPPORTED" if comp_b.get("exit_code") == 4 else "BUILD_B_FAIL"
            entry["reason"] = comp_b["error"]
            print(f"  -> {entry['status']}: {comp_b['error']} (A compiled in {comp_a['compile_ms']:.0f}ms)", flush=True)
            report["services"].append(entry)
            shutil.rmtree(svc_tmp, ignore_errors=True)
            continue

        if args.compile_only:
            entry["status"] = "COMPILED"
            print(f"  -> COMPILED: A={comp_a['compile_ms']:.0f}ms ({comp_a['binary_bytes']>>10}KB) | B={comp_b['compile_ms']:.0f}ms ({comp_b['binary_bytes']>>10}KB)", flush=True)
            report["services"].append(entry)
            shutil.rmtree(svc_tmp, ignore_errors=True)
            continue

        # Correctness gate FIRST
        print(f"[{name}] checking correctness...", flush=True)
        corr = check_correctness(bin_a, bin_b, scenario, svc_tmp, args.cpus, args.rows, load_bin=load_bin)
        entry["correctness"] = corr
        if not corr["ok"]:
            any_bug = True
            entry["status"] = "MISMATCH"
            entry["reason"] = corr["reason"]
            print(f"  -> CORRECTNESS MISMATCH (BUG): {corr['reason']} {corr.get('diff', '')}", flush=True)
            report["services"].append(entry)
            shutil.rmtree(svc_tmp, ignore_errors=True)
            continue
        print(f"  -> correctness OK ({corr['checks']} checks)", flush=True)

        # Prepare seeded dataset for A and B independently
        mock_srv = None
        upstream_url = None
        if scenario.get("mock_server"):
            mock_srv, upstream_url = start_mock_server(scenario["mock_server"], load_bin=load_bin, cpus=args.cpus)

        try:
            seed_a = os.path.join(svc_tmp, "seed_a")
            seed_b = os.path.join(svc_tmp, "seed_b")
            print(f"[{name}] seeding prepared dataset (rows={args.rows})...", flush=True)
            ctx_a, seed_bytes_a = prepare_seed_dir(bin_a, scenario, seed_a, args.cpus, args.rows, upstream_url)
            ctx_b, seed_bytes_b = prepare_seed_dir(bin_b, scenario, seed_b, args.cpus, args.rows, upstream_url)
            req_file_a = os.path.join(svc_tmp, "reqs_a.txt")
            req_file_b = os.path.join(svc_tmp, "reqs_b.txt")
            write_requests_file(expand_load_requests(scenario, ctx_a), req_file_a)
            write_requests_file(expand_load_requests(scenario, ctx_b), req_file_b)

            reps_a: List[Dict[str, Any]] = []
            reps_b: List[Dict[str, Any]] = []
            for r in range(args.repeats):
                order = ("a", "b") if (r % 2 == 0) else ("b", "a")
                for tag in order:
                    if tag == "a":
                        res = measure_one_repeat(
                            bin_a, scenario, seed_a, req_file_a,
                            os.path.join(svc_tmp, f"run_a_{r}"), load_bin, args, r, upstream_url,
                        )
                        reps_a.append(res)
                    else:
                        res = measure_one_repeat(
                            bin_b, scenario, seed_b, req_file_b,
                            os.path.join(svc_tmp, f"run_b_{r}"), load_bin, args, r, upstream_url,
                        )
                        reps_b.append(res)
                print(
                    f"  repeat {r+1}/{args.repeats}: A={reps_a[-1]['rps']:,.0f} rps (p99={reps_a[-1]['p99_us']}us, err={reps_a[-1]['errors']}/{reps_a[-1]['unexpected_status']}) "
                    f"| B={reps_b[-1]['rps']:,.0f} rps (p99={reps_b[-1]['p99_us']}us, err={reps_b[-1]['errors']}/{reps_b[-1]['unexpected_status']})",
                    flush=True,
                )

            sum_a = summarize_repeats(reps_a)
            sum_b = summarize_repeats(reps_b)
            entry["status"] = "OK"
            entry["seed_data_bytes"] = {"a": seed_bytes_a, "b": seed_bytes_b}
            entry["repeats"] = {"a": reps_a, "b": reps_b}
            entry["summary"] = {"a": sum_a, "b": sum_b}
            paired_rps = [rb["rps"] / ra["rps"] for ra, rb in zip(reps_a, reps_b) if ra["rps"] > 0]
            entry["ratios_b_over_a"] = {
                "rps": round(sum_b["rps"]["median"] / sum_a["rps"]["median"], 4) if sum_a["rps"]["median"] > 0 else None,
                "rps_paired": round(statistics.median(paired_rps), 4) if paired_rps else None,
                "p50_us": round(sum_b["p50_us"]["median"] / sum_a["p50_us"]["median"], 4) if sum_a["p50_us"]["median"] > 0 else None,
                "p99_us": round(sum_b["p99_us"]["median"] / sum_a["p99_us"]["median"], 4) if sum_a["p99_us"]["median"] > 0 else None,
                "peak_rss_kb": round(sum_b["peak_rss_kb"]["median"] / sum_a["peak_rss_kb"]["median"], 4) if sum_a["peak_rss_kb"]["median"] > 0 else None,
                "cpu_ms_per_1k": round(sum_b["cpu_ms_per_1k"]["median"] / sum_a["cpu_ms_per_1k"]["median"], 4) if sum_a["cpu_ms_per_1k"]["median"] > 0 else None,
                "startup_ms": round(sum_b["startup_ms"]["median"] / sum_a["startup_ms"]["median"], 4) if sum_a["startup_ms"]["median"] > 0 else None,
                "compile_ms": round(comp_b["compile_ms"] / comp_a["compile_ms"], 4) if comp_a["compile_ms"] > 0 else None,
                "binary_bytes": round(comp_b["binary_bytes"] / comp_a["binary_bytes"], 4) if comp_a["binary_bytes"] > 0 else None,
            }
            report["services"].append(entry)
        except Exception as e:
            entry["status"] = "RUN_ERROR"
            entry["reason"] = str(e)
            print(f"  -> RUN_ERROR: {e}", flush=True)
            report["services"].append(entry)
        finally:
            stop_mock_server(mock_srv)
            shutil.rmtree(svc_tmp, ignore_errors=True)

    md = format_markdown(report)
    with open(args.out, "w") as f:
        json.dump(report, f, indent=2)
    if args.md:
        with open(args.md, "w") as f:
            f.write(md + "\n")
    print("\n" + md)
    ok_statuses = {"OK", "BUILD_B_UNSUPPORTED", "COMPILED"}
    failed = any(s["status"] not in ok_statuses for s in report["services"])
    return 1 if (any_bug or failed) else 0


if __name__ == "__main__":
    sys.exit(main())
