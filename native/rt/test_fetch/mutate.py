"""Breaks fetch.c, dns.c, wait.c and the harness on purpose, one place at a time, and looks whether a test notices.

    python3 mutate.py WORK [NUMBER..]

WORK holds a.txt, a.go, u.txt, u.go (gen.py and gocheck, see run.sh) and prog-mac or prog-linux. The last line is
MUTATE OK if every change was noticed."""
import os, shutil, subprocess, sys

M = [   # file, old text, new text (each old text stands exactly once)
    ("fetch.c", "if ((v->p[j] < ' ' && v->p[j] != '\\t') || v->p[j] == 0x7f)", "if (v->p[j] == 0x7f)"),
    ("fetch.c", "if (p[k] < ' ' || p[k] == 0x7f) return 0;", "if (p[k] == 0x7f) return 0;"),
    ("fetch.c", "if (!is_token(method)) failf", "if (0) failf"),
    ("fetch.c", "r = h->w.read(&h->w, h->in + h->b, room);", "r = h->w.read(&h->w, h->in + h->b, room + 1);"),
    ("fetch.c", "if (now >= h->until) return NET_TIMEOUT;", "if (now >= h->until) h->until += SECOND;"),
    ("fetch.c", "if (excess > 16 << 10)", "if (excess > 17 << 10)"),
    ("fetch.c", "if (dist > z->out->n - z->from) return Z_BAD;", ""),
    ("fetch.c", "if (i + rep > nl + nd) return Z_BAD;", ""),
    ("fetch.c", "if (++n == 4096)", "if (++n == 4097)"),
    ("fetch.c", "i64 have = h->b - h->a, left = LIMIT + 1 - out->n;", "i64 have = h->b - h->a, left = LIMIT - out->n;"),
    ("fetch.c", "else if (d->chunked) drop(d, \"Content-Length\"), length = -1;", "else if (d->chunked && length < 0) length = -1; else d->chunked = false;"),
    ("fetch.c", "h->keep = written && !h->werr && h->a == h->b &&", "h->keep = written && !h->werr &&"),
    ("fetch.c", "bool untouched = !h->any &&", "bool untouched ="),
    ("fetch.c", "if (h->reused && untouched && (repeatable ||", "if (h->reused && untouched && (true ||"),
    ("fetch.c", "pool_remove(i, r != WIRE_WANT_READ);", "pool_remove(i, false); r = WIRE_WANT_READ;"),
    ("fetch.c", "(!c->proven && age < PROOF)", "false"),
    ("fetch.c", "#define PROOF (SECOND / 4)", "#define PROOF (SECOND / 200)"),
    ("fetch.c", "i64 second = rt_now() + FALLBACK * 1000000,", "i64 second = until,"),
    ("fetch.c", "if (rt_fetch_changed && rt_fetch_changed())", "if (0)"),
    ("fetch.c", "if (code != (i64)1 << h->max &&", "if (code > (i64)1 << h->max &&"),
    ("fetch.c", "bool arena = rt_arena_on;\n    rt_arena_on = false; // it outlives the route that calls it", "bool arena = rt_arena_on;"),
    ("fetch.c", "bool arena = rt_arena_on;\n    rt_arena_on = false; // it outlives the request", "bool arena = rt_arena_on;"),
    ("fetch.c", "memcpy(n, h->in + h->a, h->b - h->a);", "memcpy(n, h->in, h->b - h->a);"),
    ("dns.c", "m[0] != b[0] || m[1] != b[1] ||", ""),
    ("dns.c", "&& same_question(m, q->len, b)", ""),
    ("dns.c", "++jumps > 10) return false;\n            off = (c & 0x3F) << 8 | m[off + 1];", "0) return false;\n            off = (c & 0x3F) << 8 | m[off + 1];"),
    ("dns.c", "broken = size ? r.data + size > len : r.next > len;", "broken = false;"),
    ("dns.c", "|| ++jumps > 10) return false;\n            off = (c & 0x3F) << 8 | m[off];", "|| ++jumps > 1000000000) return false;\n            off = (c & 0x3F) << 8 | m[off];"),
    ("dns.c", "if (*n == DNS_MAX) continue;", ""),
    ("dns.c", "if (q->msg[2] & 2) q_start(q, true, timeout); // truncated: again by TCP\n            else q->state = Q_ANSWER;", "q->state = Q_ANSWER;"),
    ("dns.c", "random_bytes(b, 2);", "static u16 counter; counter++; b[0] = (u8)(counter >> 8), b[1] = (u8)counter;"),
    ("dns.c", "if (now < start && !(s > 0 && q[-1].err)) {", "if (s > 0 && !q[-1].err) {"),
    ("dns.c", "if (a == A_FOUND && now + OTHER_FAMILY * MS < until) until = now + OTHER_FAMILY * MS;", ""),
    ("dns.c", "rt_arena_on = false; // it outlives the request", ""),
    ("wait.c", "if (p[i].revents & ~5) w[i].ready = w[i].want;", "if (p[i].revents & ~5) w[i].ready = 0, k--;"),
    ("test_fetch/harness.c", "cur = r->arena, rt_arena_on = r->on, try_top = r->try_top;", "cur = cur ? cur : r->arena, rt_arena_on = r->on, try_top = r->try_top;"),
    ("test_fetch/harness.c", "leave(r);\n    i64 k = 0;", "leave(r);\n    for (u64 i = 0; i < cur->used && i < 100000; i++) if (cur->base) cur->base[i] = 0xDD;\n    i64 k = 0;"),
]

def main():
    work, here = os.path.abspath(sys.argv[1]), os.path.dirname(os.path.abspath(__file__))
    prog = work + ("/prog-mac" if sys.platform == "darwin" else "/prog-linux")
    only = [int(x) for x in sys.argv[2:]] or range(len(M))
    missed = []
    for k in [-1] + list(only):    # -1: nothing changed, all tests must pass
        d = work + "/mutant"
        shutil.rmtree(d, ignore_errors=True)
        shutil.copytree(os.path.join(here, ".."), d, ignore=shutil.ignore_patterns("*.elf", "__pycache__"))
        if k >= 0:
            f, old, new = M[k]
            s = open(d + "/" + f).read()
            if s.count(old) != 1: sys.exit("MUTATE FAILED: number %d stands %d times: %s" % (k, s.count(old), old))
            open(d + "/" + f, "w").write(s.replace(old, new))
        t = d + "/test_fetch"
        subprocess.run(["sh", t + "/build.sh", d + "/ha", "asan"], check=True, stderr=subprocess.DEVNULL)
        subprocess.run(["sh", t + "/build.sh", d + "/h"], check=True, stderr=subprocess.DEVNULL)
        py = [sys.executable]
        tests = [("answers", ["sh", "-c", 'cd "%s" && mutant/ha answers < a.txt > mutant/a.c; python3 "%s/same.py" a.txt a.go mutant/a.c' % (work, here)]),
                 ("urls", ["sh", "-c", 'cd "%s" && mutant/ha urls < u.txt > mutant/u.c; python3 "%s/same.py" u.txt u.go mutant/u.c' % (work, here)]),
                 ("fakes", ["sh", "-c", '"%s/ha" fakes | cmp - "%s/fakes.expected"' % (d, here)]),
                 ("reuse", py + [here + "/reuse_test.py", d + "/ha"]), ("dns", py + [here + "/dns_test.py", d + "/ha", "--random", "300"]),
                 ("many", py + [here + "/many.py", d + "/h", "200", "500"]), ("compare", py + [here + "/compare.py", prog, d + "/ha"])]
        by = None
        for name, cmd in tests:
            for _ in range(2):    # it counts when it fails twice: the computer may be slow at times
                by = None
                try: p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
                except subprocess.TimeoutExpired: by = name + " (time)"
                else:
                    if p.returncode: by = name
                if not by: break
            if by: break
        if k < 0:
            if by: sys.exit("MUTATE FAILED: without any change `%s` fails" % by)
            continue
        print("%2d %-22s %s" % (k, "noticed by " + by if by else "NOT NOTICED", M[k][0] + ": " + M[k][1].split("\n")[0][:110]), flush=True)
        if not by: missed.append(k)
    shutil.rmtree(work + "/mutant", ignore_errors=True)
    print("%d changes, %d not noticed %s" % (len(list(only)), len(missed), missed or ""))
    print("MUTATE FAILED" if missed else "MUTATE OK")
    sys.exit(bool(missed))

main()
