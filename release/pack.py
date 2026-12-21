#!/usr/bin/env python3
"""pack.py DIR OUT.tar.gz: the folder as an archive whose bytes depend on nothing but the names, modes and contents of its files."""
import gzip, io, sys, tarfile
from pathlib import Path

top, out = Path(sys.argv[1]), Path(sys.argv[2])
data = io.BytesIO()
with tarfile.open(fileobj=data, mode="w", format=tarfile.USTAR_FORMAT) as tar:
    for p in [top, *sorted(top.rglob("*"), key=lambda p: p.as_posix())]:
        info = tarfile.TarInfo((Path(top.name) / p.relative_to(top)).as_posix())
        info.mtime = 0
        if p.is_dir():
            info.type, info.mode = tarfile.DIRTYPE, 0o755
            tar.addfile(info)
        else:
            assert p.is_file() and not p.is_symlink(), p
            info.size, info.mode = p.stat().st_size, 0o755 if p.stat().st_mode & 0o100 else 0o644
            with p.open("rb") as f:
                tar.addfile(info, f)
with out.open("wb") as f, gzip.GzipFile(filename="", mode="wb", fileobj=f, compresslevel=9, mtime=0) as z:
    z.write(data.getvalue())
