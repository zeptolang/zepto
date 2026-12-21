"""import cap: on a Mac the script starts itself again through wt/bin/memcap, so that it and every program it starts stay below
4 GB together (rule of 22 Dec in wt/SWARM-claude.md: a test had used up the owner's machine). Only one such run at a time."""
import os, sys

if sys.platform == "darwin" and not os.environ.get("VERIFY_CAPPED"):
    m = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../bin/memcap")
    if not os.path.exists(m): sys.exit("no wt/bin/memcap: generated programs do not run on a Mac without a memory limit")
    os.environ["VERIFY_CAPPED"] = "1"
    sys.stdout.flush(); os.execv(m, [m, sys.executable] + sys.argv)
