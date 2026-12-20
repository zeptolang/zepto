#!/bin/sh
# Independent acceptance test runner for native-fetch (fetch.c, dns.c, wait.c).
# Usage:
#   sh native/rt/test_accept_fetch/run.sh WORK [--linux] [--go-dir DIR]
# Runs ASan+UBSan and non-ASan builds. On macOS, skips 1,000-connection concurrent
# stress to avoid ephemeral port exhaustion; pass --linux inside the Linux container.
set -u
mkdir -p "$1"
work=$(cd "$1" && pwd)
shift
linux=0
go_dir=""
while [ $# -gt 0 ]; do
    case "$1" in
        --linux) linux=1 ;;
        --go-dir) shift; go_dir=$(cd "$1" && pwd) ;;
    esac
    shift
done

cd "$(dirname "$0")" || exit 1
status=0
run_step() {
    echo "=== $* ==="
    "$@" || status=1
}

run_step sh build.sh "$work/ah_asan" asan
run_step sh build.sh "$work/ah"

gp=""
gc=""
if [ -n "$go_dir" ]; then
    if [ "$(uname)" = Darwin ]; then
        [ -x "$go_dir/prog-mac" ] && gp="$go_dir/prog-mac"
    else
        [ -x "$go_dir/prog-linux" ] && gp="$go_dir/prog-linux"
        [ -x "$go_dir/gocheck" ] && gc="$go_dir/gocheck"
    fi
fi

if [ -n "$gp" ]; then
    run_step python3 test_injection.py "$work/ah_asan" --go "$gp"
else
    run_step python3 test_injection.py "$work/ah_asan"
fi
run_step python3 test_slowloris.py "$work/ah_asan"
if [ -n "$gc" ]; then
    run_step python3 test_hostile_http.py "$work/ah_asan" --non-asan "$work/ah" --go "$gc"
    run_step python3 test_hostile_dns.py "$work/ah_asan" --go "$gc"
else
    run_step python3 test_hostile_http.py "$work/ah_asan" --non-asan "$work/ah"
    run_step python3 test_hostile_dns.py "$work/ah_asan"
fi
run_step python3 test_semantics.py "$work/ah_asan"

if [ "$linux" = 1 ]; then
    run_step python3 test_concurrent.py "$work/ah_asan"
    run_step python3 test_concurrent.py "$work/ah"
fi

[ "$status" = 0 ] && echo "ACCEPTANCE ALL PASSED" || echo "ACCEPTANCE FOUND FAILURES"
exit "$status"
