#!/usr/bin/env python3
"""Exact narrow recognizer for Go 0.2.6 runtime/rt.go:1538 (pre-0.2.6 :1488) Map.pop NaN compaction diff.

Used by native/rt/test_accept_maps/run_diff.sh for repro_nan_pop_compaction.zepto.
Usage:
    check_nan_known_diff.py --self-test
    check_nan_known_diff.py GO_RC NAT_RC GO_OUT NAT_OUT GO_ERR NAT_ERR
"""
import sys

EXPECTED_NAT_LINES = [
    "map1 len: 1 keys: 1 items: {nan: 99}",
    "map1 copy len: 1 keys: 1 items: {nan: 99}",
    "map2 len: 1 keys: 1 items: {nan: 99}",
    "set1 len: 1 list: 1 items: {nan}",
    "ctrl len: 3 keys: 3 items: {-0.0: 70, inf: 8, -inf: 9}",
]

EXPECTED_GO_BUG_LINES = [
    "map1 len: 2 keys: 1 items: {nan: 99}",
    "map1 copy len: 1 keys: 1 items: {nan: 99}",
    "map2 len: 3 keys: 1 items: {nan: 99}",
    "set1 len: 2 list: 1 items: {nan}",
    "ctrl len: 3 keys: 3 items: {-0.0: 70, inf: 8, -inf: 9}",
]


def classify(go_rc, nat_rc, go_out, nat_out, go_err, nat_err):
    """Returns 'match', 'known_diff', or ('fail', reason)."""
    if go_rc != 0 or nat_rc != 0:
        return ("fail", f"non-zero exit: go={go_rc}, native={nat_rc}")
    if go_err != b"" or nat_err != b"":
        return ("fail", f"unexpected stderr: go={go_err!r}, native={nat_err!r}")
    try:
        go_lines = go_out.decode("utf-8", "strict").splitlines()
        nat_lines = nat_out.decode("utf-8", "strict").splitlines()
    except UnicodeDecodeError as e:
        return ("fail", f"invalid utf-8: {e}")
    # Native MUST always produce the exact mathematically correct output (count == 1).
    if nat_lines != EXPECTED_NAT_LINES:
        return ("fail", f"native output wrong:\n  got:  {nat_lines!r}\n  want: {EXPECTED_NAT_LINES!r}")
    if go_lines == EXPECTED_NAT_LINES:
        return "match"
    if go_lines == EXPECTED_GO_BUG_LINES:
        return "known_diff"
    return ("fail", f"unexpected Go diff (not the exact Map.pop NaN compaction bug):\n  go:   {go_lines!r}\n  want: {EXPECTED_GO_BUG_LINES!r}")


def self_test():
    nat_ok = ("\n".join(EXPECTED_NAT_LINES) + "\n").encode()
    go_bug = ("\n".join(EXPECTED_GO_BUG_LINES) + "\n").encode()
    assert classify(0, 0, go_bug, nat_ok, b"", b"") == "known_diff"
    assert classify(0, 0, nat_ok, nat_ok, b"", b"") == "match"

    # Negative cases: none of these may be swallowed as 'known_diff' or 'match'!
    negatives = [
        ("mutated native matches buggy Go", (0, 0, go_bug, go_bug, b"", b"")),
        ("native len 0", (0, 0, go_bug, nat_ok.replace(b"map1 len: 1", b"map1 len: 0"), b"", b"")),
        ("native wrong value", (0, 0, go_bug, nat_ok.replace(b"{nan: 99}", b"{nan: 98}", 1), b"", b"")),
        ("Go unexpected len 4", (0, 0, go_bug.replace(b"map1 len: 2", b"map1 len: 4"), nat_ok, b"", b"")),
        ("Go keys duplicated", (0, 0, go_bug.replace(b"keys: 1", b"keys: 2", 1), nat_ok, b"", b"")),
        ("control line differs", (0, 0, go_bug.replace(b"ctrl len: 3", b"ctrl len: 4"), nat_ok, b"", b"")),
        ("copy line differs", (0, 0, go_bug.replace(b"copy len: 1", b"copy len: 2"), nat_ok, b"", b"")),
        ("extra stdout line", (0, 0, go_bug + b"extra\n", nat_ok, b"", b"")),
        ("non-zero native exit", (0, 1, go_bug, nat_ok, b"", b"")),
        ("non-empty native stderr", (0, 0, go_bug, nat_ok, b"", b"warn\n")),
        ("non-empty go stderr", (0, 0, go_bug, nat_ok, b"err\n", b"")),
    ]
    for label, args in negatives:
        res = classify(*args)
        assert isinstance(res, tuple) and res[0] == "fail", f"self-test failed to reject: {label} -> {res!r}"
    print(f"check_nan_known_diff self-test OK ({len(negatives)} negative cases rejected)")


def main():
    if sys.argv[1:] == ["--self-test"]:
        self_test()
        return
    if len(sys.argv) != 7:
        sys.exit("usage: check_nan_known_diff.py GO_RC NAT_RC GO_OUT NAT_OUT GO_ERR NAT_ERR")
    go_rc, nat_rc = int(sys.argv[1]), int(sys.argv[2])
    go_out = open(sys.argv[3], "rb").read()
    nat_out = open(sys.argv[4], "rb").read()
    go_err = open(sys.argv[5], "rb").read()
    nat_err = open(sys.argv[6], "rb").read()
    res = classify(go_rc, nat_rc, go_out, nat_out, go_err, nat_err)
    if res == "match":
        print(f"repro_nan_pop_compaction: MATCH (exit=0, {len(EXPECTED_NAT_LINES)} lines)")
        sys.exit(0)
    if res == "known_diff":
        print("repro_nan_pop_compaction: KNOWN_DIFF (Go 0.2.6 runtime/rt.go:1538 Map.pop NaN compaction: Go len=2/3/2, C native len=1/1/1 exact)")
        sys.exit(0)
    print(f"repro_nan_pop_compaction: FAIL ({res[1]})")
    sys.exit(1)


if __name__ == "__main__":
    main()
