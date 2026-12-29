"""Flag SSA must project only live bits through joins, loops and calls."""
import sys
import tempfile
from pathlib import Path

from test_d_flow_ssa import fixture, session, text


def check(exe, path):
    # Each JRCXZ skips an optional NOP, so the original ZF remains
    # live along exponentially many paths with only one SSA source.
    diamonds = "e301 90 " * 1200
    for prefix, condition, expected, writers in (
        ("31c0 " + diamonds, "75", False, [0]),
        ("31c0 " + "90 " * 640, "74", True, [0]),
        ("85d2 7404 31c0 eb02 31c9 " + diamonds, "74", True, [4, 8]),
        ("85d2 7404 31c0 eb02 85c9 " + diamonds, "74", None, [4, 8]),
        # LOOP preserves flags, including at the back edge.
        ("31c0 90 e2fd ", "74", True, [0]),
        ("31c0 c1e020 ", "74", True, [0]),
        ("31c0 d3e0 ", "74", None, []),
        ("31c0 f3a6 ", "74", None, []),
        ("31c0 ffd0 ", "74", None, []),
        # A call may provide the flags on just one path. The known ZF
        # producer must not be used to force a verdict on both paths.
        ("85d2 7404 31c0 eb02 ffd1 ", "74", None, [4]),
        ("f9 ffc1 ", "76", True, [0, 1]),
        ("b801000000 ffc8 ", "76", True, [5]),
        ("b802000000 ffc8 ", "76", None, [5]),
        # JA and JBE after a previous conditional split. Both arms
        # rejoin, so neither the taken nor the fall-through flags win.
        ("39c8 7601 90 ", "77", None, [0]),
        ("39c8 7701 90 ", "76", None, [0]),
    ):
        site = fixture(path, prefix + condition + "01 c3") - 3
        query = f"branch 0x{site:x}"
        reply, _, warm = session(exe, path, query, f"origin 0x{site:x},eax", query)
        assert warm == reply and "budget" not in reply["scope"], (site, reply, warm)
        actual = text(reply)[0]
        assert ("always taken" in actual) == (expected is True), reply
        assert ("never taken" in actual) == (expected is False), reply
        assert [x["rva"] - 0x1000 for x in reply["lines"][1:]] == writers, reply
    # Same flag equation when operand definitions sit outside a short
    # prefix. Opposite answers and one clobber must stay undecided.
    distant = "90 " * 140
    for source, compare, cc, expected in (
        ("b80b000000 ", "83f80b ", "74", True),
        ("b80b000000 ", "83f80b ", "75", False),
        ("85d2 7407 b80b000000 eb05 b80d000000 ", "83f80a ", "77", True),
        ("85d2 7407 b809000000 eb05 b80d000000 ", "83f80a ", "77", None),
        ("85d2 7407 b80b000000 eb02 ffd1 ", "83f80b ", "74", None),
        ("b834120000 88d0 ", "80fc12 ", "74", True),
        ("b834120000 88d4 ", "80fc12 ", "74", None),
        ("b834120000 6689d0 ", "80fc12 ", "74", None),
    ):
        site = fixture(path, source+distant+compare+cc+"01 c3")-3
        cmd = f"branch 0x{site:x}"
        for compact in (False, True):
            cold, _, _, hot = session(exe, path, cmd, f"origin {site:x},eax",
                                      "explain 1000", cmd, compact=compact)
            assert cold["lines"] == hot["lines"], (cold, hot)
            actual = text(cold)[0]
            assert ("always taken" in actual) == (expected is True), (source, compare, cold)
            assert ("never taken" in actual) == (expected is False), (source, compare, cold)

    # One operand of a compare needs an earlier unknown value and two
    # CMOV alternatives. The independent constant remains visible on
    # either side, with or without a cached instruction history.
    for compare in ("4839d1", "4839ca"):
        expression = "48ba 5900000000000000 90 4885ff 480f44c6 4889c1 4821d9 "
        site = fixture(path, expression + compare + " 7501 c3") - 3
        cmd = f"branch 0x{site:x}"
        a, _, b = session(exe, path, cmd, f"origin 0x{site:x},rdx", cmd, compact=True)
        assert a["lines"] == b["lines"] and "rdx=89" in text(a)[1], a
        assert "always" not in text(a)[0] and "never" not in text(a)[0], a


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        for ext in (".dll", ".so"):
            check(Path(sys.argv[1]).resolve(), Path(directory) / ("flags" + ext))
    print("[PASS] demanded flag definitions, guarded joins, partial writers and calls")
