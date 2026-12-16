"""Optional truth table check for static x64 guard fixtures. No sample runs."""
import itertools
import operator
import re
import sys
import tempfile
from pathlib import Path

from test_native_scalar_ssa import bodies


def check(exe, path):
    ops = {"<": operator.lt, ">=": operator.ge, "==": operator.eq,
           "!=": operator.ne, "<=": operator.le, ">": operator.gt}
    codes = {0x72: "<", 0x73: ">=", 0x74: "==", 0x75: "!=", 0x76: "<=", 0x77: ">",
             0x7c: "<", 0x7d: ">=", 0x7e: "<=", 0x7f: ">"}
    limits = (0, 1, 2, 3, 4, 17, 125, 126, 127, 128, 129, 130, 252, 253, 254, 255)
    # A bit represents one accepted input. Compare complete sets, including
    # thresholds outside the set of constants used in the machine code.
    full = (1 << 256)-1
    masks = {}
    for ty in ("u", "i"):
        values = [x if ty == "u" or x < 128 else x-256 for x in range(256)]
        for op, fn in ops.items():
            for k in values:
                masks[ty, op, k] = sum(1 << x for x, v in enumerate(values) if fn(v, k))
    single = set(masks.values())-{0, full}

    def expected(j, k):
        if j < 0x7c:
            return masks["u", codes[j], k]
        return masks["i", codes[j], k if k < 128 else k-256]

    def term(expr):
        match = re.fullmatch(r"([iu])8\(arg1\)\s*([<>=!]+)\s*(-?[0-9]+)", expr)
        assert match, expr
        ty, op, k = match.groups()
        return masks[ty, op, int(k)]

    tails = ("0b b8 01 00 00 00 85 c0 0f 95 c0 c3 31 c0 eb f6",
             "0b b8 01 00 00 00 85 c0 0f 94 c0 c3 31 c0 eb f6",
             "05 88 0a 31 c0 c3 b8 07 00 00 00 c3")
    cases = list(itertools.product(codes, codes, limits, limits))
    for mode, tail in enumerate(tails):
        folded = 0
        for offset in range(0, len(cases), 512):
            batch = cases[offset:offset+512]
            inputs = [f"80 f9 {x:02x} {j:02x} 05 80 f9 {y:02x} {k:02x} {tail}" for j, k, x, y in batch]
            rows = bodies(exe, path, inputs)
            for (j, k, x, y), code, row in zip(batch, inputs, rows):
                # The first jump skips the second comparison. The second
                # jump bypasses the store or selects the zero accumulator.
                want = expected(j, x) | (full ^ expected(k, y))
                if mode:
                    want ^= full
                expr = row.split(") return")[0].removeprefix("if (") if mode == 2 else row.removeprefix("return ")
                parts = re.split(r" (&&|\|\|) ", expr)
                assert (len(parts) == 1) == (want in single), (code, row)
                got = term(parts[0])
                if len(parts) == 1:
                    folded += 1
                else:
                    _, op, right = parts
                    got = got & term(right) if op == "&&" else got | term(right)
                assert got == want, (code, row)
        print(f"{len(cases)} static {('SETNZ', 'SETZ', 'store')[mode]} guards, {folded} single comparisons")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder)/"guards.dll")
