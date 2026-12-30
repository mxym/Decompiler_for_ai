"""Check visible switch handlers or locate table slots from known destination RVAs.

Linux with GCC or Clang and GNU nm. Only compilers, nm and dfa are run.
The generated ELFs are inspected as data. No disassembler is needed.
For --lookup use the native_call_benchmark dependencies and tiktoken.
The lookup runs only DFA and never executes the supplied image.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile
from time import perf_counter


def program():
    # Rotate the handler set between adjacent functions so even two
    # switches of the same size exercise different destinations.
    lines = ["typedef unsigned long long U;",
             "struct row { unsigned char byte; unsigned short word; unsigned number; };",
             "#define F __attribute__((noinline,used))"]
    for k in range(100):
        lines.append(f"F unsigned h{k}(unsigned v) {{ return (v ^ {0x321+k*217}u) + {k*613}u; }}")
    expected = {}
    for size in (6, 8, 10, 13, 17, 22, 29, 31, 47, 73):
        for kind, expr, base, gap in (
            ("word", "row->word", 0, 1),
            ("unsigned", "(unsigned)x", 0, 1),
            ("wide", "x", 0, 1),
            ("byte", "row->byte", 0, 1),
            ("shift", "row->byte >> 1", 0, 1),
            ("bias", "row->number", 700, 1),
            ("wrap", "(int)x", -4, 1),
            ("alias", "row->word + 9", 9, 1),
            ("sparse", "(unsigned)x", 1, 2),
            ("mask", "(x >> 3) & 127", 0, 1),
            ("loop", "row[i].byte", 0, 1),
            ("join", "row->number", 0, 1),
        ):
            name = f"dispatch_{kind}_{size}"
            targets = {0}
            lines.append(f"F unsigned {name}(U x, const struct row *row, unsigned v) {{")
            if kind == "loop":
                lines.append("for (unsigned i=0; i < (unsigned)x; ++i) {")
            lines.append(f"switch ({expr}) {{")
            for j in range(size):
                row = j % 4 if kind == "alias" else j
                k = 1 + (row*17 + len(expected)*7) % 99
                targets.add(k)
                lines.append(f"case {base+gap*j}: v=h{k}(v); break;")
            lines.append("default: v=h0(v); break; }")
            if kind == "loop":
                lines.append("}")
            lines.append("return v+row->word; }" if kind == "join" else "return v; }")
            expected[name] = targets
    return "\n".join(lines), expected


def symbols(image):
    # GNU nm and the compiler report VAs. dfa reports RVAs.
    data = image.read_bytes()
    if data[:6] != b'\x7fELF\x02\x01' or struct.unpack_from('<H', data, 18)[0] != 62:
        raise ValueError("expected x86-64 ELF")
    headers, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    base = min(struct.unpack_from("<Q", data, offset+16)[0]
               for offset in range(headers, headers+stride*count, stride)
               if struct.unpack_from("<I", data, offset)[0] == 1)
    rows = subprocess.check_output(["nm", "-P", "--defined-only", image], text=True)
    return {s[0]: int(s[2], 16)-base for s in map(str.split, rows.splitlines())
            if len(s) >= 3 and s[1] in ("T", "t")}


def measure(exe, image, expected):
    names = symbols(image)
    handlers = {names[f'h{k}']: k for k in range(100)}
    if len(handlers) != 100:
        raise ValueError("handler functions were folded")
    cmds = ''.join(f"asm func:rva:{names[name]:x} 4096\n" for name in expected)
    start = perf_counter()
    replies = subprocess.check_output([exe, image, "--session=full", "--json=v1", "--gpu=off"],
                                      input=cmds.encode(), timeout=120).splitlines()
    elapsed = round((perf_counter()-start)*1000, 1)
    result = Counter()
    gaps = Counter()
    for (name, targets), raw in zip(expected.items(), replies, strict=True):
        page = json.loads(raw)
        if page.get("error") or page["limited"]:
            raise ValueError((name, page.get("error", "clipped")))
        actual = set()
        # The default case may be a conditional tail jump. Count it
        # alongside the other direct transfers to known handlers.
        for row in page["lines"]:
            m = re.match(r"(?:j[a-z]+|call) \+0x([0-9a-fA-F]+)", row["text"])
            if m and int(m[1], 16) in handlers:
                actual.add(handlers[int(m[1], 16)])
        result.update(functions=1, exact=int(actual == targets),
                      partial=int("partial" in page.get("scope", "")),
                      expected=len(targets), observed=len(actual & targets), extra=len(actual-targets))
        if actual != targets:
            gaps[name.split('_')[1]] += 1
    return dict(result, ms=elapsed, functions_with_gaps_by_family=gaps)


def case_lookup(ask, target, route):
    """Use just a destination RVA to locate and check a single incoming arm."""
    if route == "guards":
        page = ask(f"guards rva:{target:x} 1")
        for row in page.get("lines", []):
            match = re.search(r"\bcase (?:.*?@\+0x[\da-fA-F]+ )?\[(\d+)", row["text"])
            if match and "via case " not in row["text"]:
                return row["rva"], int(match[1])
        return None

    def pages(command, limit):
        for _ in range(limit):
            reply = ask(command)
            yield reply.get("lines", [])
            if not reply.get("limited"):
                break
            command = "next"

    for group in pages(f"xref rva:{target:x} 4", 16):
        jumps = [x["rva"] for x in group if "indirect-jump" in x["text"]]
        if jumps:
            for jump in jumps[:4]:
                for rows in pages(f"explain rva:{jump:x}[*] 8", 256):
                    for row in rows:
                        if row["rva"] == target and re.fullmatch(r"\[\d+\]", row["text"]):
                            return jump, int(row["text"][1:-1])
            break
    return None


def measure_lookup(exe, image, targets, route):
    import sys
    import tiktoken
    from functools import partial
    sys.path.insert(0, str(Path(__file__).resolve().parent / "native_call_benchmark"))
    from measure_call_lookup import session, summary

    rows = []
    with session(exe, image, tiktoken.get_encoding("o200k_base")) as request:
        for target in targets:
            row = dict(tokens=[], ns=[], errors=[], status="missing")
            rows.append(row)
            ask = partial(request, row)
            choice = case_lookup(ask, target, route)
            if not choice:
                continue
            jump, index = choice
            page = ask(f"explain rva:{jump:x}[{index}] 1")
            raw = ask(f"asm rva:{target:x} 1")
            row["status"] = "mismatch"
            if not raw.get("lines") or raw["lines"][0]["rva"] != target or not page.get("lines"):
                continue
            if page["lines"][0]["rva"] == target:
                row.update(status="same_entry", verified=True)
            elif re.search(rf"\bfragment from \+0x{target:x}\b", page.get("scope", "")):
                # Folded jumps require a separate check of the raw instruction.
                row["status"] = "fragment"
    return summary(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dfa", type=Path, nargs="+", help="one or more dfa builds to compare")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--opt", choices=("O2", "O3", "Os"), default="O2")
    parser.add_argument("--lookup", nargs=2, type=Path, metavar=("IMAGE", "TARGETS"),
                        help="Compare guards and xref for a whitespace-separated list of hex destination RVAs")
    args = parser.parse_args()
    if args.lookup:
        image, source = args.lookup
        targets = sorted({int(text, 16) for text in source.read_text(encoding="utf-8-sig").split()})
        if not targets or targets[0] < 0 or targets[-1] > 0xffffffff:
            parser.error("Expected one or more 32-bit RVAs")
        for exe in args.dfa:
            for route in ("xref", "guards"):
                result = measure_lookup(exe.resolve(), image, targets, route)
                print(json.dumps(dict(exe=exe.name, route=route, **result)), flush=True)
        return
    code, expected = program()
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "cases.c"
        src.write_text(code)
        for mode in ("pie", "no-pie"):
            image = src.with_suffix("."+mode)
            subprocess.run([args.cc, "-m64", "-"+args.opt, "-f"+mode, "-"+mode, "-nostdlib",
                            "-Wl,-e,dispatch_word_6", "-fasynchronous-unwind-tables",
                            src, "-o", image], check=True)
            for exe in args.dfa:
                result = measure(exe.resolve(), image, expected)
                print(json.dumps(dict(exe=exe.name, cc=args.cc, opt=args.opt, mode=mode, **result)),
                      flush=True)


if __name__ == "__main__":
    main()
