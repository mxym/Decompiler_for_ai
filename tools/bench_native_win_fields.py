"""Generate small Win64 C programs and check fixed offsets reported by fields.

Build ledger.c and adjust.c as separate translation units, without LTO, and
link them into a DLL. No sample is executed. See docs/devlog for build flags.
Count saved-home and first-iteration assumptions separately from unqualified
matches. Pass --dispatch to both commands to use linked-list switches or
--stack to mix register inputs with incoming Win64 slots 5, 6 and 8.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess


HEADER = """typedef unsigned int U;
typedef unsigned long long Q;
typedef struct { volatile U item[12]; volatile Q total[4]; } Bill;
#define FN __declspec(dllexport) __declspec(noinline) U
"""
NODE = """typedef struct Node {
    volatile U tag, value[16];
    struct Node * volatile next;
} Node;
"""
PROTOTYPES = """U adjust(U n);
void replace(Bill **p, Bill *other);
Bill *choose(Bill *a, Bill *b, U key);
"""
HELPERS = """U adjust(U n) { return n * 13u + 1u; }
void replace(Bill **p, Bill *other) { *p = other; }
Bill *choose(Bill *a, Bill *b, U key) { return (key & 4) ? a : b; }
"""


def cases(stack=False):
    positions = (0, 1, 2, 3, 4, 5, 7) if stack else range(4)
    for j in positions:
        for k in positions:
            if j == k or (stack and max(j, k) < 4):
                continue
            args = [f"U u{i}" for i in range(max(4, j+1, k+1))]
            args[j], args[k] = "Bill *a", "Bill *b"
            key, num = [f"u{i}" for i in range(4) if i not in (j, k)][:2]
            for bits in (32, 64):
                index = (j + k*2 + 1) % 12
                offset = 4*index if bits == 32 else 48 + 8*(index % 4)
                x = f"a->item[{index}]" if bits == 32 else f"a->total[{index % 4}]"
                before = f"U r = adjust({key}); "
                read = (j+1, offset, bits, "read")
                put = (j+1, offset, bits, "write")
                second = (k+1, 20, 32, "read")
                other = (k+1, 32, 32, "write")

                def case(kind, code, *effects):
                    name = f"{kind}_a{j+1}b{k+1}_{bits}"
                    return name, f"FN {name}({', '.join(args)}) {{ {code} }}", set(effects)

                yield case("simple", f"return (U){x};", read)
                yield case("call", before + f"return (U){x} + r;", read)
                yield case("two", before + f"if (r & 1) return b->item[5]; return (U){x};", second, read)
                yield case("loop", before + f"while (r > 2) {{ {x} += r; r -= 2; }} return r;", read, put)
                yield case("store", before + f"{x} = r; b->item[8] = {num}; return r;", put, other)
                yield case("local", f"if (!{key}) return 0; {x} = b->item[5] + {num}; return (U){x};",
                           put, read, second)
                yield case("again", before + f"{x} = r; return a->item[11];", put, (j+1, 44, 32, "read"))
                yield case("early", f"U v = b->item[5]; if ({key}) return adjust(v); return (U){x}+v;", second, read)
                yield case("exchange", f"replace(&a,b); return (U){x};", (k+1, offset, bits, "read"))
                # No unique argument can explain an opaque conditional return.
                yield case("unknown", f"a=choose(a,b,{key}); return (U){x};")
                yield case("guard", f"if (!a || !b) return 0; if ({key}) {{b->item[8]=1; return 1;}} "
                           f"{x} += 2; return 0;", read, put, other)
                yield case("rotate", f"while ({key}) {{ b->item[8]={key}--; if ({x}) break; }} return {num};",
                           other, read)


def dispatch_cases():
    """Read one payload per node and then replace the only object pointer."""
    for j in range(4):
        for size in (8, 12, 16):
            args = [f"U u{i}" for i in range(4)]
            args[j] = "Node *p"
            name = f"walk_a{j+1}_{size}"
            want = {(j+1, 0, 32, "read"), (j+1, 72, 64, "read")}
            lines = [f"FN {name}({', '.join(args)}) {{", "    U sum = 0;",
                     "    while (p) {", "        switch (p->tag) {"]
            for i in range(size):
                operation = ("+", "^", "-")[i % 3]
                lines.append(f"        case {i}: sum {operation}= p->value[{i}]; break;")
                want.add((j+1, 4 + 4*i, 32, "read"))
            lines += ["        }", "        p = p->next;", "    }", "    return sum;", "}"]
            yield name, "\n".join(lines), want


FIXED = re.compile(r"(?:arg([1-4])|\*\[entry_rsp\+0x([0-9a-f]+)\])\+0x([0-9a-f]+) (read/write|read|write)(\d+)\b")


def fixed_field(text):
    match = FIXED.match(text)
    if not match:
        return None
    arg, slot, offset, action, width = match.groups()
    if slot:
        arg, remainder = divmod(int(slot, 16), 8)
        if remainder or arg < 5:
            raise ValueError(f"Invalid Win64 field base in {text}")
    return int(arg), int(offset, 16), int(width), action


def fixed_fields(text):
    """A selected base contributes two possible field accesses."""
    sources = [text]
    selected = re.fullmatch(r"\([^?]+ \? (arg[1-4]\+0x[\da-f]+) : (arg[1-4]\+0x[\da-f]+)\) (.+)", text)
    if selected:
        sources = [selected[k] + " " + selected[3] for k in (1, 2)]
    for source in sources:
        field = fixed_field(source)
        if field:
            yield field


def measure(exe, image, details, dispatch=False, stack=False):
    samples = list(dispatch_cases() if dispatch else cases(stack))
    commands = "".join(f"fields {name} 4096\n" for name, _, _ in samples)
    raw = subprocess.check_output([exe, image, "--session=full", "--json=v1", "--gpu=off"],
                                  input=commands.encode("ascii"), timeout=90)
    replies = raw.splitlines()
    if len(replies) != len(samples):
        raise RuntimeError(f"{image} returned {len(replies)} replies for {len(samples)} requests")
    total = Counter()
    for (name, _, expected), response in zip(samples, replies):
        row = json.loads(response)
        if "error" in row or row["limited"]:
            raise RuntimeError((image, name, row))
        found, conditional = set(), set()
        other = []
        for line in row["lines"]:
            fields = list(fixed_fields(line["text"]))
            if not fields:
                other.append(line["text"])
                continue
            qualified = "(if saved args intact)" in line["text"] or "(first pass)" in line["text"]
            dest = conditional if qualified else found
            for arg, offset, width, action in fields:
                for part in action.split("/"):
                    dest.add((arg, offset, width, part))
        conditional -= found
        missing = expected - found - conditional
        extra = (found | conditional) - expected
        total.update(functions=1, expected=len(expected), matched=len(found & expected),
                     conditional=len(conditional & expected), missing=len(missing),
                     unexpected=len(extra), other_rows=len(other))
        if details and (missing or extra or other or conditional):
            print(image.name, name, "conditional", sorted(conditional), "missing", sorted(missing),
                  "unexpected", sorted(extra), "other", other)
    print(image.name, dict(total))
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    gen = commands.add_parser("generate", help="write two C sources into a new or empty directory")
    gen.add_argument("directory", type=Path)
    check = commands.add_parser("check", help="measure one or more compiled DLLs")
    check.add_argument("exe", type=Path)
    check.add_argument("images", type=Path, nargs="+")
    check.add_argument("--details", action="store_true")
    for cmd in (gen, check):
        mode = cmd.add_mutually_exclusive_group()
        mode.add_argument("--dispatch", action="store_true", help="use linked-list switch cases")
        mode.add_argument("--stack", action="store_true", help="include pointers in stack slots 5, 6 and 8")
    args = parser.parse_args()
    if args.action == "generate":
        args.directory.mkdir(parents=True, exist_ok=True)
        if any(args.directory.iterdir()):
            parser.error("generate needs a new or empty output directory")
        source = dispatch_cases() if args.dispatch else cases(args.stack)
        functions = "\n".join(s for _, s, _ in source) + "\n"
        declarations = NODE if args.dispatch else PROTOTYPES
        (args.directory / "ledger.c").write_text(HEADER + declarations + functions, encoding="ascii")
        (args.directory / "adjust.c").write_text(HEADER + HELPERS, encoding="ascii")
        return
    total = Counter()
    for image in args.images:
        total.update(measure(args.exe.resolve(), image, args.details, args.dispatch, args.stack))
    print("total", dict(total))
    if total["unexpected"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
