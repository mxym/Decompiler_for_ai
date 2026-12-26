"""Build C++ field-use questions. Only the DFA executable is invoked by check."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

HEADER = """typedef unsigned U;
#ifdef _MSC_VER
extern "C" { int _fltused = 1; }
#endif
struct Item { volatile float price, tax; volatile double qty, pack; volatile U units; };
struct Order { volatile U id, flags; Item own; Item * volatile current; };
static_assert(sizeof(Item)==32 && sizeof(Order)==48, "unexpected object layout");
#define EXPORT extern "C" __declspec(dllexport) __declspec(noinline)
"""

OPS = (
    ("sum", "float", "p->price + p->tax", ((0, 32), (4, 32))),
    ("product", "double", "p->qty * p->pack", ((8, 64), (16, 64))),
    ("positive", "U", "p->price > p->tax", ((0, 32), (4, 32))),
    ("enough", "U", "p->qty >= p->pack", ((8, 64), (16, 64))),
    ("wide", "double", "p->tax", ((4, 32),)),
    ("narrow", "float", "static_cast<float>(p->pack)", ((16, 64),)),
    ("mixed", "double", "p->tax + p->qty", ((4, 32), (8, 64))),
    ("raw32", "float", "p->price", ()),
    ("raw64", "double", "p->qty", ()),
    ("integer", "float", "static_cast<float>(p->units)", ()),
)

INTEGER_HEADER = """typedef unsigned U;
struct Item { unsigned char kind, flags; unsigned short group; U id; unsigned long long series; };
struct Order { U id, flags; Item own; Item * volatile current; };
static_assert(sizeof(Item)==16 && sizeof(Order)==32, "unexpected object layout");
#define EXPORT extern "C" __declspec(dllexport) __declspec(noinline)
"""

COMPARISONS = tuple(
    (prefix+name, "U", expr+"->"+name+" == "+hex(literal)+"ULL", ((d, width, literal),))
    for name, d, width, literal in (
        ("kind", 0, 8, 0xa7), ("group", 2, 16, 0xc1d4),
        ("id", 4, 32, 0x81902345), ("series", 8, 64, 0xfffffffffffffff3),
    )
    for prefix, expr in (("plain_", "p"), ("once_", "static_cast<volatile Item*>(p)"))
) + (
    ("raw", "U", "p->id", ()),
    ("other", "U", "p->id == p->group", ()),
    ("mask", "U", "p->flags & 7", ()),
)


def examples(compare=False):
    child_offset, operations = (24, COMPARISONS) if compare else (40, OPS)
    for pos in (1, 2, 3, 4, 5, 6, 8, 12):
        root = f"arg{pos}" if pos <= 4 else f"*[entry_rsp+0x{pos*8:x}]"
        child = f"*({root}+0x{child_offset:x})"
        for kind, arg, setup, obj, offset in (
            ("item", "Item *p", "", root, 0),
            ("own", "Order *v", "Item *p = &v->own; ", root, 8),
            ("loaded", "Order *v", "Item *p = v->current; ", child, 0),
            ("nonnull", "Order *v", "Item *p = v->current; if (!p) return 0; ", child, 0),
        ):
            args = ", ".join([f"U n{i}" for i in range(1, pos)] + [arg])
            for stem, typ, expr, fields in operations:
                name = f"{kind}_{pos}_{stem}"
                body = f"EXPORT {typ} {name}({args}) {{ {setup}return {expr}; }}"
                want = {(f"{obj}+0x{offset+d:x}", *value) for d, *value in fields}
                yield name, body, want


def observations(row, compare=False):
    result = set()
    for line in row["lines"]:
        text = line["text"]
        if " (first pass)" in text or " (if " in text:
            continue
        if compare:
            use = re.search(r" read(?:/write)?(8|16|32|64)\b.*?; cmp (.*)", text.split(" via ")[0])
            if use:
                for val in re.findall(r"0x([0-9a-f]+)", use[2]):
                    result.add((text.split()[0], int(use[1]), int(val, 16)))
            continue
        use = re.search(r" f(32|64) input to ", text)
        if use:
            result.add((text.split()[0], int(use[1])))
    return result


def check(exe, image, details, compare=False):
    items = list(examples(compare))
    commands = "".join("fields "+name+" 64\n" for name, _, _ in items)
    rows = list(map(json.loads, subprocess.check_output(
        [exe, image, "--session", "--gpu=off"], input=commands.encode(), timeout=60).splitlines()))
    if len(rows) != len(items) or any("error" in row or row["limited"] for row in rows):
        raise RuntimeError(f"{image}: missing, failed or truncated query")
    count = Counter()
    for (name, _, want), row in zip(items, rows):
        observed = observations(row, compare)
        count.update(matched=len(want & observed), missed=len(want-observed), extra=len(observed-want))
        if want:
            count.update(tasks=1, complete=int(want == observed))
        else:
            count.update(controls=1, false=int(bool(observed)))
        if observed != want and details:
            print(image.name, name, "missing", sorted(want-observed), "other", sorted(observed-want))
    print(image.name, dict(sorted(count.items())))
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    create = actions.add_parser("generate")
    create.add_argument("source", type=Path)
    score = actions.add_parser("check")
    score.add_argument("exe", type=Path)
    score.add_argument("images", type=Path, nargs="+")
    score.add_argument("--details", action="store_true")
    for action in (create, score):
        action.add_argument("--compare", action="store_true", help="exercise integer constant comparisons")
    args = parser.parse_args()
    if args.action == "generate":
        with args.source.open("x", encoding="ascii") as out:
            out.write(INTEGER_HEADER if args.compare else HEADER)
            for _, body, _ in examples(args.compare):
                out.write(body+"\n")
        return
    total = Counter()
    for image in args.images:
        total.update(check(args.exe.resolve(), image, args.details, args.compare))
    print("total", dict(total))
    if total["extra"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
