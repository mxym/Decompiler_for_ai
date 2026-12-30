"""Compile wrappers.cpp and costs.cpp separately for Win64, without LTO.
The checker runs DFA only. It never loads or executes a fixture DLL.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess

HEADER = """typedef unsigned U;
typedef unsigned long long Q;
struct Cost { volatile U units, fee; volatile Q total; };
struct Order { volatile U id, flags; Cost base; Cost * volatile current; Cost extra; };
static_assert(sizeof(Cost)==16 && sizeof(Order)==48, "unexpected object layout");
#define EXPORT extern "C" __declspec(dllexport) __declspec(noinline) U
"""

POSITIONS = (1, 2, 3, 4, 5, 6, 8, 12)


def formals(slot, obj):
    return ", ".join([f"U n{i}" for i in range(1, slot)] + [obj])


def examples(returns=False):
    for a in POSITIONS:
        root = f"arg{a}" if a <= 4 else f"*[entry_rsp+0x{a*8:x}]"
        child = "*("+root+"+0x18)"
        for b in POSITIONS:
            if returns:
                for kind, fn, arg, base, offset in (
                    ("member", "member", "v", root, 8),
                    ("loaded", "selected", "v", child, 0),
                    ("guarded", "selected", "v", child, 0),
                    ("identity", "identity", "&v->extra", root, 32),
                    ("choice", "either", "v", "", 0),
                ):
                    name = f"return_{kind}_{a}_{b}"
                    args = ", ".join([str(i*13) for i in range(1, b)] + [arg])
                    guard = "if (!p) return 0; " if kind == "guarded" else ""
                    body = (f"EXPORT {name}({formals(a, 'Order *v')}) {{ Cost *p = {fn}{b}({args}); "
                            f"{guard}U fee=p->fee; p->total=fee; return fee; }}")
                    want = {f"{base}+0x{offset+4:x} read32", f"{base}+0x{offset+8:x} write64"} if base else set()
                    yield name, a, b, body, want
                continue
            for kind, expr, lead, ptr, displacement in (
                ("embedded", "&v->base", "", root, 8),
                ("checked", "&v->extra", "if (!v->id) return 0; ", root, 32),
                ("loaded", "v->current", "", child, 0),
                ("nonnull", "p", "Cost *p = v->current; if (!p) return 0; ", child, 0),
            ):
                name = f"{kind}_{a}_{b}"
                args = ", ".join([str(i*13) for i in range(1, b)] + [expr])
                body = f"EXPORT {name}({formals(a, 'Order *v')}) {{ {lead}return add{b}({args}) + 1; }}"
                want = {f"{ptr}+0x{displacement+4:x} read32", f"{ptr}+0x{displacement+8:x} write64"}
                yield name, a, b, body, want


def generate(dest, returns=False):
    dest.mkdir(parents=True, exist_ok=True)
    if any(dest.iterdir()):
        raise RuntimeError("generate needs an empty directory")
    header = HEADER
    if returns:
        header += '#define GET extern "C" __declspec(dllexport) __declspec(noinline) Cost*\n'
        definitions = [(f"GET {kind}{b}({formals(b, arg)})", stmt) for b in POSITIONS for kind, arg, stmt in (
            ("member", "Order *v", "return &v->base;"),
            ("selected", "Order *v", "return v->current;"),
            ("identity", "Cost *v", "return v;"),
            ("either", "Order *v", "return v->id ? &v->base : &v->extra;"),
        )]
    else:
        definitions = [(f"EXPORT add{b}({formals(b,'Cost *p')})",
                        "volatile U copy[16]; copy[7]=p->fee; p->total=copy[7]; return copy[7];")
                       for b in POSITIONS]
    helpers = [s + " { " + stmt + " }" for s, stmt in definitions]
    (dest/"costs.cpp").write_text(header + "\n".join(helpers)+"\n", encoding="ascii")
    rows = [s+";" for s, _ in definitions] + [ex[3] for ex in examples(returns)]
    (dest/"wrappers.cpp").write_text(header+"\n".join(rows)+"\n", encoding="ascii")


def check(exe, image, details=False, returns=False):
    samples = list(examples(returns))
    locations = [n for n, *_ in samples] if returns else [f"add{b}" for b in POSITIONS]
    queries = [f"asm func:export:{n} 64" for n in locations]
    queries.extend(f"fields export:{n} 64" for n, *_ in samples)
    replies = subprocess.check_output([exe, image, "--session=full", "--json=v1", "--gpu=off"],
                                      input=("\n".join(queries)+"\n").encode(), timeout=60).splitlines()
    rows = list(map(json.loads, replies))
    if len(rows) != len(queries) or any("error" in row or row["limited"] for row in rows):
        raise RuntimeError(f"{image}: missing, failed or truncated query")
    # Check the side of the CALL that actually dereferences the object.
    addresses = {n: {line["rva"] for line in row["lines"]} for n, row in zip(locations, rows)}
    result = Counter()
    for (name, a, b, _, want), row in zip(samples, rows[len(locations):]):
        actual = addresses[name if returns else f"add{b}"]
        found = {line["text"].split(" rax@+" if returns else " via ")[0] for line in row["lines"]
                 if line["rva"] in actual and (returns or " (if " not in line["text"])}
        if not want:
            result.update(controls=1, extra=len(found))
            if details and found:
                print(image.name, name, "ambiguous source", sorted(found))
            continue
        result.update(tasks=1, matched=len(found & want), missed=len(want-found), extra=len(found-want))
        if want == found:
            shape = ("stack" if a > 4 else "reg") + "_to_" + ("stack" if b > 4 else "reg")
            result[shape] += 1
            result[name.split("_")[int(returns)]] += 1
            result["complete"] += 1
        elif details:
            print(image.name, name, "missing", sorted(want-found), "other", sorted(found-want))
    print(image.name, dict(sorted(result.items())))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    create = actions.add_parser("generate")
    create.add_argument("directory", type=Path)
    score = actions.add_parser("check")
    score.add_argument("exe", type=Path)
    score.add_argument("images", type=Path, nargs="+")
    score.add_argument("--details", action="store_true")
    for action in (create, score):
        action.add_argument("--returns", action="store_true", help="check returned addresses in the caller")
    args = parser.parse_args()
    if args.action == "generate":
        generate(args.directory, args.returns)
        return
    total = Counter()
    for image in args.images:
        total.update(check(args.exe.resolve(), image, args.details, args.returns))
    print("total", dict(total))
    if total["extra"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
