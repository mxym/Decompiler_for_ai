"""Generate Win64 C++ field assignments and check their observed value origins.

Only DFA is run. Each fixture is input data, never loaded or executed.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import struct
import subprocess


SLOTS = (1, 2, 3, 4, 5, 6, 8, 12)
HEADER = """#ifdef _MSC_VER
extern "C" { int _fltused=0; }
#endif
typedef unsigned char B;
typedef unsigned short H;
typedef unsigned U;
typedef unsigned long long Q;
struct Cost { volatile U units; volatile H tag; volatile B flag, id; volatile Q total; volatile float ratio; volatile double rate; };
struct Bill { volatile Q code; Cost fees; Cost *volatile current; };
static_assert(sizeof(Cost)==32 && sizeof(Bill)==48,"unexpected layout");
#define STORE extern "C" __declspec(dllexport) __declspec(noinline) void
"""
VALUES = (
    ("u8", "B", "fees.flag", 8, 6, 0xa7),
    ("u16", "H", "current->tag", 16, 4, 0xfffe),
    ("u32", "U", "fees.units", 32, 0, 0x81234567),
    ("u64", "Q", "current->total", 64, 8, 0xfedcba9812345678),
    ("f32", "float", "fees.ratio", 32, 16, None),
    ("f64", "double", "current->rate", 64, 24, None),
)


def input_name(k):
    return f"arg{k}" if k <= 4 else f"*[entry_rsp+0x{8*k:x}]"


def location(base, field, offset, bits):
    if field.startswith("current"):
        base = f"*({base}+0x28)"
    else:
        offset += 8
    return f"{base}+0x{offset:x} write{bits}"


def examples():
    for a in SLOTS:
        base = input_name(a)
        for b in SLOTS:
            if b == a:
                continue
            args = [f"U n{i}" for i in range(1, max(a, b)+1)]
            args[a-1] = "Bill *p"
            for key, typ, field, bits, offset, integer in VALUES:
                args[b-1] = typ+" v"
                value = f"entry.xmm{b-1}" if integer is None and b <= 4 else input_name(b)
                name = f"assign_{key}_{a}_{b}"
                body = f"STORE {name}({', '.join(args)}) {{ p->{field}=v; }}"
                yield name, body, location(base, field, offset, bits), value, key
            for key, expr, field, bits, offset in (("sum", "v+13u", "units", 32, 8),
                                                    ("mul", "v*3.0", "rate", 64, 32)):
                args[b-1] = "U v" if key == "sum" else "double v"
                name = f"transform_{key}_{a}_{b}"
                body = f"STORE {name}({', '.join(args)}) {{ p->fees.{field}={expr}; }}"
                yield name, body, f"{base}+0x{offset:x} write{bits}", None, key
        for key, typ, field, bits, offset, integer in VALUES[:4]:
            args = [f"U n{i}" for i in range(1, a)] + ["Bill *p"]
            for tag, val in (("zero", 0), ("const", integer)):
                name = f"assign_{tag}_{key}_{a}"
                suffix = "ull" if bits == 64 else "u"
                body = f"STORE {name}({', '.join(args)}) {{ p->{field}={hex(val)}{suffix}; }}"
                yield name, body, location(base, field, offset, bits), hex(val), tag+key


def copies():
    for a in SLOTS:
        for b in SLOTS:
            if a == b:
                continue
            args = [f"U n{i}" for i in range(1, max(a, b)+1)]
            args[a-1], args[b-1] = "Bill *p", "Bill *q"
            for kind, _, field, bits, delta, _ in VALUES:
                member = field.split(".")[-1].split(">")[-1]
                other = ("fees." if field.startswith("current") else "current->")+member
                source = location(input_name(b), other, delta, bits).replace(" write", " read")
                target = location(input_name(a), field, delta, bits)
                name = f"copy_{kind}_{a}_{b}"
                body = f"STORE {name}({', '.join(args)}) {{ p->{field}=q->{other}; }}"
                yield name, body, target, source, kind
            for kind, statement in (
                ("guard", "U v=q->fees.units; if (v) p->fees.units=v;"),
                ("spill", "volatile U v=q->fees.units; p->fees.units=v;"),
                ("sum", "p->fees.units=q->fees.units+1u;"),
                ("mul", "p->fees.rate=q->fees.rate*2.0;"),
                ("wide", "p->fees.total=q->fees.units;"),
            ):
                expect = kind in ("guard", "spill")
                read = input_name(b)+"+0x8 read32" if expect else None
                write = input_name(a)+{"mul": "+0x20 write64", "wide": "+0x10 write64"}.get(kind, "+0x8 write32")
                name = f"copy_{kind}_{a}_{b}"
                yield name, f"STORE {name}({', '.join(args)}) {{ {statement} }}", write, read, kind


def constants():
    for a in SLOTS:
        args = [f"U n{i}" for i in range(1, a)] + ["Bill *p"]
        for key, typ, field, bits, offset, _ in VALUES[4:]:
            member = field.split(".")[-1].split(">")[-1]
            for which, prefix in (("member", "fees."), ("pointer", "current->")):
                dest = prefix+member
                for kind, number in (("cost", 1.5), ("credit", -137.25), ("negzero", -0.0), ("mutable", None)):
                    name = f"{kind}_{which}_{key}_{a}"
                    literal = "shared_"+key if number is None else str(number)+("f" if typ == "float" else "")
                    body = f"STORE {name}({', '.join(args)}) {{ p->{dest}={literal}; }}"
                    value = None if number is None else hex(int.from_bytes(
                        struct.pack("<f" if bits == 32 else "<d", number), "little"))
                    yield name, body, location(input_name(a), dest, offset, bits), value, key


def check(exe, image, details, copy, samples):
    commands = "".join(f"fields export:{name} 64\n" for name, *_ in samples)
    replies = subprocess.check_output([exe, image, "--session", "--json=v1", "--gpu=off"],
                                      input=commands.encode("ascii"), timeout=60).splitlines()
    if len(replies) != len(samples):
        raise RuntimeError(f"missing replies for {image}")
    count = Counter()
    for (name, _, access, value, group), row in zip(samples, map(json.loads, replies)):
        if "error" in row or row["limited"]:
            raise RuntimeError((image, name, row))
        lines = [line["text"] for line in row["lines"]]
        if copy:
            loads = [line["rva"] for line in row["lines"] if value and
                     (line["text"] == value or line["text"].startswith(value+" "))]
            expected = access+f"; copy@+{loads[0]:x}" if len(loads) == 1 else ""
            found = [s for s in lines if "; copy@+" in s]
        else:
            expected = access+"; store "+value if value else ""
            found = [s.split(" value@+")[0].split(" load@+")[0] for s in lines if "; store " in s]
        address = any(s == access or s.startswith(access+"; ") for s in lines)
        match = bool(expected and expected in found)
        extra = len(found)-int(match)
        count.update(tasks=int(bool(value)), controls=int(not value), matched=match,
                     extra=extra, missing_access=int(not address))
        if match:
            count[group] += 1
        elif details and (value or extra or not address):
            print(image.name, name, expected, lines)
    print(image.name, dict(count))
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    create = commands.add_parser("generate")
    create.add_argument("source", type=Path)
    score = commands.add_parser("check")
    score.add_argument("exe", type=Path)
    score.add_argument("images", type=Path, nargs="+")
    score.add_argument("--details", action="store_true")
    for action in (create, score):
        mode = action.add_mutually_exclusive_group()
        mode.add_argument("--copies", action="store_true", help="check field-to-field copies")
        mode.add_argument("--constants", action="store_true", help="check fixed and writable scalar data")
    args = parser.parse_args()
    samples = list(copies() if args.copies else constants() if args.constants else examples())
    if args.action == "generate":
        with args.source.open("x", encoding="ascii") as out:
            out.write(HEADER)
            if args.constants:
                out.write("volatile float shared_f32=1.5f;\nvolatile double shared_f64=-137.25;\n")
            out.write("\n".join(body for _, body, *_ in samples)+"\n")
        return
    total = Counter()
    for image in args.images:
        total.update(check(args.exe.resolve(), image, args.details, args.copies, samples))
    print("total", dict(total))
    if total["extra"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
