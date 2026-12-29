"""Regenerate the optional x86-64 Linux ABI table from the local system headers.

Developer tool only. Run on glibc Linux with Clang and GNU readelf. Use
the same target headers and libraries, and review the resulting diff.
Only fixed scalar/pointer contracts with a public default version are
eligible. ELF symbol names alone never enable a contract in DFA.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess


HEADERS = """
assert ctype dirent dlfcn errno fcntl fenv fnmatch getopt glob grp iconv inttypes
langinfo libintl limits locale malloc math memory mntent netdb netinet/in arpa/inet poll
pthread pwd regex sched search semaphore setjmp signal spawn stdarg stdint stdio
stdlib string strings sys/file sys/ioctl sys/mman sys/resource sys/select
sys/socket sys/stat sys/statvfs sys/time sys/times sys/uio sys/utsname sys/wait
termios time unistd utime wchar wctype
""".split()
PREAMBLE = "#define _GNU_SOURCE 1\n" + "".join(f"#include <{h}.h>\n" for h in HEADERS)


def run(*args, source=""):
    return subprocess.check_output(args, text=True, input=source, env=dict(os.environ, LC_ALL="C"))


def exported(path):
    header = run("readelf", "-hW", path)
    if "X86-64" not in header or "ELF64" not in header:
        raise ValueError(f"Expected x86-64 library: {path}")
    found = {}
    functions = {}
    for line in run("readelf", "--dyn-syms", "-W", path).splitlines():
        fields = line.split()
        if len(fields) < 8 or fields[3] not in ("FUNC", "IFUNC") or fields[6] == "UND":
            continue
        match = re.fullmatch(r"([a-zA-Z_]\w*)@@GLIBC_(\d+(?:\.\d+)+)", fields[7])
        if match:
            name, version = match.groups()
            if name in found:
                raise ValueError(f"Duplicate default version: {name}")
            found[name] = version
            if (fields[3] == "FUNC" and fields[5] == "DEFAULT" and fields[6].isdigit()
                    and int(fields[1], 16) and int(fields[2], 0)):
                functions[name] = (fields[4], fields[1], fields[2], fields[6])
    # A public weak alias and the strong spelling must occupy exactly
    # the same function. Do not strip underscores on input binaries.
    aliases = {}
    for name, (binding, *where) in functions.items():
        if binding != "GLOBAL" or not name.startswith("__"):
            continue
        peer = name[2:]
        if functions.get(peer) == ("WEAK", *where):
            aliases[name] = peer
    return found, aliases


def declarations(clang):
    opts = [clang, "-std=gnu11", "-fno-builtin", "-D_FORTIFY_SOURCE=2", "-O1", "-Wno-deprecated-declarations", "-x", "c"]
    ast = json.loads(run(*opts, "-fsyntax-only", "-Xclang", "-ast-dump=json", "-", source=PREAMBLE))
    decls = {}
    parameters = {}
    def non_scalar(t):
        name = t.get("desugaredQualType", t["qualType"])
        return bool(re.search(r"\b(struct|union)\b", name)) and "*" not in name

    for node in ast["inner"]:
        if (node["kind"] != "FunctionDecl" or node.get("isImplicit") or
                node.get("storageClass") == "static"):
            continue
        name = node["name"]
        if name != node.get("mangledName", name):
            continue
        items = node.get("inner", ())
        arguments = [x["type"] for x in items if x["kind"] == "ParmVarDecl"]
        if any(map(non_scalar, arguments)):
            continue
        args = len(arguments)
        if (node.get("variadic") or (not args and "(void)" not in node["type"]["qualType"]) or
                any(x["kind"] in {"NoReturnAttr", "ReturnsTwiceAttr", "AsmLabelAttr"}
                    for x in items)):
            continue
        decls[name] = args
        parameters[name] = [t["qualType"] for t in arguments]
    return opts, decls, parameters


def layout(param):
    # Accept both typed LLVM pointers and opaque pointers (Clang 15+).
    if re.match(r"^.+\([^)]*\)\*+(?:\s|$)", param.strip()):
        return "p"
    kind = param.strip().split()[0]
    if kind.endswith("*") or kind == "ptr":
        return "p"
    return {"i64": "q", "i32": "i", "i16": "w", "i8": "b", "float": "s",
            "double": "d"}.get(kind)


def split_types(args):
    depth = start = 0
    for i, ch in enumerate(args):
        if ch in "([{<":
            depth += 1
        elif ch in ")]}>":
            depth -= 1
        elif not depth and ch == ",":
            yield args[start:i]
            start = i+1
    if args:
        yield args[start:]


def fortified(opts, names, table, parameters):
    # A checked copy may only be declared as a compiler builtin. Ask
    # Clang for the actual external call, using unknown sizes so that
    # the object-size check cannot fold away. Exclude printf variants,
    # which have additional flags and a different argument order.
    headers = run(*opts, "-E", "-dD", "-", source=PREAMBLE)
    builtins = set(re.findall(r"__builtin_(__\w+_chk)\s*\(", headers))
    probes = []
    expected = {}
    for name in sorted(builtins & names):
        base = name[2:-4]
        if base not in table or base.endswith("printf") or len(table[base]) >= 6:
            continue
        params = parameters[base] + ["size_t"]
        if not all(re.fullmatch(r"[\w\s*]+", p) for p in params):
            continue
        values = [f"a{i}" for i in range(len(params))]
        types = ", ".join(f"{t} {v}" for t, v in zip(params, values))
        probes.append(f"#if __has_builtin(__builtin_{name})\n"
                      f"void dfac_{base}({types}) {{ (void)__builtin_{name}({', '.join(values)}); }}\n"
                      f"#endif\n")
        expected[name] = table[base] + "q"
    for name, shape in lowered(opts, "".join(probes), {n: len(s) for n, s in expected.items()}):
        if expected[name] == shape:
            yield name, shape


def signatures(opts, names, decls):
    # Let Clang resolve typedefs, sizes and aliases. Check both the source
    # arity and the lowered ABI to exclude hidden returns / split aggregates.
    probes = "".join(f"__typeof__(&{n}) const dfap_{n} = &{n};\n" for n in sorted(names))
    yield from lowered(opts, probes, {n: decls[n] for n in names})


def lowered(opts, probes, decls):
    ir = run(*opts, "-S", "-emit-llvm", "-o", "-", "-", source=PREAMBLE+probes)
    excluded = set(re.findall(r"^attributes (#\d+) = \{.*\b(?:returns_twice|noreturn)\b",
                              ir, re.MULTILINE))
    for line in ir.splitlines():
        if not line.startswith("declare "):
            continue
        match = re.fullmatch(r"declare [^@{},]+ @(\w+)\((.*)\)(?: local_unnamed_addr)?(?: (#\d+))?", line)
        if not match:
            continue
        name, args, attrs = match.groups()
        if name not in decls or attrs in excluded or any(x in line for x in (
                "sret", "byval", "inalloca", "inreg", "swiftself", "nest ", "x86_")):
            continue
        params = list(map(layout, split_types(args))) if args else []
        if None in params or len(params) != decls[name]:
            continue
        shape = "".join(params)
        xmm = shape.count("s")+shape.count("d")
        if xmm <= 8 and len(shape)-xmm <= 6:
            yield name, shape


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--libc", default="/lib/x86_64-linux-gnu/libc.so.6")
    parser.add_argument("--libm", default="/lib/x86_64-linux-gnu/libm.so.6")
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parents[1]
                        / "src/core/native_sysv_libc.inc")
    args = parser.parse_args()
    (libc, calias), (libm, malias) = exported(args.libc), exported(args.libm)
    opts, decls, parameters = declarations(args.clang)
    names = (libc.keys() | libm.keys()) & decls.keys()
    # -fno-builtin can suppress returns_twice in LLVM IR. These transfers
    # require their own control-flow semantics, even with a fixed signature.
    names -= {"setjmp", "_setjmp", "__sigsetjmp", "sigsetjmp", "fork", "vfork",
              "getcontext", "swapcontext"}
    table = dict(signatures(opts, names, decls))
    table.update(fortified(opts, libc.keys() - decls.keys(), table, parameters))
    assert table["memcpy"] == "ppq" and table["memset"] == "piq" and table["ldexp"] == "di"
    assert not table.keys() & {"printf", "open", "abort", "exit", "setjmp", "longjmp"}
    rows = ["// Generated by tools/sysv_headers.py for x86-64 Linux, fixed scalar inputs only.",
            "// GLIBC default version, provider, then inputs in declaration order.",
            "// q/i/w/b = 64/32/16/8 integer bits, p = pointer, d/s = double/float."]
    coverage = set()
    for name in sorted(libc.keys() | libm.keys()):
        for provider, symbols, aliases in (("Libc", libc, calias), ("Libm", libm, malias)):
            if name not in symbols:
                continue
            target = name if name in decls or name in table else aliases.get(name)
            if target in table:
                coverage.add(name)
                rows.append(f'    {{"{name}","{symbols[name]}",{provider},"{table[target]}"}},')
    args.output.write_text("\n".join(rows)+"\n", encoding="ascii")
    print(f"{len(coverage)} unambiguous fixed x86-64 ABI contracts")


if __name__ == "__main__":
    main()
