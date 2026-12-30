"""One exact external write. All generated functions are static fixtures."""
import struct

from test_native_callsite import run, text
from test_native_elf import image
from test_native_query import program


def check(exe, root):
    def query(body, commands, windows=False, project=""):
        raw = bytes.fromhex(body)
        if windows:
            path = root / "writer.dll"
            data, entries = program([b"\xc3", raw])
            assert entries == [0x1000, 0x1010]
        else:
            path = root / "writer.so"
            data = image()
            assert len(raw) <= 16
            data[0x220:0x220+len(raw)] = raw
            for at in (0x440, 0x540):
                struct.pack_into("<Q", data, at, len(raw))
        path.write_bytes(data)
        return run(exe, path, commands, project)

    for win, width, src, reg, base in ((False, 32, "0f ce 89 37", "esi", "rdi"),
                                      (True, 64, "48 0f ca 48 89 11", "rdx", "rcx")):
        address = "1010" if win else "1020"
        rows = [f"{reg} = bswap{width}(entry.{reg})", f"mem{width}[entry.{base}] = {reg}", "ret"]
        for sig in ("", f"{address} void save(u64 {reg}, u8 value)\n",
                    f"{address} void save(u8 dst, u{width} entry)\n"):
            brief, full = query(src+" c3", ["explain "+address, "explain detail=full "+address], win, sig)
            assert text(brief).splitlines() == rows, brief
            assert text(full).splitlines() == [s+";" for s in rows[:-1]]+["ret();"], full

    for width in (32, 64):
        prefix = "48 " if width == 64 else ""
        reg = "rax" if width == 64 else "eax"
        body = "f3 0f 1e fa " + prefix + "8b 07 " + prefix + "0f c8 " + prefix + "89 07 c3"
        want = [f"{reg} = mem{width}[entry.rdi]", f"{reg} = bswap{width}({reg})",
                f"mem{width}[entry.rdi] = {reg}", "ret"]
        # The address must stay the original RDI even if the parameter is
        # named after the destination, or its declared width is wrong.
        for kind in ("u64", "u8"):
            brief, full = query(body, ["explain 1020", "explain detail=full 1020"],
                                project=f"1020 void swap({kind} {reg})\n")
            assert text(brief).splitlines() == want, brief
            assert text(full).splitlines() == [s+";" for s in want[:-1]]+["ret();"], full
        # This path does not model a declared result, even in EAX/RAX.
        for answer in query(body, ["explain 1020", "explain detail=full 1020"],
                            project=f"1020 u{width} read_and_swap(u64 p)\n"):
            assert f"bswap{width}(" not in text(answer), answer
        commands = ["asm func:1020 20", "explain 1020 20"]
        for i in range(4):
            commands.extend([f"explain 1020 1 {i}", "asm @1 1"])
        asm, brief, *pages = query(body, commands)
        assert text(brief).splitlines() == want, brief
        assert len(asm["lines"]) == 5
        for i, item in enumerate(asm["lines"][1:]):
            line, raw = pages[2*i:2*i+2]
            assert text(line) == want[i] and line["lines"][0]["rva"] == item["rva"]
            assert raw["lines"] == [item]

    # Each counterexample retains ordinary output, including every access.
    for code in ("0f cf 89 3f c3",              # swap destroys the base
                 "8b 3f 0f cf 89 3f c3",        # load destroys the base
                 "8b 07 0f c8 89 06 c3",        # different pointer
                 "8b 07 0f c8 89 47 01 c3",     # partial overlap
                 "8b 07 0f c8 48 89 07 c3",     # wider store
                 "48 8b 07 0f c8 89 07 c3",     # wider load
                 "8b 07 0f c8 89 37 c3",        # unrelated source
                 "0f c8 89 07 c3",              # unknown incoming accumulator
                 "0f ce 64 89 37 c3",           # FS override
                 "65 8b 07 0f c8 89 07 c3",     # GS override
                 "f3 0f ce 89 37 c3",           # extra legacy prefix
                 "0f ce 67 89 37 c3",           # address-size override
                 "0f ce 89 34 57 c3",           # indexed address
                 "0f ce 89 37 89 37 c3",        # second store
                 "0f ce 74 00 89 37 c3",        # intermediate branch
                 "0f ce e8 00 00 00 00 89 37 c3",
                 "0f ce 89 37 c2 08 00",        # RET has an adjustment
                 "0f ce 89 37 cb",              # far return
                 "0f ce 89 37 c3 90",           # unvisited byte
                 "0f ce 89 37",                 # no return
                 "66 c1 c6 08 66 89 37 c3"):    # ROL16 also writes flags
        for answer in query(code, ["explain 1020 20", "explain detail=full 1020 20"]):
            assert "bswap32(" not in text(answer) and "bswap64(" not in text(answer), (code, answer)
