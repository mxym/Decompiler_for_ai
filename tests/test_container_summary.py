"""Container summaries need a declared type and independently checked fields."""
import json
from pathlib import Path
from struct import pack, pack_into
import subprocess
import sys
import tempfile
from unittest.mock import patch

from test_native_debug import with_elf
import test_native_pdb as cv


class Dwarf:
    def __init__(self, language):
        self.code = bytes.fromhex("488b4708 c3")
        self.abbrev = bytearray()
        self.info = bytearray(4) + pack("<HBBIBQIB", 5, 1, 8, 0, 1, 0x401020, len(self.code), language)
        # Tags and forms follow the existing synthetic DWARF indexing fixtures.
        for abbrev, tag, children, fields in (
            (1, 0x11, 1, (0x11, 1, 0x12, 6, 0x13, 11)),
            (2, 0x24, 0, (0xb, 11, 0x3e, 11)),
            (3, 0xf, 0, (0x49, 19)),
            (4, 0x39, 1, (3, 8)),
            (5, 0x13, 1, (3, 8, 0xb, 11)),
            (6, 0xd, 0, (3, 8, 0x49, 19, 0x38, 11)),
            (7, 0x2e, 1, (3, 8, 0x49, 19, 0x11, 1, 0x12, 6)),
            (8, 5, 0, (3, 8, 0x49, 19)),
            (9, 0x17, 0, (0xb, 11)),
            (10, 0xd, 0, (0x49, 19, 0x38, 11)),
            (11, 0x10, 0, (0x49, 19)),
        ):
            self.abbrev.extend((abbrev, tag, children, *fields, 0, 0))
        self.abbrev.append(0)
        self.u64 = self.add(bytes([2, 8, 7]))
        self.i32 = self.add(bytes([2, 4, 5]))
        self.u8 = self.add(bytes([2, 1, 7]))
        self.p32 = self.add(pack("<BI", 3, self.i32))
        self.p8 = self.add(pack("<BI", 3, self.u8))

    def add(self, data):
        at = len(self.info)
        self.info.extend(data)
        return at

    def namespace(self, name):
        self.add(b"\x04" + name.encode() + b"\0")

    def close(self):
        self.add(b"\0")

    def struct(self, name, size, *fields):
        ref = self.add(b"\x05" + name.encode() + b"\0" + bytes([size]))
        for field, ty, offset in fields:
            self.add((b"\x06" + field.encode() + b"\0" if field else b"\x0a") + pack("<IB", ty, offset))
        self.close()
        return ref

    def finish(self, entries):
        self.add(b"\x07observe\0" + pack("<IQI", self.u64, 0x401020, len(self.code)))
        for name, ty in entries:
            self.add(b"\x08" + name.encode() + b"\0" + pack("<I", ty))
        self.close()
        self.close()
        pack_into("<I", self.info, 0, len(self.info)-4)
        data = with_elf({".debug_info": self.info, ".debug_abbrev": self.abbrev})
        data[0x220:0x220+len(self.code)] = self.code
        for size in (0x440, 0x540):
            pack_into("<Q", data, size, len(self.code))
        return data


def cpp_fixture(issue=None):
    d = Dwarf(0x2b)
    impl = d.struct("Impl", 24, ("_M_start", d.p32, 0),
                    ("_M_finish", d.p8 if issue == "element" else d.p32, 8),
                    ("_M_end_of_storage", d.p32, 15 if issue == "overlap" else 16))
    data = d.struct("Data", 8, ("_M_p", d.p8, 0))
    extent = d.struct("Extent", 8, ("_M_extent_value", d.u64, 0))
    union = d.add(bytes([9, 16]))
    d.namespace("custom" if issue == "namespace" else "std")
    vec_name = "vector<int, std::allocator<int> >" if issue != "bool" else "vector<bool, std::allocator<bool> >"
    vec = d.struct(vec_name, 24 + (issue == "size"), ("_M_impl", impl, 0))
    view = d.struct("basic_string_view<char, std::char_traits<char> >", 16,
                    ("_M_len", d.u64, 0), ("_M_str", d.p8, 8))
    span = d.struct("span<int const, 18446744073709551615>", 16, ("_M_ptr", d.p32, 0), ("_M_extent", extent, 8))
    d.namespace("__cxx11")
    string = d.struct("basic_string<char, std::char_traits<char>, std::allocator<char> >", 32,
                      ("_M_dataplus", data, 0), ("_M_string_length", d.u64, 8), ("", union, 16))
    d.close()
    d.close()
    lookalike = d.struct(vec_name, 24, ("_M_impl", impl, 0))
    entries = []
    for name, ty in (("v", vec), ("s", string), ("span", span), ("view", view), ("lookalike", lookalike)):
        entries.append((name, d.add(pack("<BI", 11, ty))))
    if issue == "interior":
        entries[0] = ("v", d.add(pack("<BI", 11, vec + 1)))
    return d.finish(entries)


def rust_fixture(issue=None):
    d = Dwarf(0x2b if issue == "language" else 0x1c)
    marker = d.struct("PhantomData<u8>", 0)
    global_allocator = d.struct("Global", 0)
    nonnull = d.struct("NonNull<u8>", 8, ("pointer", d.p8, 0))
    unique = d.struct("Unique<u8>", 8, ("pointer", nonnull, 0), ("_marker", marker, 8))
    cap = d.struct("Cap", 8, ("__0", d.u64, 0))
    if issue == "legacy":
        buf = d.struct("RawVec<u8>", 16, ("ptr", unique, 0), ("cap", d.u64, 8))
    else:
        inner = d.struct("RawVecInner", 16, ("ptr", unique, 8),
                         ("cap", cap, 8 if issue == "overlap" else 0), ("alloc", global_allocator, 16))
        buf = d.struct("RawVec<u8>", 16, ("inner", inner, 0), ("_marker", marker, 16))
    d.namespace("alloc")
    d.namespace("vec")
    vec = d.struct("Vec<u8, alloc::alloc::Global>", 24, ("buf", buf, 0), ("len", d.u64, 16))
    d.close()
    d.namespace("string")
    string = d.struct("String", 24, ("vec", vec, 0))
    d.close()
    d.close()
    slice_type = d.struct("&[i32]", 16, ("data_ptr", d.p32, 0), ("length", d.u8 if issue == "thin_length" else d.u64, 8))
    str_type = d.struct("&str", 16, ("data_ptr", d.p8, 0), ("length", d.u64, 8))
    return d.finish([("v", vec), ("s", string), ("slice", slice_type), ("text", str_type)])


def pdb_fixture(type_name):
    def member(name, ty, offset):
        data = pack("<HHIH", 0x150d, 3, ty, offset) + name + b"\0"
        return data + bytes(range(0xf0 + (-len(data) % 4), 0xf0, -1))

    def types(**options):
        body = b"".join((
            cv.record(0x1203, member(b"_Mydata", 0x674, 0) + member(b"_Mysize", 0x77, 8)),
            cv.record(0x1505, pack("<HHIIIH", 2, 0, 0x1000, 0, 0, 16) + type_name + b"\0"),
            cv.record(0x1002, pack("<II", 0x1001, 0x1000c)),
            cv.record(0x1201, pack("<II", 1, 0x1002)),
            cv.record(0x1008, pack("<IHHI", 0x77, 0, 1, 0x1003)),
        ))
        header = pack("<IIIIIHHIIIIIIII", 20040203, 56, 0x1000, 0x1005, len(body),
                      6, 0xffff, 4, 0x3ffff, 0, 20, 20, 8, 0, 0)
        return header + body, bytes(20) + pack("<II", 0x1000, 0)

    def symbols(method, compiler, *unused):
        stream = pack("<I", 4) + compiler
        params = cv.record(0x113e, pack("<IH", 0x1002, 1) + b"view\0")

        def procedure(end):
            args = 0, end, 0, len(cv.BODIES[0]), 0, 0, 0x1004, 0, 1, 0
            return cv.record(0x1110, pack("<IIIIIIIIHB", *args) + b"observe\0")

        return stream + procedure(len(stream) + len(procedure(0)) + len(params)) + params + cv.record(0x0006)

    cpp = cv.record(0x113c, pack("<IH", 1, 0xd0) + bytes(16) + b"compiler\0")
    with patch.object(cv, "types", types), patch.object(cv, "symbols", symbols):
        return cv.pdb(compiler=cpp)


def check(exe, root):
    def query(path, mode, rva=0x1020, **options):
        opts = [f"--{key.replace('_', '-')}={value}" for key, value in options.items()]
        return json.loads(subprocess.check_output([
            exe, path, "--json", f"--explain={mode}:{rva:#x}", *opts,
        ], timeout=30))["lines"]

    def containers(rows):
        return [row["text"] for row in rows if row["text"].startswith("container[")]

    path = root / "records.elf"
    path.write_bytes(cpp_fixture())
    brief = containers(query(path, "context"))
    assert len(brief) == 4 and all("lookalike" not in row and "DWARF" in row for row in brief), brief
    full = query(path, "layout", detail="full")
    summary = containers(full)
    assert len(summary) == 4 and any("read64" in row["text"] for row in full), full
    for keyword in ("_M_impl._M_end_of_storage", "<anonymous union> bits128", "_M_extent._M_extent_value", "_M_str"):
        assert any(keyword in row for row in summary), (keyword, summary)
    for i, row in enumerate(full):
        assert query(path, "layout", detail="full", native_limit=1, native_skip=i) == [row]
    commands = ("explain detail=full layout:0x1020 50", "fields 0x1020 50", "explain context:0x1020 50")
    for order in (commands, commands[::-1]):
        run = subprocess.check_output([exe, path, "--session", "--json"],
                                      input=("\n".join([*order, commands[0]]) + "\n").encode(), timeout=30)
        assert json.loads(run.splitlines()[-1])["lines"] == full
    for issue in ("namespace", "overlap", "size", "bool", "element", "interior"):
        path.write_bytes(cpp_fixture(issue))
        assert not any("parameter v " in row for row in containers(query(path, "context"))), issue

    for issue in (None, "legacy"):
        path.write_bytes(rust_fixture(issue))
        rows = containers(query(path, "layout", detail="full"))
        for keyword in ("Rust Vec owning", "Rust String owning", "Rust slice borrowed", "Rust str borrowed"):
            assert any(keyword in row for row in rows), (issue, keyword, rows)
    path.write_bytes(rust_fixture("language"))
    assert not containers(query(path, "context"))
    path.write_bytes(rust_fixture("thin_length"))
    assert not any("Rust slice" in row for row in containers(query(path, "context")))
    path.write_bytes(rust_fixture("overlap"))
    assert not any("owning" in row for row in containers(query(path, "context")))

    path = root / "records.exe"
    pdb = path.with_suffix(".pdb")
    path.write_bytes(cv.image(pdb))
    pdb.write_bytes(pdb_fixture(b"std::span<int,18446744073709551615>"))
    rows = containers(query(path, "context", 0x1000, detail="full"))
    assert len(rows) == 1 and "container[PDB] parameter view std::span borrowed" in rows[0] and "_Mysize" in rows[0], rows
    pdb.write_bytes(pdb_fixture(b"user::span<int,18446744073709551615>"))
    assert not containers(query(path, "context", 0x1000))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
