"""Versioned ELF import proofs and recovered loop fields. Fixtures are never executed."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf import sectionless


def version_hash(version):
    h = 0
    for ch in version.encode():
        h = (h << 4) + ch
        h = (h ^ ((h & 0xf0000000) >> 24)) & 0x0fffffff
    return h


def invoice(*, name="abort", version="GLIBC_2.2.5", soname="libc.so.6", info=0x12, visibility=0,
            flags=0, version_id=2, defined=False, extra=False, indirect=False, plain=False,
            duplicate=False, kind=None, binding=0, missing=False, trailer=b"", register=False):
    data = sectionless(False)
    struct.pack_into("<Q", data, 24, 0)
    symbol = name.encode()
    strings = b"\0invoice\0" + symbol + b"\0" + soname.encode() + b"\0" + version.encode() + b"\0"
    data[0x600:0x600+len(strings)] = strings
    # Save the bill pointer, loop over its cents field, or call an external function.
    loop = bytes.fromhex("53 48 89 fb 85 f6 78 09 8b 43 18 ff ce 75 f9 5b c3")
    dest = 0x32e0
    if indirect:
        tail = b"\xff\x15" + struct.pack("<i", dest-0x1017)
    elif register:
        tail = b"\xff\xd0"
    else:
        tail = b"\xe8" + struct.pack("<i", 0x1050-0x1016)
    code = loop + tail + trailer
    data[0x200:0x200+len(code)] = code
    prefix = b"" if plain else bytes.fromhex("f3 0f 1e fa f2")
    data[0x250:0x250+len(prefix)+6] = prefix + b"\xff\x25" + struct.pack("<i", dest-0x1056-len(prefix))
    struct.pack_into("<IBBHQQ", data, 0x518, 1, 0x12, 0, 1, 0x1000, len(code))
    struct.pack_into("<IBBHQQ", data, 0x530, strings.index(symbol), info, visibility, int(defined), binding, 0)
    # Loader records are independent of section names.
    tags = [(1, strings.index(soname.encode())), (5, 0x3200), (10, len(strings)), (6, 0x3100),
            (11, 24), (4, 0x3270), (0x6ffffff0, 0x3290), (0x6ffffffe, 0x3298), (0x6fffffff, 1)]
    if missing:
        tags = tags[1:]
    tags += ([(7, 0x32b8), (8, 24), (9, 24)] if indirect else [(23, 0x32b8), (2, 48 if duplicate else 24), (20, 7)])
    if extra:
        tags.append((0x6ffffff0, 0x3290))
    tags.append((0, 0))
    size = len(tags)*16
    struct.pack_into("<IIQQQQQQ", data, 64+4*56, 2, 6, 0x400, 0x3000, 0x3000, size, size, 8)
    for n, pair in enumerate(tags):
        struct.pack_into("<QQ", data, 0x400+n*16, *pair)
    struct.pack_into("<3H", data, 0x690, 0, 1, version_id)
    struct.pack_into("<HHIII", data, 0x698, 1, 1, strings.index(soname.encode()), 16, 0)
    struct.pack_into("<IHHII", data, 0x6a8, version_hash(version), flags, 2, strings.index(version.encode()), 0)
    if kind is None:
        kind = 6 if indirect else 7
    struct.pack_into("<QQQ", data, 0x6b8, dest, (2 << 32) | kind, 0)
    if duplicate:
        struct.pack_into("<QQQ", data, 0x6d0, dest, 8, 0x1020)
    return data


def wrapper(prefix="50", suffix="", *, size=None, catch=False, **options):
    # The invoice ends at its call to a separate local helper at 1030.
    data = invoice(**options)
    head = bytes.fromhex(prefix)
    code = head + b"\xe8" + struct.pack("<i", 0x1050-0x1035-len(head)) + bytes.fromhex(suffix)
    data[0x230:0x230+len(code)] = code
    struct.pack_into("<i", data, 0x212, 0x1030-0x1016)
    n = struct.unpack_from("<Q", data, 0x428)[0]
    extra = b"helper\0" + (b"__cxa_begin_catch\0CXXABI_1.3\0" if catch else b"")
    data[0x600+n:0x600+n+len(extra)] = extra
    struct.pack_into("<Q", data, 0x428, n+len(extra))
    struct.pack_into("<IBBHQQ", data, 0x548, n, 0x12, 0, 1, 0x1030, len(code) if size is None else size)
    struct.pack_into("<8I", data, 0x670, 1, 5 if catch else 4, 1, 0, 2, 3, 4 if catch else 0, 0)
    struct.pack_into("<Q", data, 0x468, 0x3180)
    struct.pack_into("<5H", data, 0x580, 0, 1, 2, 1, 3)
    if catch:
        # A second versioned PLT entry for the setup call at 1031.
        struct.pack_into("<IBBHQQ", data, 0x560, n+7, 0x12, 0, 0, 0, 0)
        struct.pack_into("<Q", data, 0x498, 0x31a0)
        struct.pack_into("<Q", data, 0x4a8, 48)
        data[0x5a0:0x5b8] = data[0x6b8:0x6d0]
        struct.pack_into("<QQQ", data, 0x5b8, 0x32f0, (4 << 32) | 7, 0)
        struct.pack_into("<H", data, 0x69a, 2)
        struct.pack_into("<I", data, 0x6b4, 16)
        struct.pack_into("<IHHII", data, 0x6b8, version_hash("CXXABI_1.3"), 0, 3,
                         n+extra.index(b"CXXABI_1.3"), 0)
        data[0x260:0x266] = b"\xff\x25" + struct.pack("<i", 0x32f0-0x1066)
    return data


def check_wrappers(query):
    terminate = dict(name="_ZSt9terminatev", soname="libstdc++.so.6", version="GLIBCXX_3.4")
    setup = "50 e8 2a000000"
    for data in (wrapper("50 58 bf 02000000 4883ec08", name="__assert_fail"),
                 wrapper(setup, catch=True, **terminate), wrapper(**terminate)):
        fields, body = query(data)
        assert "partial:" not in fields["scope"] and "partial:" not in body["scope"], (fields, body)
        assert fields["lines"] == [{"rva": 0x1008, "text": "arg1+0x18 read32"}]
    weak = wrapper(setup, catch=True, **terminate)
    weak[0x564] = 0x22
    for data in (weak, wrapper(size=0), wrapper(size=5), wrapper(suffix="c3"), wrapper("50 7400"),
                 wrapper("50 ffd0"), wrapper("58 50"), wrapper("50 48892424"), wrapper(setup, **terminate),
                 wrapper(name="_Unwind_Resume", soname="libgcc_s.so.1", version="GCC_3.0"),
                 wrapper(**dict(terminate, version="GLIBCXX_3.4.21"))):
        fields, body = query(data)
        assert "extent ends at fall-through" in body["scope"] and not fields["lines"], (fields, body)
    _, body = query(wrapper(trailer=bytes.fromhex("b8 2a000000 c3")))
    assert "42" in str(body) or "0x2a" in str(body), body


def check(exe, root):
    path = root / "invoice.so"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def query(data):
        path.write_bytes(data)
        result = subprocess.check_output([exe, path, "--session-compact", "--gpu=off"],
                                         input=b"fields 1000\nexplain 1000 80\n", env=env, timeout=20)
        return list(map(json.loads, result.splitlines()))

    resume = dict(name="_Unwind_Resume", soname="libgcc_s.so.1", version="GCC_3.0")
    throwing = dict(name="__cxa_throw", soname="libstdc++.so.6", version="CXXABI_1.3")
    length = dict(throwing, name="_ZSt20__throw_length_errorPKc", version="GLIBCXX_3.4")
    bounds = dict(throwing, name="_ZSt24__throw_out_of_range_fmtPKcz", version="GLIBCXX_3.4.20")
    positive = [{}, dict(plain=True), dict(name="exit"), dict(name="_exit"), dict(name="__assert_fail"),
                dict(name="__stack_chk_fail", version="GLIBC_2.4"), dict(name="quick_exit", version="GLIBC_2.24"),
                dict(indirect=True), resume, dict(resume, indirect=True), throwing, dict(throwing, name="__cxa_rethrow")]
    negative = [dict(name="invoice_stop"), dict(version="GLIBC_2.4"), dict(soname="invoice.so"), dict(info=0x22),
                dict(info=0x1a), dict(info=0x10), dict(defined=True), dict(binding=0x1040), dict(visibility=2),
                dict(visibility=3), dict(flags=2), dict(version_id=1), dict(version_id=0x8002), dict(register=True),
                dict(extra=True), dict(missing=True), dict(duplicate=True), dict(kind=37), dict(kind=6),
                dict(indirect=True, kind=7), dict(resume, missing=True), dict(resume, soname="libc.so.6"),
                dict(resume, version="GCC_3.3"), dict(resume, name="_Unwind_Resume_or_Rethrow"),
                dict(throwing, name="__cxa_begin_catch"), dict(throwing, version="CXXABI_1.3.9"),
                dict(throwing, soname="libgcc_s.so.1"), dict(throwing, flags=2), dict(throwing, duplicate=True)]
    positive += [length, bounds, dict(bounds, indirect=True),
                 dict(length, name="_ZSt20__throw_system_errori", version="GLIBCXX_3.4.11"),
                 dict(length, name="_ZSt25__throw_bad_function_callv", version="GLIBCXX_3.4.14"),
                 dict(length, name="_ZSt19__throw_regex_errorNSt15regex_constants10error_typeE", version="GLIBCXX_3.4.15"),
                 dict(length, name="_ZSt19__throw_ios_failurePKci", version="GLIBCXX_3.4.26"),
                 dict(length, name="_ZSt28__throw_bad_array_new_lengthv", version="GLIBCXX_3.4.29")]
    negative += [dict(bounds, version="GLIBCXX_3.4"), dict(length, soname="other.so"),
                 dict(length, name="_ZSt20__throw_length_errorPKci"), dict(bounds, info=0x22)]
    for options in positive:
        fields, body = query(invoice(**options))
        assert "partial:" not in fields["scope"] and "partial:" not in body["scope"], (options, fields, body)
        assert fields["lines"] == [{"rva": 0x1008, "text": "arg1+0x18 read32"}], (options, fields)
    for options in negative:
        fields, body = query(invoice(**options))
        assert "extent ends at fall-through" in fields["scope"] and not fields["lines"], (options, fields, body)
    # Ambiguous relocations, invalid version records and unsupported modes.
    for pos, fmt, value in [(0x6a8, "I", 1), (0x69c, "I", 1), (0x69e, "H", 1), (0x6c8, "Q", 8),
                            (0x6d0, "Q", 0x32e1), (0x6d0, "Q", 0x32dc), (0x4c0, "Q", 36),
                            (64+3*56+4, "I", 4), (0x6b0, "I", 1)]:
        data = invoice(duplicate=pos == 0x6d0, extra=pos == 0x4c0)
        struct.pack_into("<"+fmt, data, pos, value)
        fields, _ = query(data)
        assert "extent ends at fall-through" in fields["scope"], (hex(pos), fields)
    data = invoice(**resume, extra=True)
    struct.pack_into("<QQ", data, 0x4c0, 1, data.index(b"libgcc_s.so.1")-0x600)
    fields, _ = query(data)
    assert "extent ends at fall-through" in fields["scope"], fields
    check_wrappers(query)
    # A local jump on its own cannot certify a wrapper.
    data = invoice()
    data[0x240:0x242] = bytes.fromhex("eb 0e")
    struct.pack_into("<i", data, 0x212, 0x1040-0x1016)
    fields, _ = query(data)
    assert "extent ends at fall-through" in fields["scope"], fields
    # A real continuation always wins.
    for options in ({}, dict(indirect=True), resume, dict(throwing, indirect=True), bounds):
        _, body = query(invoice(**options, trailer=bytes.fromhex("b8 2a000000 c3")))
        assert "42" in str(body) or "0x2a" in str(body), body


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] Versioned ELF terminal calls and fall-through scope")
