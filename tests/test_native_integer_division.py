"""Static integer division and remainder classes. Never execute the generated functions."""
from pathlib import Path
import random
import struct
import sys
import tempfile

from test_native_scalar_ssa import install, query, text, loop, finish


def decompile(exe, path, cases):
    ips = install(path, cases)
    return [text(row) for row in query(exe, path, [f"explain detail=full {ip:x} 80" for ip in ips])]


def predicate(width, m, bias, rotate, bound, *, strict=False, swapped=False, inverse=False, signed_cmp=False):
    """Emit a Win64 integer predicate with 32/64-bit modular operations."""
    def word(n):
        return (n % (1 << width)).to_bytes(width // 8, "little")

    wide = width == 64
    mov = b"\x49\xb8" if wide else b"\x41\xb8"
    code = mov+word(m)+bytes.fromhex("49 0f af c8") if wide else b"\x69\xc9"+word(m)
    if bias:
        code += mov+word(bias)+bytes.fromhex("4c 01 c1") if wide else b"\x81\xc1"+word(bias)
    if rotate:
        code += (b"\x48" if wide else b"")+b"\xc1\xc9"+bytes([rotate])
    code += b"\x31\xc0"+mov+word(bound+strict)
    if swapped:
        code += bytes.fromhex("49 39 c8" if wide else "41 39 c8")
        cc = 0x97 if strict else 0x93  # above / not below
    else:
        code += bytes.fromhex("4c 39 c1" if wide else "44 39 c1")
        cc = 0x92 if strict else 0x96  # below / below or equal
    if signed_cmp:
        cc = 0x9e
    return code+bytes([0x0f, cc ^ inverse, 0xc0, 0xc3])


def check_classes(exe, path):
    rng = random.Random(7021)
    positive, negative = [], []
    for width in (32, 64):
        size = 1 << width
        for d in (3, 5, 6, 7, 12, 15, 28, 60, 1000, 65535, 3 << (width-5)):
            r = (d & -d).bit_length()-1
            m = pow(d >> r, -1, size)
            for signed, residue in ((False, 0), (False, 1), (False, d-1), (True, 0), (True, 1), (True, -1)):
                # Enumerate the endpoints from the source-language rule,
                # independently of the rotation used in the emitted code.
                low, high = (-(size//2), size//2-1) if signed else (0, size-1)
                if residue < 0:
                    high = -1
                if residue > 0:
                    low = 0
                first = low+(residue-low) % d
                last = high-(high-residue) % d
                t = (last-first)//d
                for reverse in (False, True):
                    scale = -m if reverse else m
                    bias = -(last if reverse else first)*scale % size
                    strict, swap, invert = [bool(rng.getrandbits(1)) for _ in range(3)]
                    body = predicate(width, scale, bias, r, t, strict=strict, swapped=swap, inverse=invert)
                    cast = ("i" if signed else "u")+str(width)
                    expect = f"{cast}(arg1) % {d} {'!=' if invert else '=='} {residue}"
                    positive.append((body, expect))
                    for x in (low, high, first, last, first+d, last-d, first-1, last+1, rng.randrange(size)):
                        v = (x*scale+bias) % size
                        rotated = ((v >> r) | (v << (width-r))) % size
                        raw = x % size
                        if signed and raw >= size//2:
                            raw -= size
                        rem = -(abs(raw) % d) if raw < 0 else raw % d
                        assert (rotated <= t) == (rem == residue)
            t = (size-1)//d
            negative.extend([predicate(width, m, 0, r, t+2),
                             predicate(width, m+1, 0, r, t),
                             predicate(width, m, 0, r, t, signed_cmp=True),
                             predicate(width, m, 0, (r+1) % width, t)])
    for (_, expect), output in zip(positive, decompile(exe, path, [b for b, _ in positive])):
        assert expect in output, (expect, output)
    for output in decompile(exe, path, negative):
        assert " % " not in output, output


def check_quotients(exe, path):
    direct = "89 c8 ba a3 8b 2e ba 48 0f af c2 48 c1 e8 24 "
    corrected = "89 ca 89 c8 48 69 d2 25 49 92 24 48 c1 ea 20 29 d0 d1 e8 01 d0 c1 e8 02 "
    reduced = "89 c8 c1 e8 02 48 69 c0 25 49 92 24 48 c1 e8 20 "
    cases = []

    def append(code, expect):
        cases.append((bytes.fromhex(code+"c3"), expect))
        # Same dataflow with a stack local produced by an earlier loop.
        pre = loop[:loop.rindex("8b 45 fc")]+"8b 4d fc "
        cases.append((bytes.fromhex(pre+code+finish), expect))

    for d, head in [(22, direct), (7, corrected), (28, reduced)]:
        append(head, f" / {d}")
        append(head+f"6b d0 {d:02x} 89 c8 29 d0 ", f" % {d}")
    # Keep the same dividend when applying a reciprocal near a boundary,
    # including GCC's factor-of-two reduction before the multiplication.
    for d, m, shift, pre in [(1048592, 2147450881, 51, ""), (5019514, 3588873049, 53, "d1 e8 ")]:
        head = f"89 c8 ba {m.to_bytes(4, 'little').hex()} {pre}48 0f af c2 48 c1 e8 {shift:02x} "
        append(head+f"69 d0 {d.to_bytes(4, 'little').hex()} 89 c8 29 d0 ", f" % {d}")
    # Clang corrects truncation with the sign of the 64-bit product
    # for /5, and the sign after adding the dividend back for /7.
    wide_sign = "48 63 c1 48 69 c0 67 66 66 66 48 89 c2 48 c1 ea 3f 48 c1 f8 21 01 d0 "
    add_sign = "48 63 c1 48 69 d0 93 24 49 92 48 c1 ea 20 01 d0 89 c2 c1 ea 1f c1 f8 02 01 d0 "
    pre = loop[:loop.rindex("8b 45 fc")]+"8b 4d fc "
    for d, head in [(5, wide_sign), (7, add_sign)]:
        cases.append((bytes.fromhex(pre+head+finish), f" / {d}"))
        cases.append((bytes.fromhex(pre+head+f"6b d0 {d:02x} 89 c8 29 d0"+finish), f" % {d}"))
    for bad in [wide_sign.replace("ea 3f", "ea 3e"), wide_sign.replace("48 89 c2", "48 89 ca"),
                add_sign.replace("01 d0 89 c2", "01 d0 89 d2"), add_sign.replace("01 d0 89", "01 c8 89")]:
        output, = decompile(exe, path, [bytes.fromhex(pre+bad+finish)])
        assert " / " not in output, output
    # Size-optimized code uses DIV/IDIV with both implicit outputs.
    for head, d in [("89 c8 41 b8 0b 00 00 00 31 d2 41 f7 f0 ", 11),
                    ("89 c8 41 b8 0d 00 00 00 99 41 f7 f8 ", 13)]:
        append(head, f" / {d}")
        append(head+"89 d0 ", f" % {d}")
    for (_, expected), output in zip(cases, decompile(exe, path, [b for b, _ in cases])):
        assert expected in output, (expected, output)
    changed = [direct.replace("a3", "a4"), reduced.replace("e8 02", "e8 01"),
               corrected.replace("25 49", "24 49"), corrected.replace("29 d0", "29 c2"),
               corrected.replace("01 d0", "01 c8"), corrected.replace("d1 e8", "d1 f8")]
    for output in decompile(exe, path, [bytes.fromhex(c+"c3") for c in changed]):
        assert " / " not in output, output
    different = [corrected+"6b d0 06 89 c8 29 d0 c3", direct+"6b d0 16 44 89 c0 29 d0 c3"]
    for output in decompile(exe, path, [bytes.fromhex(c) for c in different]):
        assert " % " not in output, output


def check_wide(exe, path):
    divide = "48 89 c8 41 b8 0d 00 00 00 48 99 49 f7 f8 "
    unsigned = divide.replace("48 99 49 f7 f8", "31 d2 49 f7 f0")
    ops = [divide, unsigned, divide+"48 89 d0 ", unsigned+"48 89 d0 "]
    answers = decompile(exe, path, [bytes.fromhex(c+"c3") for c in ops])
    for output, expect in zip(answers, ["i64(arg1) / 13", "u64(arg1) / 13",
                                       "i64(arg1) % 13", "u64(arg1) % 13"]):
        assert expect in output, output
    # A zero divisor and signed INT_MIN / -1 can fault. A narrow high
    # definition cannot establish a wide dividend. Never erase the divide.
    bad = [divide.replace("0d 00 00 00", "00 00 00 00"),
           divide.replace("41 b8 0d 00 00 00", "49 c7 c0 ff ff ff ff"),
           divide.replace("48 99", "99"), unsigned.replace("31 d2", "31 c9"),
           unsigned.replace("31 d2", "ba 01 00 00 00"), unsigned.replace("31 d2", "66 31 d2")]
    for output in decompile(exe, path, [bytes.fromhex(c+"c3") for c in bad]):
        assert "div" in output and " / " not in output, output


def check_last_interval(exe, path):
    # Large divisors give few distinct quotients. Both maps are
    # monotone, so checking BOTH ends of every interval proves equality
    # independently of the implementation's fixed-width error bound.
    rng = random.Random(7342)
    for width in (32, 64):
        limit = 1 << width
        for average in (False, True):
            cases, answers = [], []
            for _ in range(2500):
                d = rng.randrange(limit//32, limit//2)
                k = d.bit_length()-1
                scale = limit << (k+average)
                # The extra correction bit lets an averaged product
                # tolerate an additional unit in some multipliers.
                m = (scale+d-1)//d + int(average)
                if (limit-1)*(d*m-scale) < scale:
                    continue  # covered by the simpler sufficient bound
                if not 0 < m-average*limit < limit:
                    continue
                first = (scale+m-1)//m
                if first != d:
                    continue
                agrees = all(x*m//scale == x//d for i in range(0, limit, d)
                             for x in (i, min(i+d, limit)-1))
                if answers.count(agrees) >= 12:
                    continue
                answers.append(agrees)
                word = (m % limit).to_bytes(width//8, "little").hex()
                if width == 64:
                    head = f"48 b8 {word} 48 f7 e1 "
                    head += "48 29 d1 48 d1 e9 48 8d 04 0a " if average else "48 89 d0 "
                    head += f"48 c1 e8 {k:02x}"
                elif average:
                    head = (f"89 c8 ba {word} 48 0f af d0 48 c1 ea 20 29 d0 d1 e8 "
                            f"01 d0 c1 e8 {k:02x}")
                else:
                    head = f"89 c8 ba {word} 48 0f af c2 48 c1 e8 {32+k:02x}"
                cases.append((bytes.fromhex(head+" c3"), d))
                if len(cases) == 24:
                    break
            assert len(cases) == 24, (width, average, answers)
            outputs = decompile(exe, path, [body for body, _ in cases])
            for (_, d), yes, output in zip(cases, answers, outputs):
                if yes:
                    assert f" / {d}" in output or f" / {hex(d)}" in output, output
                else:
                    assert " / " not in output, output


def check_implicit_products(exe, path):
    """Both halves of MUL/IMUL are overwritten. The dividend must survive independently."""
    correct, rejected = [], []
    for bits in (32, 64):
        size = 1 << bits
        prefix = "48 " if bits == 64 else ""

        def mul(n, signed):
            word = (n % size).to_bytes(bits//8, "little").hex()
            return prefix+"b8 "+word+" "+prefix+("f7 e9 " if signed else "f7 e1 ")

        def op(t):
            return prefix+t+" "

        def add(code, result):
            correct.append((bytes.fromhex(code+"c3"), result))

        for d in (3, 5, 7, 9, 11, 15, 23, 37, 77, 127):
            s = d.bit_length()-1
            # For signed division choose both the short and the add/sub
            # correction when the multiplier fits the corresponding word.
            for shift in {s-1, s}:
                scale = size << shift
                m = (scale+d-1)//d
                if m*d-scale >= 2 << shift:
                    continue
                adjust = m >= size//2
                for negative in (False, True):
                    before = mul(-m if negative else m, True)
                    if adjust:
                        before += op("29 ca" if negative else "01 ca")
                    if shift:
                        before += op(f"c1 fa {shift:02x}")
                    sign = op("89 d0")+op(f"c1 e8 {bits-1:02x}")
                    q = before+sign+op("01 d0")
                    num = -d if negative else d
                    add(q, f"i{bits}(arg1) / {num}")
                    add(q+op(f"6b c0 {num%256:02x}")+op("29 c1")+op("89 c8"),
                        f"i{bits}(arg1) % {d}")
                    # Move the sign extraction above IMUL. Its source can be an
                    # independent argument or a truncated copy, both invalid.
                    rb, rr = ("49 ", "4c ") if bits == 64 else ("41 ", "44 ")
                    saved = rb+"89 c8 "+rb+f"c1 f8 {bits-1:02x} "
                    head = saved+before
                    reverse = rr+"89 c0 "+op("29 d0")
                    if not negative:
                        add(head+reverse, f"i{bits}(arg1) / -{d}")
                        add(head+reverse+op(f"6b c0 {(-d)%256:02x}")+op("29 c1")+op("89 c8"),
                            f"i{bits}(arg1) % {d}")
                        add(head+rr+"29 c2 "+op("89 d0"), f"i{bits}(arg1) / {d}")
                        add(head.replace("c1 f8", "c1 e8")+rr+"01 c2 "+op("89 d0"),
                            f"i{bits}(arg1) / {d}")
                        rejected += [head.replace("89 c8", "89 d0")+reverse,
                                     head.replace("c1 f8", "c1 e8")+reverse]
                        if bits == 64:
                            rejected.append("41 89 c8 41 c1 f8 1f "+before+reverse)
                    else:
                        rejected.append(head+reverse)
                    # A sign bit of the input is NOT a correction for
                    # a negative reciprocal. Changing a single shift bit
                    # or consuming the low half is not valid either.
                    if negative:
                        rejected.append(before+op("89 c8")+op(f"c1 e8 {bits-1:02x}")+op("01 d0"))
                    elif not adjust:
                        add(before+op("89 c8")+op(f"c1 f8 {bits-1:02x}")+op("29 c2")+op("89 d0"),
                            f"i{bits}(arg1) / {d}")
                    rejected += [before+op("89 d0")+op(f"c1 e8 {bits-2:02x}")+op("01 d0"),
                                 before+op("01 d0"), before+sign+op("29 d0")]

            # The averaged form also covers divisors that do not fit a
            # direct unsigned high-half reciprocal.
            scale = size << (s+1)
            m = (scale+d-1)//d-size
            avg = (mul(m, False)+op("89 c8")+op("29 d0")+op("d1 e8")+
                   op("8d 04 02")+op(f"c1 e8 {s:02x}"))
            add(avg, f"u{bits}(arg1) / {d}")
            add(avg+op(f"6b c0 {d:02x}")+op("29 c1")+op("89 c8"), f"u{bits}(arg1) % {d}")
            rejected += [avg.replace("d1 e8", "d1 f8"), avg.replace("8d 04 02", "8d 04 42")]

        # Exact powers need no sign adjustment. It would add one to
        # already exact negative multiples and must remain visible.
        rejected += [mul(size//4, True)+op("89 d0")+op(f"c1 e8 {bits-1:02x}")+op("01 d0")]
        direct = mul((size*2+2)//3, False)+op("d1 ea")+op("89 d0")
        add(direct, f"u{bits}(arg1) / 3")
        add(op("89 c8")+op("c1 e8 03")+direct.replace("b8 ", "ba ").replace("f7 e1", "f7 e2"),
            f"u{bits}(arg1) / 24")
        rejected += [direct.replace("d1 ea", "66 d1 ea"), direct.replace("d1 ea", "d1 fa")]

    for (_, expected), got in zip(correct, decompile(exe, path, [b for b, _ in correct]), strict=True):
        assert expected in got, (expected, got)
    for bad, got in zip(rejected, decompile(exe, path, [bytes.fromhex(b+"c3") for b in rejected]), strict=True):
        assert " / " not in got and " % " not in got, (bad, got)


def check_early_sign(exe, path):
    from test_native_elf import framed

    # GCC overwrites the original input register with the sign before
    # IMUL and copies the sign to the return register after IMUL.
    path = path.with_suffix(".so")
    for bits in (32, 64):
        for d in (3, 7, 11, 13):
            shift = d.bit_length()-2
            scale = 1 << (bits+shift)
            m = (scale+d-1)//d
            if m*d-scale >= 2 << shift:
                continue
            p = "48 " if bits == 64 else ""
            code = p+"ba "+m.to_bytes(bits//8, "little").hex()+" "
            code += p+"89 f8 "+p+f"c1 ff {bits-1:02x} "+p+"f7 ea "+p+"89 f8 "
            if shift:
                code += p+f"c1 fa {shift:02x} "
            raw = bytes.fromhex(code+p+"29 d0 c3")
            data = framed()
            data[0x230:0x230+len(raw)] = raw
            struct.pack_into("<I", data, 0x334, len(raw))
            path.write_bytes(data)
            for row in query(exe, path, ["explain 1030 80", "explain detail=full 1030 80"]):
                assert f"i{bits}(arg1) / -{d}" in text(row), row


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        exe, path = Path(sys.argv[1]).resolve(), Path(temp)/"quotient.dll"
        check_classes(exe, path)
        check_quotients(exe, path)
        check_wide(exe, path)
        check_last_interval(exe, path)
        check_implicit_products(exe, path)
        check_early_sign(exe, path)
