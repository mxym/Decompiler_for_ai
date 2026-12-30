"""Fixed-width linear identities; nonlinear and observable near misses."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from test_native_object_transfers import Orders


def check(exe, root):
    pe = Orders()
    path = root / "forms.dll"
    combine = "89 c8 09 d0 21 d1 "
    add = pe.add(combine+"01 c8 c3")
    doubled = pe.add("89 c8 31 d0 21 d1 01 c9 01 c8 c3")
    xor = pe.add(combine+"29 c8 c3")
    wide = pe.add("48 89 c8 48 09 d0 48 21 d1 48 01 c8 c3")
    live = pe.add(combine+"01 c8 89 0f c3")
    flags = pe.add(combine+"01 c8 0f 92 07 c3")
    product = pe.add(combine+"0f af c1 c3")
    masked = pe.add(combine+"83 e1 01 01 c8 c3")
    mixed = pe.add("89 c8 09 d0 21 d1 48 01 c8 c3")
    side = pe.add("89 c8 09 d0 89 07 21 d1 01 c8 c3")
    carry = pe.add(combine+"11 c8 c3")
    partial = pe.add(combine+"b4 02 01 c8 c3")
    nonlinear = pe.add("89 c8 01 d0 21 ca 31 d0 c3")
    pe.write(path)

    def rows(at):
        raw = subprocess.check_output([exe, path, "--json", "--source-map=full",
                                       "--detail=full", "--explain="+hex(at)])
        return [(t.strip(), [int(v, 16)-at for v in src])
                for r in json.loads(raw)["lines"]
                for t, src in zip(r["text"].splitlines(), r["src"], strict=True)]

    def text(at):
        return "\n".join(t for t, _ in rows(at))

    assert ("return u32(arg1+arg2);", [0, 2, 4, 6, 8]) in rows(add)
    assert ("return u32(arg1+arg2);", [0, 2, 4, 6, 8, 10]) in rows(doubled)
    assert ("return u64(arg1+arg2);", [0, 3, 6, 9, 12]) in rows(wide)
    assert "return u32(arg1^arg2);" in text(xor)
    assert ("(eax,ecx)=(ecx+edx,ecx&edx);", [0, 2, 4, 6]) in rows(live)
    assert "[rdi]=ecx" in text(live)
    assert "flags" in text(flags) and "[rdi]" in text(flags)
    assert "*" in text(product)
    assert "[rdi]" in text(side)
    for bad in (masked, mixed, side, flags, product, carry, partial, nonlinear):
        result = text(bad)
        assert "u32(arg1+arg2)" not in result and "u64(arg1+arg2)" not in result, (bad, result)
        assert "(eax,ecx)=(ecx+edx" not in result, (bad, result)
    for bits in (32, 64):
        mask = (1 << bits)-1
        for x in (0, mask, mask >> 1, mask ^ (mask >> 1), 17):
            for y in (0, 1, mask-1, mask, 31):
                assert ((x | y)+(x & y)) & mask == (x+y) & mask
                assert ((x ^ y)+2*(x & y)) & mask == (x+y) & mask
                assert ((x | y)-(x & y)) & mask == x ^ y


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
