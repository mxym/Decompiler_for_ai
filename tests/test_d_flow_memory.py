"""Byte-precise stack definitions and matching argument spills across joins."""
import struct
import sys
import tempfile
from pathlib import Path

from test_d_flow_ssa import fixture
from test_sys_core_dataflow import session, text


def spills(exe, path):
    pe = path.suffix == ".dll"
    source = "rcx" if pe else "rdi"
    store = "48898c24" if pe else "4889bc24"
    disp = lambda i: struct.pack("<i", 32 + 8*i).hex()
    # Five hundred simultaneously live pointer-sized stack locations.
    prefix = "4881ec08110000 " + "".join(store + disp(i) for i in range(500))
    suffix = "488b8424" + disp(499) + " 8b400c 4881c408110000"
    save = 0x1000 + len(bytes.fromhex(prefix)) - 8

    def run(body, compact=False):
        ip = fixture(path, prefix + body + suffix) - len(bytes.fromhex(suffix))
        field, slot, reg, after = session(
            exe, path, "fields 1000", f"origin {ip:x},mem64[rsp+0xfb8]",
            f"origin {ip+8:x},rax", "fields 1000", compact=compact)
        assert field == after, (field, after)
        if field["lines"]:
            assert [row["rva"] for row in field["lines"]] == [ip+8], field
        return field, slot, reg

    for compact in (False, True):
        for body in ("85c0 7401 90", "85d2 7501 90 85f6 75f7",
                     "85c0 7408 c68424b70f000001", "85c0 7408 c68424c00f000001"):
            field, slot, reg = run(body, compact)
            assert text(field) == ["arg1+0xc read32"], field
            assert text(slot)[0].startswith(f"mov [rsp+0xFB8], {source}"), slot
            assert [row["rva"] for row in slot["lines"]] == [save], slot
            assert reg["lines"][-1]["rva"] == save, reg

    # The same input on two physical stores is still one field identity.
    # Different inputs must remain separate stores without inventing one.
    for write, same in ((store, True), ("48899424", False)):
        field, slot, _ = run("85c0 7408 " + write + disp(499))
        assert text(field) == (["arg1+0xc read32"] if same else []), field
        assert [row["rva"] for row in slot["lines"]] == [save, save+12], slot

    # Partial writes at either end, an arbitrary alias, a frame alias and
    # an incompatible stack depth on one edge each invalidate the proof.
    for body in ("85c0 7408 c68424b80f000001", "85c0 7408 c68424bf0f000001",
                 "85c0 7402 8910", "488d8424b80f0000 85c0 7402 8910", "85c0 7404 4883ec08"):
        field, slot, reg = run(body)
        assert not field["lines"] and not slot["lines"], (body, field, slot)
        assert all(row["rva"] != save for row in reg["lines"]), (body, reg)


def reuse(exe, path):
    # Alternate two uses in one block, return to earlier positions,
    # then revisit them after more than one cache's worth of blocks.
    pre = "4883ec48 48894c2420 4889542428 "
    body = "85c0 7401 90 488b442420 4c8b442428 "
    fixture(path, pre + body*80)
    base = 0x1000 + len(bytes.fromhex(pre)) + 5
    queries = []
    for n in range(80):
        ip = base + n*len(bytes.fromhex(body))
        queries += [f"origin {ip:x},mem64[rsp+32]", f"origin {ip+5:x},mem64[rsp+40]",
                    f"origin {ip+5:x},rax"]
    queries += queries[:3]
    forward = session(exe, path, *queries)
    reverse = session(exe, path, *reversed(queries))[::-1]
    assert forward == reverse and forward[:3] == forward[-3:]
    for a, b, c in zip(forward[::3], forward[1::3], forward[2::3], strict=True):
        assert [row["rva"] for row in a["lines"]] == [0x1004], a
        assert [row["rva"] for row in b["lines"]] == [0x1009], b
        assert [row["rva"] for row in c["lines"][1:]] == [0x1004], c

    # A later operation may change both the stack depth and a slot's
    # contents. Neither change is visible to an earlier cached use.
    suffix = "85c0 7401 90 488b442420 4883ec08 488b442428 88442428 488b442428"
    end = fixture(path, pre + suffix)
    queries = [f"origin {end-23:x},mem64[rsp+32]", f"origin {end-14:x},mem64[rsp+40]",
               f"origin {end-5:x},mem64[rsp+40]"]
    a, b, c = session(exe, path, *queries)
    assert [a, b, c] == session(exe, path, *reversed(queries))[::-1]
    assert all([row["rva"] for row in value["lines"]] == [0x1004] for value in (a, b)), (a, b)
    assert c["lines"][0]["rva"] == end-9 and "mov [rsp+0x28], al" in text(c)[0], c
    assert any(row["rva"] == 0x1004 for row in c["lines"][1:]), c


def updates(exe, path):
    # Repeated byte updates can need more writes than there are bytes.
    # Keep a may-alias barrier as a negative case.
    clear = "4883ec38 48c7442420 00000000 "
    for change, value in (("804c2420 7f "*65, 127), ("80742420 3c "*64, 0),
                          ("8902 " + "804c2420 7f "*9, None)):
        end = fixture(path, clear + change + "488b442420")
        slot, reg = session(exe, path, f"origin {end-5:x},mem64[rsp+32]", f"origin {end:x},rax")
        if value is None:
            assert not slot["lines"] and len(reg["lines"]) == 1, (slot, reg)
        else:
            assert text(slot)[0].startswith(f"u64({value}) ; stores "), slot
            assert text(reg)[1:] == ["stack value: " + text(slot)[0]], reg


def epochs(exe, path):
    initial = "4883ec48 48894c2420 4829c4 "
    for fresh, fields in (("", []), ("4889542420", [0x100c]),
                          ("4889542420 884c2421", [0x100c, 0x1011, 0x100c]),
                          ("85c0 7401 90", []),
                          ("4889542420 85c0 7401 90", [0x100c]),
                          ("4889542420 85d2 7501 90 85f6 75f7", [0x100c])):
        end = fixture(path, initial + fresh + " 488b442420")
        slot, reg = session(exe, path, f"origin {end-5:x},mem64[rsp+32]", f"origin {end:x},rax")
        assert [row["rva"] for row in slot["lines"]] == fields, slot
        assert [row["rva"] for row in reg["lines"]] == [end-5] + fields, reg


def joins(exe, path):
    prefix = "4883ec48 48894c2420 85c0 7405 4889542420 "
    diamond = "85c0 7401 90 "
    end = fixture(path, prefix + diamond*2500 + "488b442420")
    query = f"origin {end-5:x},mem64[rsp+32]"
    for compact in (False, True):
        cold, reg, first, second, warm = session(
            exe, path, query, f"origin {end:x},rax", query + " 1", "next", query, compact=compact)
        assert [row["rva"] for row in cold["lines"]] == [0x1004, 0x100d], cold
        assert [row["rva"] for row in reg["lines"]] == [end-5, 0x1004, 0x100d], reg
        assert first["lines"] + second["lines"] == cold["lines"] == warm["lines"]
        assert first["scope"] == cold["scope"] and not second["limited"] and not warm["limited"]
        for page in (second, warm):
            if compact and page.get("scope_ref") == "prev":
                continue
            assert page["scope"] == cold["scope"], page

    # The bounded fallback must not substitute a path that missed
    # a different reaching store, even with a warm cache.
    end = fixture(path, prefix + diamond*11200 + "488b442420")
    query = f"origin {end-5:x},mem64[rsp+32]"
    cold, reg, warm = session(exe, path, query, f"origin {end:x},rax", query)
    assert cold == warm and not cold["lines"], cold
    assert [row["rva"] for row in reg["lines"]] == [end-5], reg
    assert all("partial: stack predecessor budget" in row["scope"] for row in (cold, reg))


def independent_inputs(exe, path):
    # The pointer loaded on each arm is behind a long chain of joins.
    # Walking it repeatedly may exhaust memory analysis. The immediate
    # register input to *every* outer store should still be available.
    count = 16
    data = bytearray.fromhex("4883ec48 48894c2420" + " 85c0 7401 90 " * 30)
    sites, tails = [], []
    for i in range(count):
        if i + 1 < count:
            data.extend(bytes.fromhex(f"83fa{i:02x} 7512"))
        data.extend(bytes.fromhex("488b442420 0fb600"))
        sites.append(0x1000 + len(data))
        data.extend(bytes.fromhex("4889442428"))
        if i + 1 < count:
            tails.append(len(data))
            data.extend(bytes.fromhex("e900000000"))
    for pos in tails:
        data[pos+1:pos+5] = (len(data)-pos-5).to_bytes(4, "little")
    end = fixture(path, data.hex() + " 488b442428")
    query = f"origin 0x{end-5:x},mem64[rsp+40] 512"
    cold, _, warm = session(exe, path, query, f"origin 0x{end:x},rax", query)
    assert cold == warm and not warm["limited"], warm
    assert [line["rva"] for line in cold["lines"][:count]] == sites, cold
    for row in cold["lines"][:count]:
        assert f"from +0x{row['rva']-3:x}" in row["text"], row
    assert set(ip-3 for ip in sites) <= {x["rva"] for x in cold["lines"][count:]}, cold


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        for ext in (".dll", ".so"):
            path = Path(temp) / ("memory" + ext)
            exe = Path(sys.argv[1]).resolve()
            spills(exe, path)
            reuse(exe, path)
            updates(exe, path)
            epochs(exe, path)
            joins(exe, path)
            independent_inputs(exe, path)
    print("[PASS] stack definitions, byte overlap, input identity and dynamic frames")
