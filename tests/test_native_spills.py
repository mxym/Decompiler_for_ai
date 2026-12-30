"""Check stack-resident structure arguments on ordinary compiled-style control flow."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
from test_native_query import program

def check(exe,root):
    put="48 89 4c 24 08 "
    get="48 8b 44 24 08 8b 40 18 "
    other="48 89 54 24 08 "
    def arm(text):
        v=bytes.fromhex(text)
        return "45 85 c9 74 "+f"{len(v):02x} "+text
    def choice(op,spill=put):
        return bytes.fromhex(spill+arm(op)+get+"c3")
    def loop(step="",spill=put):
        block=bytes.fromhex(get+step+"41 ff c8")
        return (bytes.fromhex(spill)+bytes((0xeb,len(block)))+block+
                bytes.fromhex("45 85 c0 75")+struct.pack("b",-len(block)-5)+b"\xc3")
    positives=[
        choice("31 c9 "),                     # a path overwrites only the register
        choice(put),                         # both stores have the same input
        choice("89 54 24 10 "),              # adjacent slot
        loop(),loop("89 54 24 04 "),
        loop(arm(other+"c3 ")),              # write on exit only
        bytes.fromhex("55 48 89 e5 48 83 ec 10 48 89 4d f8 "+arm("31 c9 ")+"48 8b 45 f8 8b 40 18 c9 c3"),
    ]
    negatives=[
        choice(put,""),                      # one arm never initialized the slot
        choice(other),choice("48 8d 49 08 "+put),
        choice("89 54 24 0c "),              # upper half
        choice("48 89 54 24 02 "),           # preceding spill overlaps
        choice("c6 44 24 0f 01 "),           # last byte
        choice("f3 0f 7f 04 24 "),           # wide overlap
        choice("48 8d 44 24 08 48 89 10 "),  # alias write
        choice("48 89 55 08 ","48 89 e5 "+put),
        choice("48 89 14 cc "),              # indexed stack write
        choice("4c 0f ab 04 24 "),           # dynamic bit string write
        choice("48 8d 7c 24 08 f3 48 ab "),  # implicit destination
        choice("48 8d 4c 24 08 ff d0 "),     # local address passed to unknown code
        choice("48 83 ec 10 48 83 c4 10 "),  # modified stack base
        loop(other),loop(arm(other)),loop("ff d0 "),
        loop("48 89 10 "),                   # unknown write through other pointer
        bytes.fromhex(put+"4c 0f ab 04 24 "+get+"c3"),
        bytes.fromhex("55 48 89 e5 48 89 4d f8 "+arm("40 b5 02 ")+"48 8b 45 f8 8b 40 18 c9 c3"),
    ]
    trailing=[
        choice("31 c9 ","48 8d 49 08 "+put),
        choice("31 c9 ","48 8b 49 08 "+put),
        bytes.fromhex(put+arm("31 c9 ")+get+"48 8b 44 24 08 8b 40 1c c3"),
    ]
    # Only a fixed private allocation with no escaped address can be
    # distinguished from an ordinary incoming argument's destination.
    def frame(touch="89 42 10 ",prefix="",d="08"):
        text="48 83 ec 28 "+put.replace("08",d)+prefix+arm(touch)+get.replace("08",d)+"48 83 c4 28 c3"
        return bytes.fromhex(text)
    local=[
        frame(),
        bytes.fromhex("55 48 89 e5 48 83 ec 20 48 89 4d f8 "+arm("89 42 10 ")+"48 8b 45 f8 8b 40 18 c9 c3"),
    ]
    hidden=[
        frame(prefix="48 8d 44 24 08 "),     # address escapes by LEA
        frame(prefix="48 89 e0 "),           # raw SP copy
        frame(d="30"),                      # caller's home space
        frame("89 40 04 "),                 # unknown destination
        frame("89 04 ca "),                 # indexed write
        frame(prefix="48 8d 52 08 "),        # derived address
        choice("89 42 10 "),                # no local allocation
        frame(prefix="48 8d 54 24 08 ",touch="89 02 "),
    ]
    fetch="48 8b 41 08 48 89 44 24 08 "
    nested=[
        choice(fetch,fetch),                # same member, different load sites
        bytes.fromhex("48 83 ec 28 "+fetch+arm("48 89 51 08 ")+get+"48 83 c4 28 c3"),
    ]
    checks=local+hidden+nested
    bodies=positives+negatives+checks+trailing
    image,starts=program(bodies)
    path=root/"branches.dll"
    path.write_bytes(image)
    env=dict(os.environ,DFA_CACHE=str(root/"cache"))
    def session(commands,*args):
        out=subprocess.check_output([exe,path, "--json=v1","--session",*args],env=env,timeout=30,
                                    input=("\n".join(commands)+"\n").encode())
        rows=list(map(json.loads,out.splitlines()))
        assert len(rows)==len(commands),rows
        assert all(q.get("ok",True) for q in rows),rows
        return [[(r["rva"],r["text"])for r in q["lines"]]for q in rows]
    rows=session([f"fields {ip:x}" for ip in starts])
    for row,ip,fn in zip(rows,starts,positives):
        assert row==[(ip+fn.index(bytes.fromhex("8b 40 18")),"arg1+0x18 read32")],(hex(ip),row)
    for i,row in enumerate(rows[len(positives):len(positives)+len(negatives)]):
        assert not row,(i,row)
    extra=rows[len(positives)+len(negatives):-len(trailing)]
    for row in extra[:len(local)]:
        assert [t for _,t in row]==["arg2+0x10 write32","arg1+0x18 read32"],row
    for row in extra[len(local):]:
        assert all(t!="arg1+0x18 read32" and not t.startswith("*(") for _,t in row),row
    assert [t for _,t in rows[-3]]==["arg1+0x20 read32"],rows[-3]
    assert [t for _,t in rows[-2]]==["arg1+0x8 read64 ptr","*(arg1+0x8)+0x18 read32"],rows[-2]
    assert [t for _,t in rows[-1]]==["arg1+0x18 read32","arg1+0x1c read32"],rows[-1]

    project=root/"branches.dfa"
    project.write_text("Invoice+24 u32 state\nInvoice+28 u32 count\n"+
                       "".join(f"{ip:x} u32 invoice{i}(Invoice* bill, Invoice* other, u32 n, u32 flag)\n"
                               for i,ip in enumerate(starts)))
    def query(*cmds):return session(cmds,"--project="+str(project))
    for mode in ("explain","explain detail=full"):
        shown,typed=query(mode+" 1000 90","fields 1000")
        typed2,shown2=query("fields 1000",mode+" 1000 90")
        assert (shown,typed)==(shown2,typed2)
        assert typed==[(rows[0][0][0],"bill->state +0x18 read32")],typed
        text="\n".join(t for _,t in shown)
        assert "bill->state"in text and text.count("rsp+8")==2,text
        unknown=query(mode+f" {starts[len(positives)+1]:x} 90")[0]
        assert "bill->state" not in str(unknown)and "other->state" not in str(unknown),unknown
    ip=starts[-1]
    full,first,second=query(f"fields {ip:x} 10",f"fields {ip:x} 1","next")
    assert full==first+second and [t for _,t in full]==["bill->state +0x18 read32","bill->count +0x1c read32"],full

def bill(offset=-8, *, bp=False, before="", after="", address="", step=""):
    base = "85" if bp else "84 24"
    slot = bytes.fromhex(base) + struct.pack("<i", offset)
    save = bytes.fromhex("48 89") + bytes([slot[0] | 0x38]) + slot[1:]
    take = bytes.fromhex("48 8b") + slot
    return ((bytes.fromhex("55 48 89 e5") if bp else b"") + bytes.fromhex(address) + save +
            bytes.fromhex(before+" 89 46 10 "+step) + take + bytes.fromhex("8b 40 18 "+after) +
            (b"\x5d" if bp else b"") + b"\xc3")


def check_red_zone(exe, root):
    from test_native_elf import sectionless
    path = root / "bill.elf"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def query(body, abi=0):
        data = sectionless(False)
        data[7] = abi
        struct.pack_into("<Q", data, 24, 0)
        data[0x200:0x200+len(body)] = body
        struct.pack_into("<Q", data, 0x528, len(body))
        path.write_bytes(data)
        out = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"], input=b"fields 1000\n",
                                      timeout=20, env=env)
        return [r["text"] for r in json.loads(out)["lines"]]

    for code in [bill(), bill(-128), bill(bp=True), bill(-128, bp=True)]:
        assert query(code) == ["arg2+0x10 write32", "arg1+0x18 read32"]
    derived = bill(address="48 8d 7f 08")
    assert query(derived, 3) == ["arg2+0x10 write32", "arg1+0x20 read32"]
    for code in [bill(-129), bill(-129, bp=True), bill(-4), bill(0), bill(8, bp=True),
                 bill(before="48 8d 4c 24 f8"), bill(before="48 89 e1"), bill(bp=True, before="48 89 e9"),
                 bill(before="ff d0"), bill(after="ff d1"), bill(step="ff d0"), bill(step="c6 44 24 ff 00"),
                 bill(step="48 83 ec 10 48 83 c4 10"), bill(address="48 8b 7f 08")]:
        rows = query(code)
        assert all("+0x18 read" not in s for s in rows), (code.hex(), rows)
    assert "arg1+0x18 read32" not in query(bill(), 9)

    # Same shape on Win64. No local allocation, no red zone.
    code = bytes.fromhex("48 89 4c 24 f8 89 42 10 48 8b 44 24 f8 8b 40 18 c3")
    path = root / "bill.dll"
    path.write_bytes(program([code])[0])
    out = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"], input=b"fields 1000\n",
                                  timeout=20, env=env)
    assert b"arg1+0x18 read32" not in out, out


if __name__=="__main__":
    with tempfile.TemporaryDirectory()as d:
        check(Path(sys.argv[1]).resolve(),Path(d))
        check_red_zone(Path(sys.argv[1]).resolve(),Path(d))
    print("[PASS] Stack spill origins, reloads, joins and alias invalidation")
