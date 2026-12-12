"""Proven access paths, call results and table expressions from x86-64 code."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_query import program, image
from test_native_elf import image as elf
from test_native_macho import image as macho


def check_loaded_object(exe, root):
    path = root / "delegates.dll"
    project = root / "delegates.dfa"
    env = dict(os.environ, DFA_CACHE=str(root/"cache"))
    load = "48 8b 49 08 "
    fee = "8b 41 04 c3"

    def install(prefix=load, child=fee, jump=True, delta=0, suffix=""):
        body = bytes.fromhex(prefix)
        callee = bytes.fromhex(child)
        dst = 0x1010
        entry = dst + ((len(callee)+15) & ~15)
        site = entry + len(body)
        body += (b"\xe9" if jump else b"\xe8") + struct.pack("<i", dst+delta-site-5)
        if not jump:
            body += bytes.fromhex(suffix+" c3")
        blob, points = program([b"\xc3", callee, body])
        assert points == [0x1000, dst, entry]
        path.write_bytes(blob)
        return entry, site

    def read(*commands, typed=False):
        args = [exe, path, "--session-compact", "--gpu=off"]
        if typed:
            args.append("--project="+str(project))
        out = subprocess.check_output(args, env=env, input=("\n".join(commands)+"\n").encode(), timeout=30)
        return list(map(json.loads, out.splitlines()))

    def fields(*args, **kwargs):
        entry, site = install(*args, **kwargs)
        answer, = read(f"fields {entry:x} 40")
        return [r["text"] for r in answer["lines"]], site

    for jump in (True, False):
        entry, site = install(jump=jump)
        body, whole, page, more, asm, repeated = read("explain 1020", "fields 1020", "fields 1020 1",
                                                     "next", "asm @1 1", "explain 1020")
        assert body == repeated and " via +" not in str(body), body
        assert whole["lines"] == page["lines"] + more["lines"], whole
        assert whole["lines"] == [{"rva": entry, "text": "arg1+0x8 read64"},
                                  {"rva": 0x1010, "text": "*(arg1+0x8)+0x4 read32 via +0x1024"}], whole
        assert "possible callee accesses" in whole["scope"] and asm["lines"][0]["rva"] == 0x1010, whole

    for code, prefix in [(load+"48 8b 49 10", "*(*(arg1+0x8)+0x10)+0x4"),
                         (load+"48 83 c1 08", "*(arg1+0x8)+0xc"),
                         (load+"48 89 4c 24 08 31 c9 48 8b 4c 24 08", "*(arg1+0x8)+0x4"),
                         ("48 85 c9 75 01 c3 "+load, "*(arg1+0x8)+0x4")]:
        lines, site = fields(code)
        assert lines[-1] == f"{prefix} read32 via +0x{site:x}", lines
    # The other input remains unrelated to the forwarded object.
    lines, site = fields("48 8b 51 08", "8b 41 0c 03 42 04 c3")
    assert lines == ["arg1+0x8 read64", "*(arg1+0x8)+0x4 read32 via +0x1024"], lines

    # Mixed origins, repeated loads, partial writes, indexed paths, extra
    # transfers and writes cannot establish a single forwarding expression.
    for code in [load+"b1 01", load+"48 89 ca", load+"0f 45 ca", "48 8b 4c d1 08",
                 "85 d2 74 06 "+load+"eb 04 48 8b 4a 08", "85 d2 74 06 "+load+"eb 04 "+load,
                 load+"8b 41 18", load+"89 41 04", load+"89 06", "ff d0 "+load, load+"ff d0",
                 load+"48 89 4c 24 08 c6 44 24 0f 00 48 8b 4c 24 08"]:
        lines, _ = fields(code)
        assert " via +" not in str(lines), (code, lines)
    for kwargs in [dict(child="90 "+fee, delta=1), dict(child="31 c9 "+fee), dict(child="90 "*400+fee),
                   dict(jump=False, suffix="ff d0")]:
        lines, _ = fields(**kwargs)
        assert lines == ["arg1+0x8 read64"], lines

    install()
    outer = "1020 u32 getFee(Order* order)\nOrder+8 Item* item\nItem+4 u32 price\n"
    project.write_text(outer + "1010 u32 read(Item* part)\n1010 ; from child\n")
    whole, body, again = read("fields getFee", "decompile getFee", "fields getFee", typed=True)
    assert whole == again and "order->item->price" in str(whole) and "from child" in str(whole), whole
    assert "order->item->price" not in str(body), body
    for text in [outer+"1010 u32 read(u32 key)\n", outer+"1010 u32 read(Other* part)\n",
                 outer.replace("Item* item", "u64 item")]:
        project.write_text(text)
        whole, = read("fields getFee", typed=True)
        assert len(whole["lines"]) == 1, whole


def check_object_inputs(exe, root):
    path = root / "balances.bin"
    env = dict(os.environ, DFA_CACHE=str(root/"cache"))

    def install(body):
        path.write_bytes(program([bytes.fromhex(body)])[0])

    def read(*commands):
        out = subprocess.check_output([exe, path, "--session-compact"], env=env,
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        return list(map(json.loads, out.splitlines()))

    def body():
        answer, = read("decompile 1000 40")
        return "\n".join(row["text"] for row in answer["lines"])

    # The original RCX is dead when RBX supplies the other two addresses.
    start = "53 48 89 cb 8b 41 04 31 c9 03 43 08 "
    finish = " 89 43 0c 5b c3"
    install(start+finish)
    a, fields, again, page, raw = read("explain 1000", "fields 1000", "explain 1000",
                                       "explain 1000 1 2", "asm @1 1")
    f, b = read("fields 1000", "explain 1000")
    assert a == again == b and fields == f, (a, b, fields, f)
    assert "Win64 inputs" in a["scope"] and "[arg1+12]=eax" in str(a["lines"]), a
    assert page["lines"] == [{"rva": 0x1004, "text": "eax=[arg1+4]"}], page
    assert raw["lines"][0]["rva"] == 0x1004 and "rcx" in str(raw["lines"]), raw
    assert "mem32[arg1+8]" in body()
    view = json.loads(subprocess.check_output([exe, path, "--explain=entry", "--from=1001", "--json"],
                                              env=env, timeout=30))
    assert "fragment" in view["scope"] and "arg1" not in str(view["lines"]), view

    # Partial and implicit writes, disagreeing paths, a changed address
    # in the loop, and reloading another pointer all break the alias.
    for edit in ("b3 01", "b7 02", "66 bb 08 00", "89 d3", "48 8b 5b 10",
                 "85 d2 74 03 48 89 d3", "03 43 10 48 83 c3 04 ff ca 75 f5",
                 "48 89 5c 24 20 88 44 24 23 48 8b 5c 24 20"):
        install(start+edit+finish)
        text = body()
        assert "[arg1+8]" in text and "[rbx+12]" in text and "[arg1+12]" not in text, (edit, text)
        if edit.startswith("03 "):
            assert "[rbx+16]" in text, text
    install(start+"03 43 10 ff ca 75 f9"+finish)
    text = body()
    assert "[arg1+16]" in text and "[arg1+12]" in text, text
    for code, reg in (("48 89 ca 8b 41 04 03 42 08 99 8b 42 0c c3", "rdx"),
                      ("49 89 ca 8b 41 04 41 03 42 08 ff d0 41 8b 42 0c c3", "r10")):
        install(code)
        text = body()
        assert "[arg1+4]" in text and f"[{reg}+12]" in text and "[arg1+12]" not in text, text

    data = elf()
    code = bytes.fromhex("53 48 89 fb 8b 47 04 31 ff 03 43 08 5b c3")
    data[0x220:0x220+len(code)] = code
    for pos in (0x440, 0x540):
        struct.pack_into("<Q", data, pos, len(code))
    path.write_bytes(data)
    answer, = read("explain 1020")
    assert "SysV integer inputs" in answer["scope"] and "[arg1+8]" in str(answer["lines"]), answer


def check(exe, root):
    check_object_inputs(exe, root)
    path=root/"billing.dll"
    env=dict(os.environ,DFA_CACHE=str(root/"cache"))

    def query(*args):
        p=subprocess.run([exe,path,*args,"--json","--json-errors"],capture_output=True,env=env,timeout=30)
        assert p.returncode==0,p
        return json.loads(p.stdout)

    def body(at=0x1000):
        return "\n".join(row["text"] for row in query(f"--explain={at:x}","--native-limit=80")["lines"])

    def fields(at=0x1000,*args):
        return [r["text"] for r in query(f"--fields={at:x}",*args)["lines"]]

    def pe(*bodies):
        data,addresses=program([bytes.fromhex(x) for x in bodies])
        path.write_bytes(data)
        return addresses

    pe("48 8b 41 20 48 8b 51 18 48 89 10 48 85 d2 74 08 48 8b 49 20 48 89 4a 20 c3")
    accesses=fields()
    assert accesses==["arg1+0x20 read64 ptr","arg1+0x18 read64 ptr",
                      "*(arg1+0x20)+0x0 write64","*(arg1+0x18)+0x20 write64"],accesses
    pages=[query("--fields=entry","--native-limit=2",f"--native-skip={s}") for s in (0,2)]
    assert pages[0]["next_skip"]==2 and not pages[1]["limited"]
    assert pages[0]["lines"]+pages[1]["lines"]==query("--fields=entry")["lines"]
    commands=b"explain entry\nfields entry 2\nnext\nasm @1 1\nfields entry 20\n"
    replies=list(map(json.loads,subprocess.check_output([exe,path,"--session-compact"],input=commands,env=env).splitlines()))
    assert [x["text"] for x in replies[4]["lines"]]==accesses,replies
    assert replies[3]["lines"][0]["rva"]==0x1008,replies

    pe("48 8b 01 0f b7 40 04 c3")
    labels=root/"layout.dfa"
    labels.write_text("1000 u32 tier(Invoice* bill)\nInvoice+0 Customer* buyer\nCustomer+4 u16 grade\n")
    assert fields(0x1000,"--project="+str(labels))==["bill->buyer +0x0 read64 ptr",
                                                    "bill->buyer->grade +0x4 read16"]
    labels.write_text("1000 u32 tier(Invoice& bill)\nInvoice+0 Customer* buyer\nCustomer+4 u16 grade\n")
    project="--project="+str(labels)
    assert fields(0x1000,project)==["bill.buyer +0x0 read64 ptr","bill.buyer->grade +0x4 read16"]
    assert "return bill.buyer->grade" in str(query("--explain=tier",project))
    # Cold code follows the common return in file order, but executes
    # before it. The join needs both paths even when the jump goes backwards.
    pe("85 d2 75 04 8b 41 08 c3 8b 41 10 eb f7")
    assert fields()==["arg1+0x8 read32","arg1+0x10 read32"]
    pe("85 d2 75 04 8b 41 08 c3 48 89 d1 eb f7")
    assert not fields()
    pe("85 d2 75 04 8b 41 08 c3 89 51 08 eb f7")
    assert fields()==["arg1+0x8 read/write32 write@+1008"]
    pe("0f b6 41 01 c3")
    labels.write_text("1000 bool open(Invoice& bill)\nInvoice+1 bool active\n")
    assert fields(0x1000,project)==["bill.active +0x1 read8"]
    assert "bill.active" in str(query("--explain=open",project))
    labels.write_text("1000 void update(Invoice* bill, u32 cents)\nInvoice+8 u32 paid\nInvoice+12 u32 state\n")
    pe("85 d2 74 03 89 51 08 83 c2 01 89 51 0c c3")
    mixed=query("--explain=update",project)["lines"][0]["text"]
    assert "if (cents) bill->paid=cents" in mixed and "bill->state=edx" in mixed, mixed
    assert "cents+=" not in mixed and "bill->state=cents" not in mixed, mixed
    pe("89 d0 89 41 08 48 8b 42 08 c3")
    assert fields(0x1000,project)==["bill->paid +0x8 write32"]
    pe("48 85 c9 74 04 89 51 08 c3 c3")
    assert "bill" in str(query("--decompile=update",project)["lines"])
    labels.write_text("1000 u32 tier(Invoice* bill)\nInvoice+0 Customer* buyer\nCustomer+4 u16 grade\n")
    pe("48 89 c8 48 83 c0 10 8b 40 04 c3")
    assert fields()==["arg1+0x14 read32"]
    pe("8b 01 0f b7 51 02 89 41 08 c3")
    assert fields()==["arg1+0x0 read32 overlap","arg1+0x2 read16 overlap","arg1+0x8 write32"]
    pe("01 51 10 8b 41 10 c3")
    assert fields()==["arg1+0x10 read/write32"]
    pe("48 89 4c 24 08 48 8b 44 24 08 8b 40 04 c3")
    assert fields()==["arg1+0x4 read32"]
    pe("55 48 89 e5 48 89 7d f8 48 89 4d f0 48 8b 45 f0 8b 40 10 5d c3")
    assert fields()==["arg1+0x10 read32"]
    pe("48 8b 41 10 48 89 51 10 c3")
    assert fields()==["arg1+0x10 read/write64 write@+1004"]
    pe("8b 44 91 08 c3")
    assert fields()==["arg1[rdx*4]+0x8 read32"]
    for code in ("48 85 d2 74 03 48 89 d1 8b 41 08 c3", # two possible bases
                 "0f 1f 41 08 c3",                        # NOP with a memory encoding
                 "0f 18 49 08 0f ae 79 10 c3",            # PREFETCHT0 / CLFLUSH
                 "0f a3 51 08 c3",                        # signed BT index can select another word
                 "b1 00 8b 41 08 c3",                      # partial overwrite
                 "99 8b 42 08 c3",                         # CDQ destroys RDX
                 "67 8b 41 08 c3",                         # 32-bit address wrap
                 "48 89 4c 24 08 89 54 24 0a 48 8b 44 24 08 8b 40 04 c3", # partial slot overwrite
                 "48 89 4c 24 08 48 83 ec 20 48 8b 44 24 08 8b 40 04 c3", # changed frame
                 "64 8b 41 08 c3",                         # segment override
                 "48 8d 41 08 c3"):                        # address only
        pe(code)
        assert not fields(),(code,fields())

    # Two exits, with the same balanced ABI frame. Forced output and raw
    # assembly retain the original stack operations and the original RVAs.
    prefix="53 48 83 ec 20 "
    restore="48 83 c4 20 5b c3"
    two=prefix+"85 d2 74 09 8b 41 08 "+restore+" 8b 41 10 "+restore
    pe(two)
    compact=body()
    assert "rsp" not in compact and "push" not in compact and "pop" not in compact,compact
    assert compact.count("ret")==2 and "[rcx+8]" in compact and "[rcx+16]" in compact,compact
    for option in ("--decompile=entry","--function-asm=entry"):
        full=str(query(option,"--native-limit=80")["lines"])
        assert "push" in full and full.count("pop")==2 and "rsp" in full,full
    for case in (two.replace("74 09","74 07"),           # edge skips the restore
                 two[:-5]+"5f c3",                      # wrong saved register
                 prefix+"8b 44 24 10 "+restore,         # explicit stack use
                 prefix+"9c 58 8b 41 10 "+restore,      # implicit stack use and flags
                 prefix+"11 c0 89 01 "+restore,         # flags from the allocation
                 prefix+"8b 41 08 48 83 c4 28 5b c3"): # different stack size
        pe(case)
        text=body()
        assert "rsp" in text, (case,text)

    # The callee preserves RCX and computes a 32-bit result. The caller
    # reads the original pointer only after the call has completed.
    sub="8b 41 08 0f af 41 0c 2b 41 10 c3"
    wrapper="48 83 ec 28 e8 e7ffffff 8b 49 14 89 c2 29 c8 39 d1 ba 00 00 00 00 0f 43 c2 48 83 c4 28 c3"
    _,at=pe(sub,wrapper)
    text=body(at)
    assert "v0 = sub_1000(arg1)" in text and "v1 = mem32[arg1 + 20]" in text,text
    assert "return (v1 >= v0 ? 0 : u32(v0 - v1))" in text,text
    assert fields(at)==["arg1+0x14 read32"]
    labels.write_text("1000 u32 total(Invoice* bill)\n1010 u32 net(Invoice* bill)\nInvoice+20 u32 paid\n")
    typed=query("--explain=net","--project="+str(labels))["lines"][0]["text"]
    assert "v0 = total(bill)" in typed and "v1 = bill->paid" in typed,typed
    for callee,caller in (
        ("8b 41 08 31 c9 c3",wrapper),                     # clobbered pointer
        ("8b 41 08 89 41 14 c3",wrapper),                  # callee writes through pointer
        (sub,wrapper.replace("c4 28","c4 20")),            # unbalanced RSP
        (sub,wrapper.replace("8b 49 14","8b 4c 24 28")),   # local stack read
        ("8b 42 08 c3",wrapper),                           # unobserved first input
    ):
        _,address=pe(callee,caller)
        assert "v0 = " not in body(address),(callee,caller,body(address))

    # Empty wrappers can forward their input in another register. Validate
    # both the adjusted field and the instruction that actually dereferenced
    # it. Local fields above always take precedence over this one-hop view.
    labels.write_text("1000 load\n1010 i32 read(Invoice* bill)\nInvoice+20 i32 paid\n")
    for transfer in ("e9 e7ffffff","e8 e7ffffff c3"):
        _,at=pe("8b 42 04 c3","48 8d 51 10 "+transfer)
        answer=query("--fields=read",project)
        assert answer["lines"]==[{"rva":0x1000,"text":"bill->paid +0x14 read32"}],answer
        assert "possible callee accesses via load at +0x1014" in answer["scope"],answer
        assert fields(at)==["arg1+0x14 read32"]
        answers=list(map(json.loads,subprocess.check_output([exe,path,"--session",project],
                    input=b"explain read\nfields read\nasm @1 1\nfields read\n",env=env).splitlines()))
        assert answers[1]==answers[3] and answers[2]["lines"][0]["rva"]==0x1000,answers
    _,at=pe("8b 42 04 c3","48 89 ca b2 01 e9 e6ffffff")
    assert not fields(at)
    _,mid,at=pe("8b 41 04 c3","e9 ebffffff","e9 ebffffff")
    assert fields(mid)==["arg1+0x4 read32"] and not fields(at)
    _,at=pe("8b 41 04 c3","48 83 c1 08 eb ea")
    assert fields(at)==["arg1+0xc read32"],fields(at)
    _,at=pe("90 8b 41 04 c3","48 83 c1 08 eb eb")
    assert not fields(at)
    _,at=pe("8b 41 04 c3","85 d2 74 05 e9 e7ffffff 48 89 d1 e9 dfffffff")
    # Both rows refer to the same callee instruction but to different
    # caller objects. Only identical accesses may share the first site.
    assert fields(at)==["arg1+0x4 read32 via +0x1014","arg2+0x4 read32 via +0x101c"],fields(at)
    _,_,at=pe("8b 41 04 c3","8b 51 04 c3","85 d2 75 05 e9 d7ffffff e9 e2ffffff")
    assert fields(at)==["arg1+0x4 read32 via +0x1024 x2"],fields(at)
    _,at=pe("8b 41 04 c3","ff d2 c3")
    assert not fields(at)
    # The second routine inspects a new object from a factory. Calling it
    # from the third does not make that object a field of the wrapper input.
    pe("c3","e8 ebffffff 8b 40 04 c3","e9 ebffffff")
    labels.write_text("1000 Item* factory()\n1010 u32 inspect()\n1020 u32 wrap(Item* item)\nItem+4 u32 value\n")
    assert any("->value" in s for s in fields(0x1010,project))
    assert not fields(0x1020,project)
    # No unbounded secondary discovery and no silent partial result.
    _,at=pe("90 "*400+"8b 41 04 c3","e9 5bfeffff")
    assert at==0x11a0
    answer=query("--fields=11a0")
    assert not answer["lines"] and "callee budget" in answer["scope"],answer

    # A table base formed with a RIP-relative LEA, followed by a masked
    # index derived from a field. No static substitution of the table data.
    data=image()
    code=bytes.fromhex("48 8d 15 f90f0000 0f b7 41 14 83 e0 3f 0f b6 04 02 c3")
    data[0x200:0x200+len(code)]=code
    path.write_bytes(data)
    table=body()
    assert "image+0x2000" in table and "mem16[arg1 + 20]" in table and "& 63" in table and "mem8[" in table,table
    struct.pack_into("<i",data,0x203,0x7fffffff)
    path.write_bytes(data)
    assert "return mem8[" not in body()

    # A real data symbol is directly queryable. Its spelling cannot be
    # rewritten as a formal parameter in a generated expression.
    data=elf()
    data[0x200:0x208]=bytes.fromhex("0f b6 05 f90f0000 c3")
    path.write_bytes(data)
    assert body()=="return mem8[&sym:currency]",body()
    name=data.find(b"currency\0")
    assert name>0
    data[name:name+5]=b"arg1\0"
    path.write_bytes(data)
    labels.write_text("1000 u32 check(Item* item)\n")
    assert "mem8[&sym:arg1]" in str(query("--explain=check",project))
    data[name:name+5]=b"x+y1\0"
    path.write_bytes(data)
    assert "image+0x2000" in str(query("--decompile=entry")["lines"])
    assert "x+y1" not in body()

    for data,offset,rva in ((elf(),0x220,0x1020),(macho(),0x320,0x320)):
        data[offset:offset+4]=bytes.fromhex("8b 47 08 c3")
        path.write_bytes(data)
        assert fields(rva)==["arg1+0x8 read32"]


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(),Path(tmp))
    print("[PASS] field evidence, typed dereferences, call results and static tables")
