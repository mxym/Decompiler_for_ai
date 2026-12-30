"""Static queries over known PE64 bytes. The test never executes the fixture."""
import ast
import json
import operator
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

from native_explain_cases import check_explain_cases
from native_xref_cases import check_xref_cases, check_transfer_flags, check_transfer_batches
from cli_views import view_args


def image():
    data = bytearray(0x600)
    data[:2] = b"MZ"
    struct.pack_into("<I", data, 0x3c, 0x80)
    data[0x80:0x84] = b"PE\0\0"
    struct.pack_into("<HH", data, 0x84, 0x8664, 2)
    struct.pack_into("<HH", data, 0x94, 240, 0x22)
    opt = 0x98
    struct.pack_into("<H", data, opt, 0x20b)
    struct.pack_into("<I", data, opt+16, 0x1000)
    struct.pack_into("<Q", data, opt+24, 0x140000000)
    struct.pack_into("<II", data, opt+32, 0x1000, 0x200)
    struct.pack_into("<II", data, opt+56, 0x3000, 0x200)
    struct.pack_into("<H", data, opt+68, 3)
    struct.pack_into("<I", data, opt+108, 16)
    for i, (name, rva, raw, flags) in enumerate(((b".text", 0x1000, 0x200, 0x60000020),
                                                  (b".rdata", 0x2000, 0x400, 0x40000040))):
        sh = opt+240+40*i
        data[sh:sh+len(name)] = name
        struct.pack_into("<IIII", data, sh+8, 0x100, rva, 0x200, raw)
        struct.pack_into("<I", data, sh+36, flags)
    # call 1020; lea rdx,[rip+... -> 2000]; ret
    data[0x200:0x20d] = bytes.fromhex("e8 1b000000 48 8d 15 f40f0000 c3")
    data[0x220:0x224] = bytes.fromhex("8d 41 07 c3")  # return a1 + 7
    data[0x230:0x235] = bytes.fromhex("e9 ebffffff")  # unreferenced jmp to 1020
    # mov eax,3; mov edx,eax; test edx,edx; js +1; ret; ret
    data[0x240:0x24d] = bytes.fromhex("b8 03000000 89c2 85d2 7801 c3 c3")
    data[0x400:0x406] = b"hello\0"
    return data


def check_display_pages(exe, tmp, large):
    # A large extent with a small reachable body. Explain, calls and
    # raw instruction pages must agree in either session order.
    views=bytearray(large)
    struct.pack_into("<II",views,0x98+136,0x2f00,12)
    struct.pack_into("<III",views,0x2100,0x1000,0x2200,0)
    code=bytes.fromhex("48 8d 05 f9 13 00 00 ff d0 e8 f2 13 00 00 e8 ed 13 00 00 c3")
    views[0x200:0x200+len(code)]=code
    views[0x1600]=0xc3
    path=Path(tmp)/"call-pages.exe"
    path.write_bytes(views)
    def listing(commands,*options):
        raw=subprocess.check_output([exe,path, "--json=v1","--session=full","--gpu=off",*options],
                                    input=("\n".join(commands)+"\n").encode(),timeout=30)
        return list(map(json.loads,raw.splitlines()))
    pages=["calls entry 1","calls entry 1 1","asm func:entry 3","asm func:entry 3 3"]
    first=listing(pages)
    warm=listing(["explain entry 3",*pages,"explain detail=full entry 8",*pages])
    assert first==warm[1:5]==warm[6:],(first,warm)
    assert first[0]["lines"][0]["rva"]==0x1007 and "0x2400" in first[0]["lines"][0]["text"]
    assert "x2" in first[1]["lines"][0]["text"]
    assert [v["rva"] for r in first[2:] for v in r["lines"]]==[0x1000,0x1007,0x1009,0x100e,0x1013]

    def split(hot,cold,head,tail,extent=None):
        data=bytearray(large)
        for at,block in ((hot,head),(cold,tail),(0x2a00,b"\xc3"),(0x2b00,b"\xc3"*10)):
            data[at-0xe00:at-0xe00+len(block)]=block
        struct.pack_into("<I",data,0x98+16,hot)
        struct.pack_into("<II",data,0x98+136,0x2f00,24)
        primary=(hot,hot+(extent or len(head)),0x2f40)
        for i,row in enumerate(sorted((primary,(cold,cold+len(tail),0x2f48)))):
            struct.pack_into("<III",data,0x2100+12*i,*row)
        struct.pack_into("<I",data,0x2140,1)
        struct.pack_into("<IIII",data,0x2148,0x21,*primary)
        path.write_bytes(data)

    # Separated hot/cold pieces in either address order. Every indirect
    # call has its own target. The cold branch rejoins the hot epilogue.
    for hot,cold in ((0x1000,0x2700),(0x1800,0x1000)):
        path=Path(tmp)/f"split-{hot:x}.exe"
        head=bytes.fromhex("85 c9 0f 85")+struct.pack("<i",cold-hot-8)
        head+=b"\xe8"+struct.pack("<i",0x2a00-hot-13)+b"\xc3"
        tail=bytearray(b"\x90"*192)
        sites=[]
        for i in range(10):
            sites.append(cold+len(tail)+7)
            tail+=bytes.fromhex("48 8d 05")+struct.pack("<i",0x2b00+i-sites[-1])+b"\xff\xd0"
        tail+=b"\xe9"+struct.pack("<i",hot+8-cold-len(tail)-5)
        split(hot,cold,head,tail,0x1100)
        cmds=["explain entry 512",f"calls rva:{cold:x} 32","asm func:entry 512"]
        body,calls,raw=listing(cmds)
        assert [calls,raw,body]==listing([*cmds[1:],cmds[0]])
        assert len(raw["lines"])==4+192+2*len(sites)+1
        targets={line["rva"]:line["text"] for line in calls["lines"]}
        assert set(targets)=={hot+8,*sites},targets
        assert all(f"0x{0x2b00+i:x}" in targets[ip] for i,ip in enumerate(sites)),targets
        assert body["lines"][0]["rva"]==hot and raw["lines"][0]["rva"]==min(cold,hot)

        # Both branches write through arg1. A load after they meet can
        # still use it unless a branch replaced the base register.
        branch=bytes.fromhex("85 d2 0f 84")+struct.pack("<i",cold-hot-8)
        main=branch+bytes.fromhex("89 51 04 8b 41 08 c3")
        for rebase in (False,True):
            cold_op=bytes.fromhex("48 89 d1" if rebase else "c7 01 2a 00 00 00")
            jump=b"\xe9"+struct.pack("<i",hot+11-cold-len(cold_op)-5)
            split(hot,cold,main,cold_op+jump)
            cmds=["fields entry",f"explain rva:{cold:x} 32","explain detail=full entry 32"]
            fields,body,detail=listing(cmds)
            assert [detail,body,fields]==listing(cmds[::-1])
            assert body["lines"][0]["rva"]==detail["lines"][0]["rva"]==hot
            seen={r["text"] for r in fields["lines"]}
            wanted={"arg1+0x4 write32"}
            if not rebase:
                wanted.update(("arg1+0x0 write32","arg1+0x8 read32"))
            assert seen==wanted,fields
            assert "else" in body["lines"][0]["text"],body

    # A fall-through across the split is a real back edge. Entering at
    # the increment would execute it unconditionally on the first visit.
    split(0x1800,0x17fe,bytes.fromhex("85 d2 0f 84 f6 ff ff ff 89 11 31 c0 c3"),bytes.fromhex("ff c2"))
    body,detail,fields=listing(["explain entry 32","explain detail=full entry 32","fields entry"])
    for page in (body,detail):
        line=page["lines"][0]
        assert line["rva"]==0x1800 and line["text"].index("if")<line["text"].index("edx++")
        assert "goto L1800" in line["text"],line
    assert fields["lines"][0]["text"]=="arg1+0x0 write32",fields

    # The two physical address ranges own their own folded notes, even on
    # separate display pages. No annotation can leak across the wrap.
    head=bytes.fromhex("85 d2 0f 84 f8 f7 ff ff 89 11 8d 42 01 c3")
    split(0x1800,0x1000,head,bytes.fromhex("c7 01 2a 00 00 00 31 c0 c3"))
    project=Path(tmp)/"split.dfa"
    project.write_text("1800 u32 set_value(u64 p, u32 value)\n1802 ; check zero\n"
                       "1808 ; primary store\n1000 ; other store\n1006 ; clear result\n",encoding="utf-8")
    for cmd in ("explain detail=full","explain"):
        full,one,rest=listing([cmd+" entry 32",cmd+" entry 3",cmd+" entry 32 3"],"--project="+str(project))
        text=full["lines"][0]["text"]
        assert text==one["lines"][0]["text"]+"\n"+rest["lines"][0]["text"]
        for marker in ("check zero","primary store","other store","clear result"):
            assert text.count(marker)==1,text
        assert "primary store" in one["lines"][0]["text"] and "other store" in rest["lines"][0]["text"]
        assert "return 0" in text,text


def assert_branch_equivalent(full, compact, site, target):
    """Keep the full branch evidence and the exact destination in the compact view."""
    a, *tail = full["lines"]
    mnemonic, address, predicate = a["text"].split(maxsplit=2)
    assert a["rva"] == site and int(address, 16) == 0x140000000 + target, a
    assert predicate.startswith("(taken when "), a
    _, separator, proof = predicate.partition(" ; ")
    first = dict(a, text=f"{mnemonic} +0x{target:x}" + separator + proof)
    assert compact["lines"] == [first, *tail], (full, compact)
    assert full["limited"] == compact["limited"] and full.get("next_skip") == compact.get("next_skip")


def program(bodies):
    """An x64 PE with exact runtime-function extents and independently known entry RVAs."""
    offsets, text, table = [], bytearray(), bytearray()
    for body in bodies:
        start = 0x1000 + len(text)
        offsets.append(start)
        table += struct.pack("<III", start, start + len(body), 0)
        text += body
        text += b"\xcc" * (-len(text) % 16)
    raw = (len(text) + 511) // 512 * 512
    pdata = (0x1000 + len(text) + 4095) // 4096 * 4096
    head = image()[:512]
    sh = 0x98 + 240
    struct.pack_into("<IIII", head, sh + 8, len(text), 0x1000, raw, 512)
    struct.pack_into("<IIII", head, sh + 48, len(table), pdata, len(table), 512 + raw)
    struct.pack_into("<II", head, 0x98 + 136, pdata, len(table))
    struct.pack_into("<I", head, 0x98 + 56, pdata + (len(table) + 4095) // 4096 * 4096)
    return head + text + bytes(raw - len(text)) + table, offsets


def eval_u32(node, arg):
    """Evaluate only the integer expression grammar emitted for our arithmetic fixtures."""
    if isinstance(node, ast.Name) and node.id == "arg1":
        return arg
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("u32","u64"):
        assert len(node.args) == 1 and not node.keywords
        return eval_u32(node.args[0], arg) & ((1 << int(node.func.id[1:])) - 1)
    if isinstance(node, ast.BinOp):
        ops = {ast.Add: operator.add, ast.Sub: operator.sub, ast.BitXor: operator.xor, ast.Mult: operator.mul,
               ast.BitAnd: operator.and_, ast.RShift: operator.rshift, ast.LShift: operator.lshift}
        return ops[type(node.op)](eval_u32(node.left, arg), eval_u32(node.right, arg))
    raise AssertionError(ast.dump(node))



def check_inline_assembly_scope(exe, directory):
    path = Path(directory) / "rotate.exe"
    data = image()
    # Rotate through the incoming carry. Saving and restoring four registers
    # in the second copy makes the automatic view choose compact pseudo-C.
    body = bytes.fromhex("89 c8 d1 d0 c3")
    data[0x233:0x233+len(body)] = body
    framed = bytes.fromhex("53 55 56 57") + body[:-1] + bytes.fromhex("5f 5e 5d 5b c3")
    data[0x200:0x200+len(framed)] = framed
    path.write_bytes(data)

    for mode, address, asm_row in (("explain detail=full", "1033", 1), ("explain", "entry", 2)):
        request = view_args(mode, address)
        def query(*flags):
            return json.loads(subprocess.check_output([exe, path, *request, "--json=v1", *flags], timeout=30))

        full = query()
        first = query("--native-limit=1")
        inline = query("--native-limit=1", f"--native-skip={asm_row}")
        scope = full["scope"]
        assert scope.startswith("pseudo-C") and "inline assembly" in scope, full
        assert first["scope"] == inline["scope"] == scope
        expected = "asm { rcl eax, 0x01 }" if mode == "explain detail=full" else "rcl eax, 1"
        evidence = 0x1035 if mode == "explain detail=full" else 0x1006
        assert inline["lines"] == [{"rva": evidence, "text": expected}], inline
        assert "rcl" not in first["lines"][0]["text"]
        commands = f"{mode} {address} 1\n{mode} {address} 1 {asm_row}\n{mode} {address}\n".encode()
        for session in ("--session=full", "--session"):
            output = subprocess.check_output([exe, path, "--json=v1", session], input=commands, timeout=30)
            answers = list(map(json.loads, output.splitlines()))
            if session == "--session":
                for answer in answers[1:]:
                    assert answer.pop("scope_ref") == "prev"
                    answer["scope"] = answers[0]["scope"]
            assert answers == [first, inline, full]


def check_distinct_direct_calls(exe, directory):
    # Two relative calls to one leaf, an indirect call, and an uncertain tail.
    code = bytes.fromhex("48 83 ec 28 e8 17 00 00 00 e8 12 00 00 00 ff d3 48 83 c4 28 ff e2")
    data, starts = program([code, bytes.fromhex("31 c0 c3")])
    assert starts == [0x1000, 0x1020]
    path = Path(directory) / "direct-caller.exe"
    path.write_bytes(data)
    commands = (
        "calls entry", "calls direct:entry", "calls direct:entry 1", "next",
        "calls direct:entry", "asm @1 1", "calls direct:entry", "asm @2 1", "calls entry",
        "asm 1000 1", "calls direct:@1", "asm 1000 1", "calls direct:4096", "calls direct:dec:4096",
        "calls direct:direct:entry")
    for mode in ("--session=full", "--session"):
        raw = subprocess.check_output([exe, path, "--json=v1", mode, "--gpu=off"],
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        old, direct, first, second, _, one, _, two, again, _, from_row, _, ambiguity, decimal, nested = map(
            json.loads, raw.splitlines())
        assert old == again and [r["rva"] for r in old["lines"]] == [0x1004, 0x100e], old
        assert "x2" in old["lines"][0]["text"]
        assert direct["scope"].startswith("reachable direct calls; partial:"), direct
        assert [(r["rva"], r["text"]) for r in direct["lines"]] == [(0x1004, "+0x1020"), (0x1009, "+0x1020")]
        assert direct["lines"] == first["lines"]+second["lines"] == from_row["lines"] == decimal["lines"]
        assert first["next_skip"] == 1 and first["limited"] and not second["limited"]
        assert [one["lines"][0]["rva"], two["lines"][0]["rva"]] == [0x1004, 0x1009]
        assert ambiguity["error"].startswith("ambiguous address: previous JSON dec:4096"), ambiguity
        assert "error" in nested, nested
    single=json.loads(subprocess.check_output(
        [exe, path, "--calls=direct:1000", "--json=v1", "--gpu=off"], timeout=30))
    assert [(r["rva"], r["text"]) for r in single["lines"]] == [(0x1004, "+0x1020"), (0x1009, "+0x1020")]


def call_pages(exe, path, tmp, mode, *commands):
    # Keep these fixtures separate from the single-index cache tests below.
    env = dict(os.environ, DFA_CACHE=str(Path(tmp) / "direct-call-page-cache"))
    result = subprocess.run([exe, path, mode, "--json=v1", "--gpu=off"], env=env,
                            input=("\n".join(commands)+"\n").encode(),
                            capture_output=True, check=True, timeout=20)
    assert not result.stderr, result.stderr
    rows = [json.loads(line) for line in result.stdout.splitlines()]
    assert len(rows) == len(commands), rows
    prior = None
    for row in rows:
        if row.pop("scope_ref", None) == "prev":
            assert prior is not None, row
            row["scope"] = prior
        prior = row.get("scope")
    return rows


def check_call_scope(exe, tmp):
    # Return EAX from a load *after* the selected call. Keep that
    # uncertainty on the full function and on subsequent pages only.
    path = Path(tmp) / "call-scope.exe"
    for setup, leaf, expected in (
        ("d1 d0 b9 07000000", "89 c8 c3", ()),  # unrelated RCL
        ("8b 4c24 20", "89 c8 c3", ("rsp=entry.rsp-56",)),
        ("", "ff e0", ("inline assembly",)),
        ("48 8b 01 48 89 d9", "8b 01 c3", ("Win64 inputs", "assumes Win64 callee-save")),
    ):
        head = bytes.fromhex("53 48 83 ec 30 48 89 cb " + setup)
        site = 0x1000 + len(head)
        code = head + b"\xe8" + struct.pack("<i", 0x1020-site-5) + bytes.fromhex("8b 43 08 48 83 c4 30 5b c3")
        data, entries = program([code, bytes.fromhex(leaf)])
        assert entries == [0x1000, 0x1020]
        info = bytes.fromhex("01 05 02 00 05 52 01 30")
        struct.pack_into("<I", data, len(data)-16, 0x2018)
        for off in (48, 56):
            struct.pack_into("<I", data, 0x98+240+off, 24+len(info))
        path.write_bytes(data + info)
        command = f"explain call:{site:x} 1"
        for mode in ("--session=full", "--session"):
            whole, one, after, again, full = call_pages(
                exe, path, tmp, mode, "explain 1000", command, "next", command, "explain 1000")
            assert whole == full and one == again and "EAX result?" in full["scope"], whole
            assert after["scope"] == full["scope"] and "1020" in one["lines"][0]["text"], (one, after)
            if mode == "--session=full":
                assert one["scope"] == full["scope"], one
            else:
                assert set(one["scope"].split("; ")) == {"pseudo-C", *expected}, one


def check_pe_call_pages(exe, tmp):
    def updates(n):
        return b"".join(bytes((0x83, 0xc0, i % 120+1, 0x89, 0x44, 0x24, 8)) for i in range(n))

    # Exercise a cached small function, a page crossing the first 4096-op
    # boundary, and a call in a later window, each with the same target twice.
    for n in (22, 2044, 2055):
        prefix = bytes.fromhex("48 83 ec 28 b9 0b000000")
        middle = updates(n) + bytes.fromhex("b9 29000000")
        tail = updates(25) + bytes.fromhex("48 83 c4 28 c3")
        first = 0x1000 + len(prefix)
        second = first + 5 + len(middle)
        target = (second + 5 + len(tail) + 15) & ~15
        def call(site):
            return b"\xe8" + struct.pack("<i", target - site - 5)
        code = prefix + call(first) + middle + call(second) + tail
        data, entries = program([code, bytes.fromhex("8d 41 05 c3")])
        assert entries == [0x1000, target]
        path = Path(tmp) / f"direct-{n}.exe"
        path.write_bytes(data)
        for mode in ("--session=full", "--session"):
            def ask(*commands):
                return call_pages(exe, path, tmp, mode, *commands)
            listing, focused, after, home, head, plain = ask(
                "calls direct:1000", "explain @2", "next", "explain 1000", "calls direct:1000", "explain @1")
            assert listing == head and [x["rva"] for x in listing["lines"]] == [first, second]
            assert home == plain and home != focused, (mode, n, home, focused)
            assert any(f"{target:x}" in row["text"] and "41" in row["text"]
                       for row in focused["lines"]), (n, focused)
            start = focused["next_skip"] - 12
            assert (start - home["next_skip"]) % 12 == 0 and start >= home["next_skip"]
            assert ask(f"explain 1000 12 {start}", "next") == [focused, after], (n, focused, after)
            # No list, previous decoded function or reference index is needed.
            assert ask(f"explain call:rva:{second:x}", "next") == [focused, after]
            assert ask(f"explain call:off:{0x200+second-0x1000:x}")[0] == focused
            assert ask(f"explain call:va:{0x140000000+second:x}")[0] == focused
            assert ask("calls direct:entry", "explain call:@2", "next")[1:] == [focused, after]
            assert ask(f"explain call:{first:x}")[0] == home
            # An explicit row count uses ordinary unabridged row numbers.
            custom, following = ask(f"explain call:rva:{second:x} 7", "next")
            assert custom["next_skip"] > 7 and custom["next_skip"] % 7 == 0, custom
            assert ask(f"explain 1000 7 {custom['next_skip']-7}", "next") == [custom, following]
            if mode=="--session=full" and n==22:
                command=[exe,path,f"--explain=call:0x{second:x}","--gpu=off"]
                single=json.loads(subprocess.check_output([*command,"--json=v1"],timeout=10))
                assert single==focused,(single,focused)
                text=subprocess.check_output(command,timeout=10).decode()
                assert f"continue --native-skip={focused['next_skip']}" in text,text
                page=json.loads(subprocess.check_output(
                    [*command,"--json=v1",f"--native-skip={focused['next_skip']}"],timeout=10))
                assert page==after,(page,after)
            refs = ask(f"xref call:{target:x}", "explain @2", "next")
            assert refs[1:] == [focused, after], (n, refs)
            # Ranking a caller must select the very same body window.
            # The proof is separate, and is not repeated on continuation.
            combined, continued, machine = ask(f"explain caller:rva:{target:x},2", "next",
                                                f"asm rva:{second:x} 1")
            proof = machine["lines"][0]
            assert combined.pop("call") == proof and combined.pop("coverage") == refs[0]["coverage"]
            assert [combined, continued] == [focused, after], (n, combined, continued)
            if n == 22:
                direct = ask(f"explain caller:off:{0x200+target-0x1000:x}",
                             f"explain caller:va:{0x140000000+target:x},1",
                             f"asm rva:{target:x} 1", "explain caller:@1")
                assert direct[0] == direct[1] == direct[3] and direct[0]["call"]["rva"] == first
                assert direct[0]["lines"] == home["lines"]
                one = json.loads(subprocess.check_output(
                    [exe,path,f"--explain=caller:{target:x},2","--gpu=off","--json=v1"],
                    env=dict(os.environ, DFA_CACHE=str(Path(tmp) / "direct-call-page-cache")),timeout=10))
                assert one["call"] == proof and one["lines"] == focused["lines"]
                rows = ask("calls direct:1000", "explain @2 12", "calls direct:1000", "asm @2 1",
                           "explain @1", "calls direct:1000", "explain @3", "explain @2")
                assert rows[1] == rows[4] == rows[7] == home and "error" in rows[6], rows
                assert rows[3]["lines"][0]["rva"] == second
                assert ask("calls 1000", "explain @1")[1] == home

    # The two calls collapse into a single short-circuit expression.
    # Each origin must survive the merge. An unrelated indirect exit
    # instead keeps both calls separate and the partial scope intact.
    for exit_op in ("c3", "ff e0"):
        code = bytearray.fromhex("48 83 ec 28")
        def to(dst):
            code.extend(b"\xe8" + struct.pack("<i", dst - 0x1000 - len(code) - 5))
        to(0x1000)
        code.extend(updates(16))
        code.extend(bytes.fromhex("85 db 74 1d b9 29000000"))
        to(0x1200)
        code.extend(bytes.fromhex("84 c0 74 0f b9 2a000000"))
        to(0x1210)
        code.extend(bytes.fromhex("84 c0 74 01 90"))
        code.extend(updates(19))
        # A self-call late in the body has a linked destination.
        to(0x1000)
        code.extend(bytes.fromhex("48 83 c4 28 " + exit_op))
        padding = 0x200 - ((len(code)+15) & ~15)
        data, entries = program([code, b"\xcc"*padding, bytes.fromhex("8d 41 05 c3"), bytes.fromhex("8d 41 06 c3")])
        assert entries[2:] == [0x1200, 0x1210]
        path = Path(tmp) / f"predicate-{exit_op}.exe"
        path.write_bytes(data)
        rows = call_pages(exe, path, tmp, "--session", "calls direct:1000", "explain @2",
                          "calls direct:1000", "explain @3", "calls 1000", "explain @2",
                          "xref 1210", "explain @1", "calls direct:1000", "explain @4")
        assert rows[1] == rows[5] and rows[3] == rows[7], rows
        exact=call_pages(exe,path,tmp,"--session",
                         *(f"explain call:rva:{r['rva']:x}" for r in rows[0]["lines"]))
        assert exact[1:]==[rows[1],rows[3],rows[9]],exact
        assert "1200(" in rows[1]["lines"][0]["text"] and "1210(" in rows[3]["lines"][0]["text"], rows
        assert "call +0x1000" in rows[9]["lines"][0]["text"] and not rows[9]["limited"], rows[9]
        if exit_op == "c3":
            assert rows[1] == rows[3] and "&&" in rows[1]["lines"][0]["text"], rows
        else:
            assert "partial" in rows[1]["scope"], rows


def check_selected_import_pages(exe, tmp):
    path = Path(tmp) / "selected-import.dll"
    indirect = bytes.fromhex("ff15 00000000")

    def install(code, sites, *, wrong_slot=False, delayed=False, operand=indirect, writable=False):
        data, _ = program([code])
        section = 0x98 + 240 + 40
        _, base, _, file = struct.unpack_from("<4I", data, section + 8)
        data.extend(bytes(file + 512 - len(data)))
        struct.pack_into("<4I", data, section + 8, 512, base, 512, file)
        if writable:
            struct.pack_into("<I", data, section + 36, 0xc0000040)
        if delayed:
            struct.pack_into("<II", data, 0x98 + 216, base + 32, 64)
            struct.pack_into("<8I", data, file + 32, 1, base + 176, 0, base + 128, base + 112, 0, 0, 0)
        else:
            struct.pack_into("<II", data, 0x98 + 120, base + 32, 40)
            struct.pack_into("<5I", data, file + 32, base + 112, 0, 0, base + 176, base + 128)
        for offset in (112, 128):
            struct.pack_into("<Q", data, file + offset, base + 144)
        struct.pack_into("<12s", data, file + 146, b"ReportCost")
        struct.pack_into("<12s", data, file + 176, b"prices.dll")
        for pc in sites:
            end = pc + len(operand)
            assert code[pc-0x1000:end-0x1000] == operand
            slot = base + (136 if wrong_slot else 128)
            struct.pack_into("<i", data, 512 + end - 0x1000 - 4, slot - end)
        path.write_bytes(data)

    # A known IAT slot has no immediate branch target. Both sides of the
    # 4096-instruction window boundary must still select the right call.
    prefix = bytes.fromhex("4883ec28 b901000000") + indirect
    prefix += bytes.fromhex("83c001 89442408") * 2055 + bytes.fromhex("b929000000")
    code = prefix + indirect + bytes.fromhex("ffd0 4883c428 c3")
    first, second = 0x1009, 0x1000 + len(prefix)
    install(code, (first, second))
    target = "call iat[prices.dll!ReportCost]"
    query = f"explain call:rva:{second:x}"
    for mode in ("--session=full", "--session"):
        home, later, after, early, again, last = call_pages(exe, path, tmp, mode,
            "explain entry 12", query+" 1", "next", "explain call:1009 1", query+" 1", "explain entry 12")
        assert home == last and later == again and later["next_skip"] > 4096
        assert later["lines"] == [{"rva": second-5, "text": target+" [ecx=41]"}], later
        assert early["lines"] == [{"rva": first-5, "text": target+" [ecx=1]"}], early
        assert after["lines"][0]["rva"] == second+6
        more, page, following, bad = call_pages(exe, path, tmp, mode,
            f"{query} 1 {later['next_skip']}", query+" 3", "next", f"explain call:rva:{second+6:x} 1 2")
        assert more == after and bad.get("error")
        assert call_pages(exe, path, tmp, mode, f"explain entry 3 {page['next_skip']-3}", "next") == [page, following]
    for option in ("wrong_slot", "delayed"):
        install(code, (first, second), **{option: True})
        bad = call_pages(exe, path, tmp, "--session", query+" 1", query+" 1 2")
        assert all(r.get("error") for r in bad), bad

    # A register fed by the ordinary IAT still denotes a register CALL.
    # Never create an E8 edge or move the body anchor to the load.
    load = bytes.fromhex("4c8b35 00000000")
    call = bytes.fromhex("41ffd6")
    tail = bytes.fromhex("4883c428 c3")
    frame = bytes.fromhex("4883ec28")
    line = "call r14 -> prices.dll!ReportCost"
    code = frame + bytes.fromhex("b9e8030000") + load + call + call + tail
    install(code, (0x1009,), operand=load)
    for mode in ("--session=full", "--session"):
        before, calls, one, after, again, other, more, full, direct, raw = call_pages(exe, path, tmp, mode,
            "explain entry", "calls entry", "explain call:@1 1", "next", "explain call:rva:1010 1",
            "explain call:1013 1", "explain call:1010 1 4", "explain entry", "calls direct:entry", "asm 1010 1")
        assert calls["lines"][0]["rva"] == 0x1010 and one == again and before == full
        assert one["lines"] == [{"rva": 0x1010, "text": line+" [prior ecx=0x3e8@+0x1004]"}], one
        assert line in before["lines"][0]["text"] and "[prior" not in before["lines"][0]["text"]
        assert after == more and after["lines"][0]["rva"] == 0x1013 and other.get("error")
        assert not direct["lines"] and raw["lines"] == [{"rva": 0x1010, "text": "call r14"}]

    # Preserve the setter width. A byte overwrite or intervening use
    # makes an earlier literal inappropriate as call input evidence.
    for setup, prior in (("b9ffffffff", "ecx=0xffffffff"), ("48b9ffffffffffffffff", "rcx=0xffffffffffffffff"),
                         ("b9ffffffff b101", ""), ("b9ffffffff 89ca", "")):
        prefix = frame + bytes.fromhex(setup)
        ip = 0x1000 + len(prefix)
        install(prefix + load + call + tail, (ip,), operand=load)
        one, = call_pages(exe, path, tmp, "--session", f"explain call:rva:{ip+7:x} 1")
        expected = f" [prior {prior}@+0x1004]" if prior else ""
        assert one["lines"] == [{"rva": ip+7, "text": line+expected}], one

    # Cross the rendering boundary between the load and its CALL. A
    # literal already folded at this site must not reappear as a prior.
    for pad in (0, 2047):
        prefix = frame + bytes.fromhex("83c001 89442408") * pad
        code = prefix + load + bytes.fromhex("b929000000") + call + tail
        ip = 0x1000 + len(prefix)
        install(code, (ip,), operand=load)
        query = f"explain call:rva:{ip+12:x}"
        one, after, again, invalid = call_pages(exe, path, tmp, "--session",
            query+" 1", "next", query+" 1", f"explain call:rva:{ip:x} 1")
        assert one == again and invalid.get("error")
        assert one["lines"] == [{"rva": ip+7, "text": "call r14 [ecx=41] -> prices.dll!ReportCost"}], one
        assert after["lines"][0]["rva"] == ip+15

    # A conflicting path, subregister write, data-dependent jump or ABI
    # reuse is insufficient, including for a continuation with a skip.
    for before, between, end in (("85c9 7407", "", tail), ("", "41b601", tail),
                                 ("", "4189ce", tail), ("", "85c9 7400", tail),
                                 ("", "ffd0", tail), ("", "", bytes.fromhex("ffe0"))):
        prefix = frame + bytes.fromhex(before)
        body = prefix + load + bytes.fromhex(between)
        install(body + call + end, (0x1000+len(prefix),), operand=load)
        query = f"explain call:rva:{0x1000+len(body):x} 1"
        bad = call_pages(exe, path, tmp, "--session", query, query+" 1")
        assert all(r.get("error") for r in bad), (before, between, bad)
    for option in ("wrong_slot", "delayed", "writable"):
        install(frame + load + call + tail, (0x1004,), operand=load, **{option: True})
        bad, = call_pages(exe, path, tmp, "--session", "explain call:100b 1")
        assert bad.get("error"), (option, bad)

    # A scheduled arm rejoins an earlier block. Its final import is part
    # of the guard row, distinct from calls that compute the predicate.
    for count in (1, 2):
        body = bytearray.fromhex("4883ec28 f60101 7408 894104 4883c428 c3")
        for _ in range(count):
            body += b"\xe8" + struct.pack("<i", 0x80 - len(body) - 5)
            body += bytes.fromhex("85c0 74") + struct.pack("<b", 9 - len(body) - 4)
        pc = 0x1000 + len(body)
        body += indirect + b"\xeb" + struct.pack("<b", 9 - len(body) - 8)
        body += bytes(0x80 - len(body)) + bytes.fromhex("31c0 c3")
        install(body, [pc])
        selected = f"explain call:rva:{pc:x} 1"
        before, action, after, test, repeat, full = call_pages(exe, path, tmp, "--session",
            "explain entry", selected, "next", "explain call:1011 1", selected, "explain entry")
        assert action == repeat and before == full and action["lines"][0]["rva"] == 0x1004
        line = "if (!(mem8[rcx] & 1)" + " && call(+0x1080).eax" * count + ") " + target
        assert action["lines"][0]["text"] == before["lines"][0]["text"].splitlines()[0] == line
        assert after["lines"][0]["rva"] == 0x1009
        assert test["lines"][0]["text"] == (line if count == 1 else "call(+0x1080).eax")


def check_direct_call_selector(exe, tmp):
    # E8 in a MOV immediate, an unreachable E8, an indirect call, a RET,
    # and the direct call we want are all in the same unwind interval.
    body=bytes.fromhex("b8 e8 0a 00 00 00 c0 eb 05 e8 12 00 00 00 ff d0 e8 0b 00 00 00 c3")
    data,entries=program([body,b"\xc3"])
    assert entries==[0x1000,0x1020]
    path=Path(tmp)/"direct-call-selector.exe"
    path.write_bytes(data)
    for mode in ("--session=full","--session"):
        def ask(*rows):
            return call_pages(exe,path,tmp,mode,*rows)
        normal,expected=ask("explain 1000","explain call:1010")
        assert normal==expected and any("1020" in line["text"] for line in normal["lines"]),normal
        rejected=ask(*(f"explain call:{s}" for s in
                       ("1000","1001","1009","100e","1011","1015","1020","call:1010",
                        "1010[0]","1010[*]","1010 12 0 1000","1001 1 1","1009 1 1","off:0","ffffffff")))
        assert all(r.get("error") and not r.get("lines") for r in rejected),rejected
        copied=ask("asm 1010 1","explain call:4112","asm 1010 1","explain call:dec:4112")
        assert "ambiguous" in copied[1]["error"] and copied[3]==expected,copied
        assert ask("explain call:1010 1")[0]["lines"][0]["rva"]==0x1010

    # One guarded statement is rendered as part of its branch. The
    # branch row starts before the CALL, and neither the CMP nor the
    # branch itself is a call site.
    guarded=bytes.fromhex("48 83 ec 28 b8 36 00 00 00 83 b9 14 09 00 00 10 74 05"
                          " e8 09 00 00 00 48 83 c4 28 c3")
    data,entries=program([guarded,b"\xc3"])
    assert entries==[0x1000,0x1020]
    path.write_bytes(data)
    for mode in ("--session=full","--session"):
        selected,following,cmp,jump=call_pages(exe,path,tmp,mode,"explain call:1012 1","next",
                                               "explain call:1009","explain call:1010")
        line=selected["lines"][0]
        assert "if " in line["text"] and "1020" in line["text"] and line["rva"]<0x1012,selected
        assert following["lines"][0]["rva"]>0x1012 and cmp.get("error") and jump.get("error")


    # The 67h prefix changes EIP-based memory addressing. Direct calls
    # and jumps in the same image still need the full 64-bit instruction PC.
    data,entries=program([bytes.fromhex("4883ec28 67e806000000 4883c428 c3"),
                          bytes.fromhex("678b05f9ffffff 6775f6 c3")])
    path.write_bytes(data)
    selected,call,asm,linear=call_pages(exe,path,tmp,"--session",
        "explain caller:1010 1","asm 1004 1","asm 1010 2","asm 1010..101b 3")
    assert selected["call"]==call["lines"][0]
    assert int(selected["call"]["text"].split()[1],16)==0x140001010,selected
    for page in (asm,linear):
        load,jump=page["lines"][:2]
        assert int(load["text"].split("[")[1].split("]")[0],16)==0x40001010,load
        assert int(jump["text"].split()[1],16)==0x140001010,jump


def check_compound_call_selection(exe, tmp):
    # A condition may contain two calls of the same function with
    # different arguments. Both appear on the very first display row.
    path=Path(tmp)/"compound-arguments.exe"
    for jump,test,width in (("74","84c0","al"),("75","85c0","eax")):
        code=bytes.fromhex(f"4883ec28 85d2 {jump}25 b9 0b000000 e8 2e000000 {test} {jump}17 "
                           f"b9 2a000000 e8 20000000 {test} {jump}09 b8 07000000 eb02 31c0 4883c428 c3")
        data,entries=program([code,bytes.fromhex("8bc1 c3")])
        assert entries==[0x1000,0x1040]
        path.write_bytes(data)
        for mode in ("--session=full","--session"):
            full,refs,b,tail,a,again,ordinary,second=call_pages(exe,path,tmp,mode,
                "explain entry","xref call:1040 2","explain call:@2 1","next",
                "explain call:100d 1","next","explain entry","explain call:101b")
            assert [r["rva"] for r in refs["lines"]]==[0x100d,0x101b],refs
            assert full==ordinary==second and full["lines"][0]["text"].count("sub_1040(")==2,full
            assert a["lines"]==[{"rva":0x100d,"text":f"sub_1040(11).{width}"}],a
            assert b["lines"]==[{"rva":0x101b,"text":f"sub_1040(42).{width}"}],b
            assert a["next_skip"]==b["next_skip"]==1 and tail==again and tail["lines"],tail
            first,second,after=call_pages(exe,path,tmp,mode,
                "explain caller:1040 1","explain caller:1040,2 1","next")
            for selected,expected,pc in ((first,a,0x100d),(second,b,0x101b)):
                assert selected.pop("call")["rva"]==pc
                assert selected.pop("coverage")==refs["coverage"] and selected==expected,selected
            assert after==tail,after


def check_revisited_callers(exe, tmp):
    # Revisit one body after its active slot was reused, then many bodies
    # after recycling older plans. Every location carries a different value.
    path = Path(tmp)/"callers.exe"
    bodies = [bytes.fromhex("8d0411 c3")]
    for i in range(564):
        start = 0x1010+32*i
        before = bytes.fromhex("4883ec28 ba")+struct.pack("<I", i+1)+bytes.fromhex("4889d9")
        call = b"\xe8"+struct.pack("<i", 0x1000-(start+len(before)+5))
        after = bytes.fromhex("85c0 7505 b801000000 4883c428 c3")
        assert len(before+call+after) == 31
        bodies.append(before+call+after)
    data, starts = program(bodies)
    path.write_bytes(data)
    entries = starts[1:]
    calls = [f"explain call:rva:{start+12:x} 1" for start in entries]
    def page(i):
        start = entries[i]
        return [calls[i], "next", f"explain detail=full {start:x} 12", f"asm func:{start:x} 16",
                f"explain {start:x} 12", f"origin {start+12:x},rdx", calls[i]]

    for mode in ("--session=full", "--session"):
        cold = call_pages(exe, path, tmp, mode, *page(11))
        assert all("error" not in row for row in cold) and cold[0] == cold[-1], cold
        prefix = calls[:12]+[calls[0]]+calls[12:36]
        first = call_pages(exe, path, tmp, mode, *prefix, *page(11), *calls,
                           *reversed(calls), *page(11))
        n, k = len(prefix), len(cold)
        assert first[n:n+k] == cold and first[-k:] == cold, (cold, first[n:n+k], first[-k:])
        fwd = first[n+k:n+k+len(calls)]
        back = first[n+k+len(calls):-k]
        assert fwd == back[::-1] and all("error" not in x for x in fwd)
        assert len({r["lines"][0]["rva"] for r in fwd}) == len(calls)


def check_cold_call_pages(exe, tmp):
    # Split Win64 range. The ordinary entry returns immediately. Only
    # branches from the hot range can establish the remaining boundaries.
    path=Path(tmp)/"split-calls.exe"
    simple="c3 cc cc cc b9 29000000 85 d2 74 05 e8 0e000000 83 c0 01 c3"
    joined="c3 cc cc cc b9 29000000 eb05 b9 2b000000 e8 0b000000 83 c0 01 c3"

    def prepare(hot,cold=simple):
        data,entries=program([bytes.fromhex(s) for s in (hot,cold,"8b c1 c3")])
        raw=len(data)-12*len(entries)
        rva,size=struct.unpack_from("<II",data,0x98+136)
        for i in range(len(entries)):
            struct.pack_into("<I",data,raw+12*i+8,rva+size)
        struct.pack_into("<III",data,0x98+240+48,size+4,rva,size+4)
        data+=bytes.fromhex("01 00 00 00")
        path.write_bytes(data)

    def sessions(*commands):
        for mode in ("--session=full","--session"):
            yield call_pages(exe,path,tmp,mode,*commands)

    # Two sources to one root still give one body and a repeatable next
    # page. A direct query by itself must not initiate a global scan.
    prepare("74 12 eb 10")
    for before,refs,call,after,src,guards,again in sessions(
            "explain call:101d 1","xref call:rva:1030 1","explain call:@1 1","next",
            "origin 101d,rcx","guards 101d","explain call:101d 1"):
        assert before.get("error") and refs["lines"][0]["rva"]==0x101d
        assert call==again and call["limited"] and "1030" in call["lines"][0]["text"],call
        assert after["lines"][0]["rva"]==0x1022,after
        assert src["lines"]==[{"rva":0x1014,"text":"mov ecx, 0x29"}],src
        assert [r["rva"] for r in guards["lines"]]==[0x101b],guards

    # Two independent inputs to one call must not select an arbitrary value.
    prepare("74 19 eb 10",joined)
    for refs,call,src in sessions("xref call:rva:1030 1","explain call:@1 1","origin 1020,rcx"):
        assert call["lines"]==[{"rva":0x1020,"text":"call +0x1030"}] and not call["limited"],call
        assert {r["rva"] for r in src["lines"]}=={0x1014,0x101b},src

    # An edge that bypasses the definition is not an implicit assignment.
    prepare("74 1b eb 10")
    for refs,call,src in sessions("xref call:rva:1030 1","explain call:@1 1","origin 101d,rcx"):
        assert call["lines"]==[{"rva":0x101d,"text":"call +0x1030"}],call
        assert src["lines"] and "additional sources unresolved" in src["scope"],src

    # LEA, an external CALL, conflicting roots, and a jump into a MOV
    # immediate containing a plausible E8 may not promote a cold body.
    for hot,cold,at in (("48 8d 0d 0d000000 c3",simple,"101d"),
                        ("e8 0f000000 c3",simple,"101d"),
                        ("74 14 eb 10",simple,"101d"),
                        ("eb 10","48 b8 e8 09000000 00 00 00 c3","1012")):
        prepare(hot,cold)
        for refs,call in sessions("xref rva:1014","explain call:"+at):
            assert call.get("error") and not call.get("lines"),call


def check_explain_direct_call_page(exe, tmp):
    from test_native_elf_split import framed, jump

    entry, leaf = 0x1000, 0x10d0
    def setup(value):
        return b"\xbf" + struct.pack("<I",value)
    def call_after(prefix):
        return prefix + jump(b"\xe8",entry+len(prefix),leaf)
    def updates(start, stop, slot):
        return b"".join(bytes((0x83,0xc0,i,0x89,0x44,0x24,slot))
                        for i in range(start,stop))

    # Both calls have one real input and the same target. The distinct
    # physical sites belong to different ordinary pages.
    first = call_after(bytes.fromhex("48 83 ec 48")+setup(11))
    middle = bytes.fromhex("f3 0f 10 44 24 04")+updates(1,10,8)
    body = call_after(first+middle+setup(41))+updates(10,21,12)+bytes.fromhex("48 83 c4 48 c3")
    other = 0x10e0
    other_prefix = bytes.fromhex("48 83 ec 08") + setup(73)
    other_body = other_prefix + jump(b"\xe8", other+len(other_prefix), leaf) + bytes.fromhex("48 83 c4 08 c3")
    data = framed([(entry,body,""), (leaf,bytes.fromhex("8d 47 05 c3"),""), (other,other_body,"")])
    struct.pack_into("<QQ",data,64+56+32,0x100,0x100)
    path = Path(tmp) / "direct-call-pages.elf"
    path.write_bytes(data)

    def ask(mode,*commands):
        return call_pages(exe, path, tmp, mode, *commands)

    for mode in ("--session=full","--session"):
        baseline,second,continuation,fragment=ask(mode,"explain 1000","next","next","explain 1000 12 0 1058")
        assert "sub_10d0(11)" in baseline["lines"][0]["text"],baseline
        assert "sub_10d0(41)" in second["lines"][0]["text"] and second["next_skip"]==24,second
        assert "fragment" in fragment["scope"],fragment
        qa=ask(mode,"calls direct:1000","explain @2","next","calls direct:1000","explain @1",
               "calls direct:1000 1","next","explain @1",
               "calls direct:1000","asm @2 1","explain @1",
               "calls direct:1000","explain @3","explain @2",
               "calls direct:1000","explain @2 12",
               "calls direct:1000","explain 1000 12 0 @2","explain 1058")
        assert [(r["rva"],r["text"]) for r in qa[0]["lines"]]==[(0x1009,"+0x10d0"),(0x1058,"+0x10d0")],qa
        assert qa[1]==qa[7]==second and qa[2]==continuation,qa
        assert ask(mode,"explain call:1058","next")==[second,continuation]
        assert qa[4]==qa[10]==qa[13]==qa[15]==qa[18]==baseline,qa
        assert qa[9]["lines"][0]["rva"]==0x1058 and qa[9]["lines"][0]["text"].startswith("call "),qa
        assert "outside" in qa[12]["error"] and qa[17]==fragment,qa
        other_page, = ask(mode,"explain 10e0")
        assert "73" in other_page["lines"][0]["text"], other_page
        backlinks=ask(mode,"xref call:10d0","explain @2","next",
                      "xref call:10d0","explain @3",
                      "xref call:10d0 1","next","explain @1",
                      "xref 10d0","explain @2",
                      "xref call:10d0","explain @4","explain @2",
                      "xref call:10d0","asm @2 1","explain @1",
                      "xref call:10d0","explain @2 12")
        assert [row["rva"] for row in backlinks[0]["lines"]]==[0x1009,0x1058,0x10e9],backlinks
        assert backlinks[1]==backlinks[7]==second and backlinks[2]==continuation,backlinks
        assert backlinks[4]==other_page,backlinks
        assert backlinks[9]==backlinks[12]==backlinks[15]==backlinks[17]==baseline,backlinks
        assert "outside" in backlinks[11]["error"],backlinks



def check_focused_prior_copies(exe, tmp):
    from test_native_elf_split import framed, jump

    def ask(path, mode, site):
        commands=("explain 1000","next","calls direct:1000","explain @1",
                  "calls direct:1000","explain @1","calls direct:1000","explain @2",
                  f"explain 1000 12 0 {site:x}")
        result=subprocess.run([exe,path,mode,"--json=v1","--gpu=off"],
                              input=("\n".join(commands)+"\n").encode(),
                              env=dict(os.environ,DFA_CACHE=str(Path(tmp)/"focused-copy-cache")),
                              capture_output=True,check=True,timeout=20)
        assert not result.stderr,result.stderr
        rows=[json.loads(line) for line in result.stdout.splitlines()]
        assert len(rows)==len(commands),rows
        prev=None
        for row in rows:
            if row.pop("scope_ref",None)=="prev":
                row["scope"]=prev
            prev=row.get("scope")
        return rows

    entry,leaf=0x1000,0x10d0
    cases=(("gap",2,4,b"",True), ("gap-three",3,4,b"",True),
           ("first-page",1,4,b"",False), ("one-prior",2,5,b"",False),
           ("overwritten",2,4,bytes.fromhex("6689df"),False),
           ("alternate",2,3,b"",False))
    for name,nops,repeats,overwrite,positive in cases:
        prefix=bytes.fromhex("4883ec48")+b"".join(
            bytes((0x83,0xc0,i,0x89,0x44,0x24,8)) for i in range(1,repeats+1))
        if name=="alternate":
            prefix+=bytes.fromhex("85d27404")  # JZ skips both copies.
        edi,esi=entry+len(prefix),entry+len(prefix)+2
        prefix+=bytes.fromhex("89cf89d6")+overwrite+b"\x90"*nops
        site=entry+len(prefix)
        body=prefix+jump(b"\xe8",site,leaf)+bytes.fromhex("4883c448c3")
        # Both low32 inputs are read before a non-returning path. The
        # physical layout is partial, not an ordered signature.
        data=framed([(entry,body,""),(leaf,bytes.fromhex("01f789f8ebfe"),"")])
        struct.pack_into("<QQ",data,64+56+32,0x100,0x100)
        path=Path(tmp)/f"focused-copies-{name}.elf"
        path.write_bytes(data)
        suffix=f" [prior edi=ecx@+0x{edi:x},esi=edx@+0x{esi:x}]"
        for mode in ("--session=full","--session"):
            old_first,old_next,listing,focused,relisted,again,_,bad,fragment=ask(path,mode,site)
            assert listing==relisted and listing["lines"][0]["rva"]==site,listing
            assert focused==again,(name,mode,focused,again)
            assert "outside" in bad.get("error",""),bad
            for reply in (old_first,old_next,listing,fragment):
                assert all(" [prior " not in x["text"] for x in reply.get("lines",[])),reply
            if not positive:
                assert all(" [prior " not in x["text"] for x in focused["lines"]),focused
                continue
            prior="\n".join(x["text"] for x in old_first["lines"])
            assert "edi=ecx" in prior and "esi=edx" in prior,old_first
            assert sum(x["text"].count(suffix) for x in focused["lines"])==1,(name,mode,focused)
            for row in focused["lines"]:
                row["text"]=row["text"].replace(suffix,"")
            assert focused==old_next,(name,mode,focused,old_next)


def check_explain_projected_e8_page(exe, tmp):
    from test_native_elf_split import framed, jump

    entry,leaf=0x1000,0x10f0
    def call(prefix,value):
        prefix+=b"\xbf"+struct.pack("<I",value)
        return prefix+jump(b"\xe8",entry+len(prefix),leaf)

    def updates(first,last,slot):
        return b"".join(bytes((0x83,0xc0,n,0x89,0x44,0x24,slot))
                        for n in range(first,last))

    # Keep both physical call sites, their independent known values, and
    # a later EAX copy. The f32 load keeps the ordinary mixed-body route.
    copy=bytes.fromhex("89c1 31c0 894c2404")
    first=call(bytes.fromhex("4883ec48"),11)+copy
    second=call(first+bytes.fromhex("f3 0f 10 44 24 04")+updates(1,15,8),41)+copy
    raw=framed([(entry,second+updates(15,26,12)+bytes.fromhex("4883c448 c3"),""),
                (leaf,bytes.fromhex("8d4705 c3"),"")])
    struct.pack_into("<QQ",raw,64+56+32,0x100,0x100)
    path=Path(tmp)/"projected-direct-call-pages.elf"
    path.write_bytes(raw)

    def ask(mode,*queries):
        r=subprocess.run([exe,path,mode,"--json=v1","--gpu=off"],
                         input=("\n".join(queries)+"\n").encode(),
                         capture_output=True,check=True,timeout=20)
        assert not r.stderr,r.stderr
        rows=[json.loads(line) for line in r.stdout.splitlines()]
        assert len(rows)==len(queries),r.stdout
        scope=None
        for row in rows:
            if row.pop("scope_ref",None)=="prev":
                assert scope is not None,row
                row["scope"]=scope
            scope=row.get("scope")
        return rows

    for mode in ("--session=full","--session"):
        home,middle,third,next_page=ask(mode,"explain 1000","next","next","next")
        assert "ecx=sub_10f0(11).eax" in home["lines"][0]["text"],home
        assert "ecx=sub_10f0(41).eax" in third["lines"][0]["text"],third
        assert third["next_skip"]==36,third
        listed,focused,then,latest,head=ask(mode,"calls direct:1000","explain @2","next",
                                           "calls direct:1000","explain @1")
        assert [(r["rva"],r["text"]) for r in listed["lines"]]==[(0x1009,"+0x10f0"),(0x1083,"+0x10f0")],listed
        assert listed==latest and head==home
        assert focused==third and then==next_page,(mode,focused,third,then,next_page)
        assert ask(mode,"explain call:1083","next")==[third,next_page]
        stale=ask(mode,"calls direct:1000","asm @2 1","explain @1")
        assert stale[1]["lines"][0]["rva"]==0x1083 and stale[2]==home,stale
        assert ask(mode,"calls direct:1000","explain @2 12")[1]==home
        fragment=ask(mode,"explain 1000 12 0 1083")[0]
        assert "fragment" in fragment["scope"],fragment
        assert ask(mode,"calls direct:1000","explain 1000 12 0 @2")[1]==fragment
        assert ask(mode,"explain 1000","next")[1]==middle

    # With a later loop, a cycle outline reduces only the entry preview.
    # The selected CALL must still land on an ordinary continuation page.
    loop=bytes.fromhex("85 c9 74 06 01 d0 ff c9 75 fa")
    raw=framed([(entry,second+updates(15,26,12)+loop+bytes.fromhex("4883c448 c3"),""),
                (leaf,bytes.fromhex("8d4705 c3"),"")])
    struct.pack_into("<QQ",raw,64+56+32,0x100,0x100)
    path=Path(tmp)/"projected-direct-call-cycle-pages.elf"
    path.write_bytes(raw)
    for mode in ("--session=full","--session"):
        home,*pages=ask(mode,"explain 1000",*["next"]*5)
        assert home["outline_rows"]==1 and home["next_skip"]==11,home
        page_idx=next(i for i,p in enumerate(pages) if any(
            "ecx=sub_10f0(41).eax" in row["text"] for row in p["lines"]))
        listed,focused,after,relisted,head=ask(mode,"calls direct:1000","explain @2","next",
                                               "calls direct:1000","explain @1")
        assert listed==relisted and head==home
        assert [r["rva"] for r in listed["lines"]]==[0x1009,0x1083],listed
        assert focused==pages[page_idx] and after==pages[page_idx+1],(mode,focused,after)
        assert ask(mode,"explain call:1083","next")==[focused,after]
        assert ask(mode,"calls direct:1000","asm @2 1")[1]["lines"][0]["rva"]==0x1083


def check_pe_coverage(exe, tmp):
    path = Path(tmp) / "sections.exe"
    sh = 0x98 + 240

    def batch(*queries):
        replies = subprocess.check_output([exe, path, "--json=v1", "--session"],
                                          env=dict(os.environ, DFA_CACHE=str(Path(tmp) / "coverage-cache")),
                                          input=("\n".join(queries) + "\n").encode())
        result = list(map(json.loads, replies.splitlines()))
        assert len(result) == len(queries), result
        return result

    def header():
        return json.loads(subprocess.check_output([exe, path, "--header", "--json=v1"]))

    for size, pointer, reason in ((0, 0x200, "raw_size=0"), (0, 0, "raw_size=0"),
                                  (0x100, 0, "raw_offset=0"), (0x100, 0x700, "truncated section")):
        data = image()
        struct.pack_into("<II", data, sh + 16, size, pointer)
        path.write_bytes(data)
        assert header()["unbacked_code"] == [dict(section=".text", rva=4096, bytes=256, reason=reason)]
        rows = batch("explain detail=full entry", "asm 1001", "asm section:.text", "asm 1004",
                     "bytes va:140001000", "search region=.text MZ", "calls 1000", "explain 1000",
                     "search region=.rdata hello", "bytes off:0 2")
        for item in rows[:-2]:
            assert reason in item.get("error", "") and ".text" in item["error"], item
        assert all("error" not in item for item in rows[-2:]), rows
        err = subprocess.run([exe, path, "--explain=entry", "--detail=full", "--json=v1"], capture_output=True)
        assert err.returncode == 3 and reason in json.loads(err.stderr)["error"]["message"], err

    data = image()
    struct.pack_into("<I", data, sh+16, 0x80)
    path.write_bytes(data)
    assert header()["unbacked_code"][0]["rva"] == 0x1080
    ok, blank, gap, fragment, code, mixed = batch(
        "calls entry", "bytes 107f 1", "bytes 1080", "explain entry 1 0 1080",
        "explain detail=full entry 1 0 va:140001080", "asm func:entry,rva:1080")
    assert "lines" in ok and "error" not in blank and "virtual tail" in gap["error"], (ok, blank, gap)
    first, second = mixed["functions"]
    assert first["answer"]["lines"] and second["answer"] == fragment == code == gap, mixed

    # Only the first two bytes of the CALL are in the file.
    struct.pack_into("<II", data, sh+16, 0x100, len(data)-2)
    data[-2:] = b"\xe8\x1b"
    path.write_bytes(data)
    a, b, c = batch("explain entry", "explain detail=full entry", "asm func:entry")
    assert a == b == c and "+0x1002 .text" in a["error"] and "truncated section" in a["error"], a
    for arg in ("4097", "-2", "0", "", "1.5"):
        p = subprocess.run([exe, path, "--explain=1000", "--detail=full", "--native-limit="+arg], capture_output=True)
        assert p.returncode == 2 and b"1..4096" in p.stderr and b"--asm" in p.stderr, p

    # A virtual-only data target is still a legitimate reference destination.
    data = image()
    struct.pack_into("<II", data, sh+40+16, 0, 0)
    data[0x200:0x208] = bytes.fromhex("488d05 f90f0000 c3")
    path.write_bytes(data)
    assert "unbacked_code" not in header()
    ref, gap = batch("xref 2000", "bytes 2000 1")
    assert any(x["rva"] == 0x1000 for x in ref["lines"]) and "raw_size=0" in gap["error"], (ref, gap)


def main():
    exe = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "native sample.exe"
        path.write_bytes(image())
        cache = Path(tmp) / "索引"
        os.environ["DFA_CACHE"] = str(cache)
        check_pe_coverage(exe, tmp)
        check_xref_cases(exe, tmp, image)
        check_transfer_flags(exe, tmp, program)
        check_transfer_batches(exe, tmp, program)
        check_inline_assembly_scope(exe, tmp)
        check_distinct_direct_calls(exe, tmp)
        check_call_scope(exe, tmp)
        check_direct_call_selector(exe, tmp)
        check_selected_import_pages(exe, tmp)
        check_revisited_callers(exe, tmp)
        check_cold_call_pages(exe, tmp)
        check_compound_call_selection(exe, tmp)
        check_explain_direct_call_page(exe, tmp)
        check_pe_call_pages(exe, tmp)
        check_explain_projected_e8_page(exe, tmp)
        check_focused_prior_copies(exe, tmp)
        check_explain_cases(exe, Path(tmp), program)

        def query(*args):
            proc = subprocess.run([exe, path, *args, "--json=v1"], capture_output=True, timeout=30)
            assert proc.returncode == 0, proc.stderr
            return json.loads(proc.stdout)

        def batch(mode, requests, *args):
            proc = subprocess.run([exe, path, "--json=v1", mode+"=-", *args], input=requests, capture_output=True, timeout=30)
            assert proc.returncode == 0, proc.stderr
            return [json.loads(line) for line in proc.stdout.splitlines()]

        primary=path
        path=Path(tmp)/"slot.exe"
        data=image()
        struct.pack_into("<II",data,0x98+120,0x2000,60)
        data[0x400:0x440]=bytes(64)
        struct.pack_into("<IIIII",data,0x400,0x2060,0,0,0x2080,0x2040)
        struct.pack_into("<Q",data,0x440,0x2090)
        struct.pack_into("<Q",data,0x460,0x2090)
        data[0x480:0x488]=b"Demo.dll"
        data[0x492:0x499]=b"GetTime"
        data[0x200:0x207]=bytes.fromhex("ff 15 3a100000 c3")
        path.write_bytes(data)
        for view in (("--asm=entry",), ("--explain=entry","--detail=full"), ("--asm=func:entry",), ("--explain=entry",)):
            assert any("Demo.dll!GetTime" in x["text"] for x in query(*view)["lines"])
        struct.pack_into("<Q",data,0x460,(1<<63)|17)
        path.write_bytes(data)
        assert "Demo.dll!#17" in query("--asm=entry")["lines"][0]["text"]
        data[0x414:0x428]=data[0x400:0x414]  # Two descriptors claim the same IAT slot.
        path.write_bytes(data)
        assert "Demo.dll" not in query("--asm=entry")["lines"][0]["text"]
        data=image()
        struct.pack_into("<Q",data,0x98+24,0x10000)
        struct.pack_into("<I",data,0x98+56,0x20000)
        path.write_bytes(data)
        target=query("--asm=entry")["lines"][0]["text"].split()[-1]
        assert target.startswith("va:") and query("--asm="+target)==query("--asm=sub_1020")
        assert query("--asm=fn_1020")==query("--asm=image+0x1020")
        struct.pack_into("<I",data,0x98+16,0)
        path.write_bytes(data)
        assert "entry_rva" not in query("--header")
        proc=subprocess.run([exe,path,"--asm=entry"],capture_output=True)
        assert proc.returncode and b"no entry point" in proc.stderr
        missing, present = query("--asm=func:entry,1000")["functions"]
        assert "no entry point" in missing["answer"]["error"] and present["answer"]["lines"]
        path=primary
        header = query("--header")
        assert header["format"]=="PE" and header["entry_rva"]==0x1000
        report = subprocess.check_output([exe, path, "--json=v1"])
        assert len(report.splitlines()) == 1 and json.loads(report) == query()
        session = subprocess.run([exe,path, "--json=v1","--session=full"],check=True,capture_output=True,
            input=b"asm entry 1\nasm 0x1005 1\nexplain 1020\nwrong entry\nasm func:1020 1 1\nexplain detail=full 1020 2 1\n")
        rows = [json.loads(line) for line in session.stdout.splitlines()]
        assert rows[0].pop("next_address")=="0x1005"
        assert rows[0]==query("--asm=entry","--native-limit=1")
        rows[1].pop("next_address",None)
        assert rows[1]==query("--asm=1005","--native-limit=1") and "error" in rows[3]
        # JSONL must remain valid after a typo at the UTF-8 preview boundary.
        words = ("a"*47+"é", "b"*46+"界", "c"*45+"🙂", "d"*46+"éz", "e"*49)
        clipped = ("a"*47, "b"*46, "c"*45, "d"*46+"é", "e"*48)
        for mode in ("--session=full", "--session"):
            commands = "\n".join((*words, "asm entry 1", "")).encode("utf-8")
            reply = subprocess.run([exe,path, "--json=v1",mode], input=commands,
                                   capture_output=True,check=True)
            decoded = [json.loads(line) for line in reply.stdout.decode("utf-8").splitlines()]
            assert decoded[:-1] == [{"error":"unknown session command: "+w} for w in clipped]
            assert decoded[-1]["lines"][0]["rva"] == 0x1000
        assert rows[2]==query("--explain=1020")
        assert rows[4]==query("--asm=func:1020","--native-limit=1","--native-skip=1")
        assert rows[5]==query("--explain=1020", "--detail=full","--native-limit=2","--native-skip=1")
        assert query("--asm=+0x1020")==query("--asm=0x140001020")==query("--asm=1020")
        compact = subprocess.run([exe,path, "--json=v1","--session"],check=True,capture_output=True,
                                 input=b"xref 1030\nxref 1030\nasm func:entry,1020 1\nxref 1030\n"
                                       b"search MZ\nxref 1030\nwrong entry\nxref 1030\nbytes entry 1\n"
                                       b"xref 1030\nxref 1030 &\nwait\nxref 1030\n")
        scopes=[json.loads(line) for line in compact.stdout.splitlines()]
        assert scopes[0]["scope"] and scopes[1]["scope_ref"]=="prev" and "scope" not in scopes[1]
        assert len(scopes)==13 and "functions" in scopes[2] and "hits" in scopes[4]
        assert "error" in scopes[6] and "bytes" in scopes[8] and scopes[10]=={"pending":"xref"}
        assert all(scopes[i]==scopes[0] for i in (3,5,7,9,11)) and scopes[12]==scopes[1]
        result = query("--asm=entry")
        assert [r["rva"] for r in result["lines"]] == [0x1000, 0x1005, 0x100c], result
        assert result["lines"][0]["text"].startswith("call")
        assert query("--asm=off:200") == result == query("--asm=va:140001000")
        raw = primary.read_bytes()[0x200:0x208]
        for mode in ("--session=full", "--session"):
            commands = (b"bytes str:0x200..str:0x208 4\nnext\n"
                        b"bytes wstr:0x200..wstr:0x208 8\n"
                        b"bytes str:0x200..off:0x208 8\n"
                        b"bytes str:0x200..rva:0x208 8\n"
                        b"bytes wstr:0x208..wstr:0x200 8\n")
            reply = subprocess.run([exe,path, "--json=v1",mode],input=commands,capture_output=True,check=True)
            pages = [json.loads(line) for line in reply.stdout.splitlines()]
            assert pages[0] == {"bytes":raw[:4].hex(" "), "next_address":"off:0x204..off:0x208"}
            assert pages[1] == {"bytes":raw[4:].hex(" ")}
            assert pages[2] == pages[3] == {"bytes":raw.hex(" ")}
            assert pages[4] == pages[5] == {"error":"invalid byte range; END is exclusive"}
        assert query("--asm=entry", "--native-limit=1")["next_rva"] == 0x1005
        calls = query("--xref=1020")
        assert calls["lines"] == [{"rva": 0x1000, "text": "call"}], calls
        assert query("--xref=off:400")["lines"] == [{"rva": 0x1005, "text": "address"}]
        assert query("--xref=1020") == calls  # cached decode
        idx, = cache.glob("dfa-xrefs-v1/*.qix")
        assert idx.stat().st_size < 128
        assert query("--xref=dec:4128") == calls
        # This tiny index uses the original varint rows.
        for signature in (b"ARXREF05", b"ARXREF06", b"ARXREF07"):
            idx.write_bytes(signature + idx.read_bytes()[8:])
            stamp = idx.stat().st_mtime_ns
            assert query("--xref=1020") == calls and idx.stat().st_mtime_ns == stamp
        idx.write_bytes(b"ARXREF03" + bytes(120))  # Older encoding at the current cache path.
        assert query("--xref=1020") == calls and idx.read_bytes().startswith(b"ARXREF08")
        assert query("--xref=1030")["lines"] == []
        answers = batch("--asm", b"entry\r\ninvalid\n"+b"1"*500+b"\nentry\x00bad\n\n1020", "--native-limit=1")
        assert answers[0] == query("--asm=entry", "--native-limit=1")
        assert all("error" in row for row in answers[1:5]), answers
        assert answers[5] == query("--asm=1020", "--native-limit=1")
        assert batch("--asm", b"") == []
        assert batch("--xref", b"1020\noff:400\n") == [calls, query("--xref=off:400")]
        assert batch("--origin", b"1047,edx\n","--from=1040") == [query("--origin=1047,edx","--from=1040")]
        assert batch("--explain", b"1020\n1020", "--detail=full","--native-limit=1","--native-skip=1") == [
            query("--explain=1020", "--detail=full","--native-limit=1","--native-skip=1")]*2
        branch = query("--branch=1049", "--from=1040")
        assert [x["rva"] for x in branch["lines"]] == [0x1049, 0x1047], branch
        assert "SF = 1" in branch["lines"][0]["text"]
        # Only carry the source across instructions that preserve this jump's flags.
        branch_input = path.with_name("flag-provenance.exe")
        for intervening, jump, writer in [("b800000000", "74", 0x1000), ("8d4101", "75", 0x1000),
                                          ("ffc0", "72", 0x1000), ("ffc0", "76", (0x1000, 0x1002)),
                                          ("31c0", "74", 0x1002), ("48c1e907","75",0x1002),
                                          ("48c1e940","75",0x1000), ("48d3e9","75",None),
                                          ("0f05", "74", None), ("e800000000", "75", None)]:
            prefix = bytes.fromhex("39d1" + intervening)
            instructions = prefix + bytes.fromhex(jump + "00c3")
            data = image()
            data[0x200:0x200+len(instructions)] = instructions
            branch_input.write_bytes(data)
            location = 0x1000 + len(prefix)
            raw = subprocess.check_output([exe, branch_input, f"--branch={location:x}", "--from=1000", "--json=v1"])
            lines = json.loads(raw)["lines"]
            sources = writer if isinstance(writer, tuple) else (writer,) if writer else ()
            assert [line["rva"] for line in lines] == [location, *sources], lines
            if isinstance(writer, tuple):
                assert lines[1]["text"].startswith("CF: cmp") and lines[2]["text"].startswith("ZF: inc"), lines
        origin = query("--origin=1047,edx", "--from=1040")
        assert [x["rva"] for x in origin["lines"]] == [0x1045,0x1040], origin
        jump = query("--explain=1030")
        assert len(jump["lines"]) == 1 and jump["lines"][0]["text"].startswith("jmp"), jump
        pseudo = query("--explain=1020", "--detail=full")
        assert "return" in pseudo["lines"][0]["text"] and "+ 7" in pseudo["lines"][0]["text"], pseudo
        assert "arg1" in pseudo["lines"][0]["text"], pseudo
        first = query("--explain=1020", "--detail=full", "--native-limit=1")
        assert first["next_skip"] == 1
        second = query("--explain=1020", "--detail=full", "--native-skip=1")
        assert first["lines"][0]["text"] + "\n" + second["lines"][0]["text"] == pseudo["lines"][0]["text"]
        assert query("--explain=1020", "--detail=full", "--native-skip=4096")["lines"] == []
        assert subprocess.run([exe, path, "--ghidra=1020"], capture_output=True).returncode == 2
        for arg in ("--asm=off:400", "--asm=garbage", "--asm=off:ffff"):
            assert subprocess.run([exe, path, arg], capture_output=True).returncode != 0
        def function(name, machine_code):
            nonlocal path
            data = image()
            body = bytes.fromhex(machine_code)
            data[0x200:0x200+len(body)] = body
            path = Path(tmp) / (name+".exe")
            path.write_bytes(data)
            answer = query("--explain=entry", "--detail=full")
            return "\n".join(line["text"] for line in answer["lines"])

        # Known Win64 leaf functions. All fixtures are parsed as data.
        signed = function("signed", "39 d1 7d 03 89 c8 c3 89 d0 c3")
        assert "return u32(min(i32(arg1), i32(arg2)));" in signed, signed
        cmov = function("cmov", "89 c8 39 d1 0f 4f c2 c3")
        assert "return u32(min(i32(arg1), i32(arg2)));" in cmov, cmov
        maximum=function("maximum","89 c8 39 d1 0f 46 c2 c3")
        assert "return max(u32(arg1), u32(arg2));" in maximum,maximum
        assert "return max(u32(arg1), u32(arg2))" in str(query("--explain=entry")["lines"])
        wide=function("wide-min","48 89 c8 48 39 d1 48 0f 47 c2 c3")
        assert "return min(u64(arg1), u64(arg2));" in wide,wide
        replaced=function("replaced","89 c8 39 d1 ba 01 00 00 00 0f 47 c2 c3")
        assert " ? 1 : u32(arg1)" in replaced and "min(" not in replaced
        equal=function("equality","89 c8 39 d1 0f 44 c2 c3")
        assert " == " in equal and "min(" not in equal and "max(" not in equal
        fallback=function("sum-or-default","8d 04 11 85 c0 ba 17 00 00 00 0f 44 c2 c3")
        assert "return (u32(arg1 + arg2) ?: 23);" in fallback,fallback
        wrapping=function("add-or-default","89 c8 83 c0 01 0f 44 c2 c3")
        assert "return (u32(arg1 + 1) ?: u32(arg2));" in wrapping,wrapping
        carry=function("add-carry","89 c8 83 c0 01 0f 42 c2 c3")
        assert "return (u32(arg1 + 1) < u32(arg1) ? u32(arg2) : u32(arg1 + 1));" in carry,carry
        masked=function("test-mask","8d 04 11 85 c8 ba 17 00 00 00 0f 44 c2 c3")
        assert " ? " in masked and " ?: " not in masked,masked
        partial_test=function("low-test","48 8d 04 11 85 c0 ba 17 00 00 00 48 0f 44 c2 c3")
        assert " ? " in partial_test and " ?: " not in partial_test,partial_test
        setcc = function("set", "31 c0 39 d1 0f 92 c0 c3")
        assert "return (u32(arg1) < u32(arg2));" in setcc, setcc
        load = function("load", "8b 01 83 c0 07 c3")
        assert "return u32(mem32[arg1] + 7);" in load, load
        quantity=function("quantity","0f b7 41 06 83 c0 05 c3")
        assert "return mem16[arg1 + 6] + 5;" in quantity,quantity
        clamped=function("clamped-record","0f b7 41 06 83 c0 0b 39 d0 0f 47 c2 c3")
        assert "return min(mem16[arg1 + 6] + 11, u32(arg2));" in clamped,clamped
        bucket=function("bucket","0f b7 41 06 83 e0 07 8d 44 40 05 c3")
        assert "return (mem16[arg1 + 6] & 7) * 3 + 5;" in bucket,bucket
        lazy=function("unconditional-load","0f b7 41 06 85 d2 41 0f 44 c0 c3")
        assert lazy=="v1 = mem16[arg1 + 6];\nreturn (u32(arg2) == 0 ? u32(arg3) : v1);",lazy
        raw=query("--asm=func:entry")["lines"]
        assert raw[0]=={"rva":0x1000,"text":"movzx eax, word ptr [rcx+0x06]"} and raw[2]["text"]=="cmovz eax, r8d"
        address32=function("address-size","67 0f b7 41 06 83 c0 05 c3")
        assert "mem16[u32(" in address32,address32
        # Unsigned shifts use the written register width, even if an earlier
        # LEA widened the input. Constants use x86's masked shift count.
        shifts = function("length-bound", "89 c8 89 ca c1 e8 2c c1 ea 0e 8d 44 01 0d c1 e9 19 01 d0 01 c8 c3")
        expr = ast.parse(shifts.split("return ",1)[1].split(";",1)[0],mode="eval").body
        for arg in (0,1,0xffffffff,0x80000000,0x12345678abcdef01):
            n = arg & 0xffffffff
            assert eval_u32(expr,arg)==(n+(n>>12)+(n>>14)+(n>>25)+13)&0xffffffff
        widened = function("widen-before-shift", "89 c8 83 c0 01 48 c1 e8 01 c3")
        expr = ast.parse(widened.split("return ",1)[1].split(";",1)[0],mode="eval").body
        for arg in (0xffffffff,0x80000000,0x12345678abcdef01):
            assert eval_u32(expr,arg)==((arg+1)&0xffffffff)>>1
        dropped = function("preserve-read", "8b 01 31 c0 c3")
        assert "mem32[rcx]" in dropped and "return 0" not in dropped, dropped
        doubled = function("single-read", "8b 01 01 c0 c3")
        assert doubled.count("mem32[") == 1 and "v1 = mem32[arg1];\nreturn u32(v1 + v1);" in doubled,doubled
        store = function("store", "89 11 c3")
        assert "mem32[arg1] = u32(arg2);" in store, store
        assert query("--asm=func:entry")["lines"] == [
            {"rva": 0x1000, "text": "mov [rcx], edx"}, {"rva": 0x1002, "text": "ret"}]
        tls = function("seg", "65 48 8b 04 25 60 00 00 00 c3")
        assert "gs.base" in tls, tls
        loop = function("loop", "01 c8 ff ca 75 fa c3")
        assert "do {" in loop and "} while (edx != 0);" in loop and "edx--;" in loop, loop
        assert query("--asm=func:entry")["lines"][1] == {"rva": 0x1002, "text": "dec edx"}
        cleared = function("zero-xmm", "66 0f ef c0 c3")
        assert "xmm0 = 0;" in cleared and "asm {" not in cleared, cleared
        low = function("low-xmm", "66 48 0f 6e c1 66 48 0f 7e 02 f3 0f 7e ca c3")
        assert "xmm0 = {rcx,0};\nmem64[rdx] = xmm0.lo64;\nxmm1 = {xmm2.lo64,0};" in low, low
        brief = query("--explain=entry")
        if brief["scope"].startswith("assembly"):
            assert "movq xmm1, xmm2" in brief["lines"][0]["text"], brief
        else:
            assert "xmm0={rcx,0}\n[rdx]=xmm0.lo64\nxmm1={xmm2.lo64,0}" in brief["lines"][0]["text"], brief
        simd = function("simd", "66 0f ef c1 c3")
        assert "asm { pxor xmm0, xmm1 }" in simd, simd
        assert query("--explain=entry")["scope"].startswith("assembly")
        joined = query("--asm=func:entry")
        assert [row["rva"] for row in joined["lines"]] == [0x1000, 0x1004]
        assert joined["lines"][1]["text"] == "ret"
        part=query("--asm=func:entry","--native-limit=1")
        rest=query("--asm=func:entry","--native-skip=1")
        assert part["next_skip"]==1 and rest["lines"]==[{"rva":0x1004,"text":"ret"}]
        flag = function("live-carry", "01 d0 11 c8 c3")
        assert "asm { add eax, edx }" in flag and "asm { adc eax, ecx }" in flag, flag
        indirect = function("indirect", "ff e0")
        assert "jump_to(rax)" in indirect and "partial:" in query("--explain=entry")["scope"]
        intr = function("interrupt", "cd 2e b8 07 00 00 00 c3")
        assert "eax = 7;" in intr and "interrupt transfer" in query("--asm=func:entry")["scope"]
        overlap = function("overlap", "75 01 b8 00 00 00 00 c3")
        assert "overlapping instruction streams" in query("--explain=entry", "--detail=full")["scope"], overlap
        # Compare the lifted expression to the input program's known arithmetic
        # on boundary values. Neither the target nor arbitrary text is executed.
        rng = random.Random(301)
        for n in range(12):
            operations = [(rng.choice(("add","sub","xor","imul")), rng.randrange(1, 100)) for _ in range(4)]
            body = bytearray.fromhex("89 c8")
            enc = {"add":"83 c0","sub":"83 e8","xor":"83 f0","imul":"6b c0"}
            for m, k in operations:
                body.extend(bytes.fromhex(enc[m])+bytes([k]))
            returned = function(f"math-{n}",(body+b"\xc3").hex()).split("return ",1)[1].split(";",1)[0]
            expr = ast.parse(returned,mode="eval").body
            for arg in (0,7,0x7fffffff,0x80000000,0xffffffff,0x12345678abcdef01):
                expected = arg
                for m, k in operations:
                    expected = {"add":operator.add,"sub":operator.sub,"xor":operator.xor,"imul":operator.mul}[m](expected,k) & 0xffffffff
                assert eval_u32(expr,arg) == expected, (operations,returned,arg)
        large = image() + bytearray(8192)
        struct.pack_into("<H",large,0x86,1)
        for field in (8,16):
            struct.pack_into("<I",large,0x98+240+field,8192)
        struct.pack_into("<I",large,0x98+56,0x4000)
        large[0x200:0x200+5001] = b"\x90"*5000+b"\xc3"
        path=Path(tmp)/"function-budget.exe"
        path.write_bytes(large)
        bounded=query("--asm=func:entry","--native-limit=3")
        assert "4096-instruction budget" in bounded["scope"] and bounded["next_skip"]==3
        # Seek forwards and backwards, then evict a function from the two-entry session cache.
        pages = [("entry", n) for n in (0, 63, 64, 4095, 4096, 97, 128, 65)]
        pages.extend([("1400", 192), ("1800", 256), ("entry", 448), ("1800", 64)])
        requests = "".join(f"asm func:{addr} 3 {skip}\n" for addr, skip in pages).encode()
        session = subprocess.run([exe, path, "--json=v1", "--session=full"], input=requests, capture_output=True, check=True, timeout=30)
        answers = [json.loads(line) for line in session.stdout.splitlines()]
        assert len(answers) == len(pages)
        for (addr, skip), answer in zip(pages, answers):
            assert answer == query(f"--asm=func:{addr}", "--native-limit=3", f"--native-skip={skip}")
        check_display_pages(exe, tmp, large)

        # Exercise independent index blocks and resume exactly at a block boundary.
        many = bytearray(image()) + bytearray(0x1400)
        struct.pack_into("<H", many, 0x86, 1)
        section = 0x98 + 240
        for field in (8, 16):
            struct.pack_into("<I", many, section + field, 0x1600)
        for n in range(700):
            pos = 0x200 + 5*n
            many[pos] = 0xe8
            struct.pack_into("<i", many, pos+1, 0x2200-(0x1000+5*n+5))
        many[0x200+5*700] = many[0x1400] = 0xc3
        path = Path(tmp) / "many.exe"
        path.write_bytes(many)
        first = query("--xref=2200", "--native-limit=256")
        assert len(first["lines"]) == 256 and first["next_skip"] == 256
        page = query("--xref=2200", "--native-skip=256", "--native-limit=444")
        assert [r["rva"] for r in page["lines"]] == [0x1000+5*i for i in range(256,700)]
        assert not page["limited"]
        # Mixed first and last groups: the fast skip must count only this target.
        for n in [*range(11), *range(690, 700)]:
            dest = 0x21f0 if n < 11 else 0x2210
            struct.pack_into("<i", many, 0x201 + 5*n, dest - (0x1005 + 5*n))
        many[0x13f0] = many[0x1410] = 0xc3
        path = Path(tmp) / "mixed-groups.exe"
        path.write_bytes(many)
        for skip in (0, 245, 246, 255, 256, 501, 502, 512, 677, 678, 679, 700, 0xffffffff):
            page = query("--xref=2200", f"--native-skip={skip}", "--native-limit=2")
            assert page["lines"] == [{"rva": 0x1000 + 5*n, "text": "call"}
                                     for n in range(11 + skip, min(13 + skip, 690))]
            assert page["limited"] == (skip + 2 < 679)
        # The exception table supplies a second root almost 4 GiB away.
        # EIP-relative addressing wraps to the same global as the low-RVA LEA.
        spread = image() + bytearray(0x200)
        struct.pack_into("<H", spread, 0x86, 3)
        struct.pack_into("<Q", spread, 0x98+24, 0)
        struct.pack_into("<I", spread, 0x98+56, 0xffff1000)
        struct.pack_into("<II", spread, 0x98+136, 0x2020, 12)
        third = section+80
        spread[third:third+5] = b".cold"
        struct.pack_into("<IIII", spread, third+8, 0x100, 0xffff0000, 0x200, 0x600)
        struct.pack_into("<I", spread, third+36, 0x60000020)
        struct.pack_into("<III", spread, 0x420, 0xffff0000, 0xffff0008, 0)
        spread[0x600:0x608] = bytes.fromhex("67 8b 05 f91f0100 c3")
        path = Path(tmp) / "spread.exe"
        path.write_bytes(spread)
        refs = query("--xref=2000")
        assert refs["lines"] == [{"rva": 0x1005, "text": "address"}, {"rva": 0xffff0000, "text": "memory"}], refs
        assert ".pdata rows 1/1" in refs["scope"] and "partial" not in refs["scope"]
        assert query("--xref=2000") == refs
        struct.pack_into("<I", spread, 0x98+140, 0x180)
        path = Path(tmp) / "truncated-pdata.exe"
        path.write_bytes(spread)
        truncated = query("--xref=2000")
        assert "partial: truncated .pdata" in truncated["scope"]
        assert query("--xref=2000") == truncated
        # A full directory must still admit a fresh large-image index.
        old = idx.parent / ("f"*64 + ".qix")
        with old.open("wb") as fp:
            fp.truncate(256 << 20)
        os.utime(old, (1_000_000_000, 1_000_000_000))
        unrelated = idx.parent / "user.qix"
        unrelated.write_bytes(b"user file")
        path = Path(tmp) / "quota.exe"
        path.write_bytes(image())
        assert query("--xref=1020") == calls
        assert not old.exists() and unrelated.read_bytes() == b"user file"
        assert query("--xref=1020") == calls
        # Evict a freshly built disk index after the first reply. The open
        # session must keep servicing queries without rebuilding it.
        path = Path(tmp) / "live-index.exe"
        path.write_bytes(image())
        before_files = set(idx.parent.glob("*.qix"))
        with subprocess.Popen([exe, path, "--json=v1", "--xref=-"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            try:
                proc.stdin.write(b"1020\n")
                proc.stdin.flush()
                assert json.loads(proc.stdout.readline()) == calls
                built, = set(idx.parent.glob("*.qix")) - before_files
                built.unlink()
                out, _ = proc.communicate(b"1020\n", timeout=10)
                assert proc.returncode == 0 and json.loads(out) == calls and not built.exists()
            finally:
                if proc.poll() is None: proc.kill()
        # A nested path and a different basename must preserve coordinates in batches.
        path = Path(tmp) / "普通目录" / "test app.exe"
        path.parent.mkdir()
        path.write_bytes(image())
        assert query("--asm=entry") == result
        assert batch("--asm", b"entry\n1020") == [result, query("--asm=1020")]
        assert batch("--xref", b"1020\n1020") == [calls, calls]
        assert query("--xref=1020") == calls
    print("[PASS] native PE64 static queries")


if __name__ == "__main__":
    main()
