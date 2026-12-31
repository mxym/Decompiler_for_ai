"""Evidence for indirect targets is exercised using file-only PE and ELF fixtures."""

import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_language_metadata import RttiBody
from test_native_transfer_paths import BASE, program
from test_sys_class_views import elf_fixture


ENTRY, TARGET = 0x1000, 0x1080
ROOT, MEMBER = 0x3020, 0x3048
TABLE, SLOT = 0x2050, 0x2068
OPT = 0x98


def branch(variant, *, jump=False, padding=0, root=ROOT):
    code = RttiBody(ENTRY)
    if variant == 'stack schedule':
        code.add('48 83 ec 28')
    if variant == 'pivot before read':
        code.add('48 89 cc c6 44 24 03 00')
    if variant == 'partial root':
        # The RIP displacements are calculated before the trailing immediate.
        code.near('c6 05', root + 6)
        code.add('00')
    elif variant == 'partial member':
        code.near('c6 05', MEMBER + 1)
        code.add('00')
    elif variant == 'partial helper':
        code.near('e8', 0x1060)
    elif variant == 'write at earlier join':
        code.add('85 c9')
        code.short('74', 'writer')
        code.add('41 ff d0')
        code.short('eb', 'load')
        code.label('writer')
        code.near('c6 05', root + 6)
        code.add('00')
        code.label('load')
    if variant == 'bypass':
        code.add('85 c9')
        code.short('74', 'other')
    if variant == 'permuted':
        code.near('4c 8b 15', root)  # r10 = [root]
        code.add('4d 89 d3 31 d2 90 49 8b 43 08')  # rax = [r11 + 8]
    else:
        code.near('48 8b 05', root)
        if variant == 'stack schedule':
            code.add('4c 89 44 24 20')
        elif variant == 'pivot between reads':
            code.add('48 89 cc c6 44 24 03 00')
        if variant == 'bypass':
            code.short('eb', 'member')
            code.label('other')
            code.add('48 89 c8')
            code.label('member')
        if variant == 'partial at load':
            code.add('c6 40 0b 00')
        elif variant == 'alias':
            code.add('48 89 0a')
        elif variant == 'call between reads':
            code.add('41 ff d0')
        if padding:
            code.add('90 ' * padding)
        code.add('48 8b 40 08')
    site = ENTRY + len(code.code)
    code.add('ff 60 18' if jump else 'ff 50 18')
    if variant == 'stack schedule':
        code.add('48 83 c4 28')
    if not jump:
        code.add('c3')
    return code.finish(), site


def pe_fixture(variant, *, jump=False):
    code, site = branch(variant, jump=jump)
    data = program(code)
    data.extend(bytes(0x200))
    struct.pack_into('<H', data, 0x86, 3)
    struct.pack_into('<I', data, OPT+56, 0x4000)
    struct.pack_into('<I', data, OPT+240+40+8, 0x200)
    struct.pack_into('<8sIIII12xI', data, OPT+240+80, b'.data', 0x200, 0x3000, 0x200, 0x600, 0xc0000040)
    struct.pack_into('<I', data, OPT+140, 24)
    struct.pack_into('<6I', data, 0x4e0, ENTRY, ENTRY+len(code), 0, TARGET, TARGET+4, 0)
    data[0x280:0x284] = bytes.fromhex('8d 41 07 c3')
    if variant == 'partial helper':
        helper = partial_helper()
        data[0x260:0x260+len(helper)] = helper
    target = TARGET + (variant == 'interior')
    struct.pack_into('<Q', data, 0x600 + ROOT - 0x3000, BASE + MEMBER - 8)
    struct.pack_into('<Q', data, 0x600 + MEMBER - 0x3000, BASE + TABLE)
    struct.pack_into('<Q', data, 0x400 + SLOT - 0x2000, BASE + target)
    entries = {
        0x2000: [SLOT],
        0x3000: [ROOT, MEMBER],
    }
    if variant == 'file only':
        entries[0x3000].remove(ROOT)
    if variant == 'nested relocation absent':
        entries[0x3000].remove(MEMBER)
    if variant == 'overlapping relocation':
        entries[0x3000].append(MEMBER-4)
    if variant == 'iat':
        struct.pack_into('<II', data, OPT+112+12*8, ROOT, 8)
    if variant == 'guard':
        struct.pack_into('<II', data, OPT+112+10*8, 0x2100, 128)
        struct.pack_into('<I', data, 0x500, 128)
        struct.pack_into('<Q', data, 0x500+120, BASE + ROOT)
    relocs = bytearray()
    for page, locations in entries.items():
        words = [0xa000 | (slot-page) for slot in sorted(locations)]
        if len(words) % 2:
            words.append(0)
        relocs += struct.pack('<2I'+'H'*len(words), page, 8+2*len(words), *words)
    struct.pack_into('<II', data, OPT+112+5*8, 0x20a0, len(relocs))
    data[0x4a0:0x4a0+len(relocs)] = relocs
    return data, site


def elf_initial_fixture(variant, *, jump=False):
    code, site = branch(variant, jump=jump)
    data = elf_fixture(call=True, relative=True, variant='writable')
    data[ENTRY:ENTRY+len(code)] = code
    if variant == 'partial helper':
        helper = partial_helper()
        data[0x1060:0x1060+len(helper)] = helper
    # Use only loader-defined RELATIVE values, with file words still zero.
    rows = [(ROOT, 8, 0, MEMBER-8), (MEMBER, 8, 0, 0x3050), (0x3068, 8, 0, TARGET)]
    if variant == 'file only':
        rows = rows[1:]
        struct.pack_into('<Q', data, ROOT, MEMBER-8)
    if variant == 'interior':
        rows[-1] = (0x3068, 8, 0, TARGET+1)
    if variant == 'overlapping relocation':
        rows.append((MEMBER-4, 8, 0, TARGET))
    for i, row in enumerate(rows):
        struct.pack_into('<QIIQ', data, 0x2400+24*i, *row)
    struct.pack_into('<Q', data, 0x3858, 24*len(rows))
    elf_frames(data,[(ENTRY,len(code)),(TARGET,4)])
    return data, site


def elf_frames(data,spans):
    unwind = 0x2500
    size = 12+8*len(spans)
    cie = unwind+size
    headers, = struct.unpack_from('<H',data,56)
    struct.pack_into('<H', data, 56, headers+1)
    struct.pack_into('<IIQQQQQQ', data, 64+headers*56, 0x6474e550, 4, unwind, unwind, unwind, size, size, 4)
    struct.pack_into('<IiI', data, unwind, 0x3b031b01, cie-(unwind+4), len(spans))
    struct.pack_into('<II12s', data, cie, 16, 0, bytes.fromhex('01 7a 52 00 01 78 10 01 1b'))
    for i,(start,length) in enumerate(spans):
        pc=cie+20+20*i
        struct.pack_into('<ii',data,unwind+12+8*i,start-unwind,pc-unwind)
        struct.pack_into('<IIiiI', data, pc, 16, pc+4-cie, start-(pc+8), length, 0)


def partial_helper():
    code = RttiBody(0x1060)
    code.near('c6 05', ROOT + 6)
    code.add('00 c3')
    return code.finish()


def pointer_state_budget_fixture(padding):
    data, _ = pe_fixture('positive')
    code, site = branch('positive', padding=padding)
    text_size = 0xa00
    rdata, writable = 0x200+text_size, 0x400+text_size
    data = data[:0x200]+bytes(text_size)+data[0x400:]
    target = 0x1900
    struct.pack_into('<IIII', data, OPT+240+8, text_size, ENTRY, text_size, 0x200)
    struct.pack_into('<I', data, OPT+240+60, rdata)
    struct.pack_into('<I', data, OPT+240+100, writable)
    struct.pack_into('<6I', data, rdata+0xe0, ENTRY, ENTRY+len(code), 0, target, target+4, 0)
    struct.pack_into('<Q', data, rdata+SLOT-0x2000, BASE+target)
    data[0x200:0x200+len(code)] = code
    data[0xb00:0xb04] = bytes.fromhex('8d 41 07 c3')
    return data, site


def saved_stack_fixture(variant, *, elf=False):
    table = 0x3110 if elf else 0x2040
    alternate = 0x3140 if elf else 0x2060
    code = RttiBody(ENTRY)
    code.add('48 83 ec 48')
    if variant in ('unset predecessor', 'different pointer'):
        code.add('85 c9')
        code.short('74', 'bypass')
    if variant == 'permuted':
        code.near('4c 8d 1d', table)
        code.add('90 31 d2 4c 89 5c 24 38')
    else:
        code.near('48 8d 05', table)
        code.add('48 89 44 24 38')
    if variant == 'unset predecessor':
        code.label('bypass')
    if variant == 'different pointer':
        code.short('eb', 'initialized')
        code.label('bypass')
        code.near('48 8d 05', alternate)
        code.add('48 89 44 24 38')
        code.label('initialized')
    count = {'two leaves': 2, 'leaf budget': 3}.get(variant, 1)
    if variant == 'unknown callee':
        code.add('41 ff d0')
    else:
        for _ in range(count):
            code.near('e8', 0x1060)
    code.add('48 8b 44 24 38')
    site = ENTRY+len(code.code)
    code.add('ff 50 18 48 83 c4 48 c3')
    body = code.finish()
    leaf = bytearray(bytes.fromhex('6b c1 11 83 c0 02'))  # IMUL is outside the pointer-expression summary.
    if variant == 'leaf write':
        leaf += bytes.fromhex('88 44 24 46')
    leaf += b'\xc3'
    if elf:
        data=elf_fixture(relative=True,call=True)
        data[ENTRY:ENTRY+len(body)] = body
        data[0x1060:0x1060+len(leaf)] = leaf
        data[0x1090] = 0xc3
        struct.pack_into('<QIIQ', data, 0x2400+5*24, alternate+24, 8, 0, 0x1090)
        struct.pack_into('<Q', data, 0x3858, 6*24)
    else:
        data=program(body)
        data[0x260:0x260+len(leaf)] = leaf
        struct.pack_into('<I', data, 0x4e4, ENTRY+len(body))
        struct.pack_into('<Q', data, 0x400+alternate+24-0x2000, BASE+0x1090)
        if variant == 'handler':
            struct.pack_into('<I', data, OPT+140, 24)
            struct.pack_into('<3I', data, 0x4ec, 0x1060, 0x1060+len(leaf), 0x20c0)
            struct.pack_into('<2I', data, 0x4c0, 9, 0x10a0)
    return data, site


def caller_select_fixture(selector, *, elf=False):
    caller=RttiBody(ENTRY)
    caller.near('48 8d 15',0x3110 if elf else 0x2040)
    caller.near('4c 8d 05',0x3140 if elf else 0x2060)
    if selector is not None:
        caller.add(f'b9 {selector:02x} 00 00 00')
    call=ENTRY+len(caller.code)
    caller.near('e8',0x1040)
    caller.add('c3')
    body=caller.finish()
    callee=bytes.fromhex('85 c9 74 04 ff 52 18 c3 41 ff 50 18 c3')
    if elf:
        data=elf_fixture(call=True,relative=True)
        data[ENTRY:ENTRY+len(body)]=body
        data[0x1040:0x1040+len(callee)]=callee
        data[0x1090]=0xc3
        struct.pack_into('<QIIQ',data,0x2400+5*24,0x3158,8,0,0x1090)
        struct.pack_into('<Q',data,0x3858,6*24)
        elf_frames(data,[(ENTRY,len(body)),(0x1040,len(callee))])
    else:
        data=program(body)
        data[0x240:0x240+len(callee)]=callee
        struct.pack_into('<Q',data,0x478,BASE+0x1090)
        struct.pack_into('<I',data,OPT+140,24)
        struct.pack_into('<6I',data,0x4e0,ENTRY,ENTRY+len(body),0,0x1040,0x1040+len(callee),0)
    return data,call


def writer_fixture(variant, *, elf=False):
    root,member=(0x4020,0x4048) if elf else (ROOT,MEMBER)
    reader,site=branch('positive',root=root)
    table=0x3050 if elf else TABLE
    slot=table+24
    fn,anchor=0x10c0,0x10f0
    target=TARGET+(variant=='interior')
    code=RttiBody(fn)
    code.near('48 8d 05',table)
    code.near('48 89 05',member)
    if variant=='field overwritten':
        code.near('c6 05',member+3)
        code.add('00')
    elif variant=='unknown alias':
        code.add('48 89 11')
    code.near('48 8d 05',member-8)
    write=fn+len(code.code)
    code.near('48 89 05',root)
    if variant=='root overwritten':
        code.near('c6 05',root+2)
        code.add('00')
    code.add('c3')
    writer=code.finish()
    direct=RttiBody(anchor)
    direct.near('e8',target if variant in ('called leaf','interior') else ENTRY)
    direct.add('c3')
    direct_code=direct.finish()
    destination=bytes.fromhex('89 11 8d 41 07 c3')
    extents=[(ENTRY,len(reader)),(fn,len(writer)),(anchor,len(direct_code))]
    if variant not in ('called leaf','unwitnessed leaf'):
        extents.insert(1,(TARGET,len(destination)))
    if elf:
        data=elf_fixture(call=True,relative=True)
        data.extend(bytes(0x1000))
        struct.pack_into('<H',data,56,7)
        struct.pack_into('<IIQQQQQQ',data,64+6*56,1,6,0x4000,0x4000,0x4000,0x1000,0x1000,0x1000)
        data[ENTRY:ENTRY+len(reader)]=reader
        data[fn:fn+len(writer)]=writer
        data[anchor:anchor+len(direct_code)]=direct_code
        data[TARGET:TARGET+len(destination)]=destination
        # Keep the callback slot in RELRO. The outer mutable fields live
        # in the unprotected suffix and remain zero before publication.
        # Use a single dynamic relocation for the selected callback.
        struct.pack_into('<QIIQ',data,0x2400,slot,8,0,target)
        struct.pack_into('<Q',data,0x3858,24)
        if variant in ('called leaf','unwitnessed leaf'):
            struct.pack_into('<Q',data,0x2200+24*4+8,0)
        elf_frames(data,extents)
    else:
        data,_=pe_fixture('file only')
        struct.pack_into('<Q',data,0x400+slot-0x2000,BASE+target)
        struct.pack_into('<Q',data,0x600+ROOT-0x3000,0)
        struct.pack_into('<Q',data,0x600+MEMBER-0x3000,0)
        data[0x200+fn-ENTRY:0x200+fn-ENTRY+len(writer)]=writer
        data[0x200+anchor-ENTRY:0x200+anchor-ENTRY+len(direct_code)]=direct_code
        data[0x280:0x280+len(destination)]=destination
        struct.pack_into('<I',data,OPT+140,12*len(extents))
        for i,(start,length) in enumerate(extents):
            struct.pack_into('<3I',data,0x4e0+12*i,start,start+length,0)
    return data,site,write


def writer_budget_fixture(variant):
    root,member,table=0x5020,0x5048,0x4050
    reader,site=branch('positive',root=root)
    fn=0x1900 if variant=='writer beyond xref page' else 0x10c0
    pad=0x1100 if variant=='writer beyond xref page' else 0x1800
    writer=RttiBody(fn)
    writer.near('48 8d 05',table)
    writer.near('48 89 05',member)
    writes=[]
    for index in range(17 if variant=='writer count' else 1):
        writer.near('48 8d 05',member-8)
        writes.append(fn+len(writer.code))
        writer.near('48 89 05',root)
        if variant=='writer count':
            writer.add(f'83 f9 {index:02x}')
            writer.near('0f 84','exit')
    writer.label('exit')
    writer.add('c3')
    install=writer.finish()
    reads=RttiBody(pad)
    if variant!='writer count':
        for _ in range(129):
            reads.near('4c 8b 1d',root)
    reads.add('c3')
    padding=reads.finish()
    target=bytes.fromhex('89 11 8d 41 07 c3')
    text_size=0x2800
    rdata,writable=0x200+text_size,0x400+text_size
    data=program(b'')[:0x200]+bytes(text_size+0x400)
    struct.pack_into('<H',data,0x86,3)
    struct.pack_into('<I',data,OPT+56,0x6000)
    struct.pack_into('<IIII',data,OPT+240+8,text_size,ENTRY,text_size,0x200)
    struct.pack_into('<IIII',data,OPT+240+40+8,0x200,0x4000,0x200,rdata)
    struct.pack_into('<8sIIII12xI',data,OPT+240+80,b'.data',0x200,0x5000,0x200,writable,0xc0000040)
    structs=sorted([(ENTRY,reader),(TARGET,target),(fn,install),(pad,padding)])
    struct.pack_into('<II',data,OPT+136,0x40e0,12*len(structs))
    for i,(start,body) in enumerate(structs):
        struct.pack_into('<3I',data,rdata+0xe0+12*i,start,start+len(body),0)
        data[0x200+start-ENTRY:0x200+start-ENTRY+len(body)]=body
    struct.pack_into('<Q',data,rdata+0x68,BASE+TARGET)
    return data,site,writes


def publication_fixture(variant, *, elf=False):
    root=0x4020 if elf else ROOT
    table=0x3050 if elf else TABLE
    fn,helper=0x10b0,0x1060
    data,site,_=writer_fixture('positive',elf=elf)
    code=RttiBody(fn)
    code.add('53 48 89 fb' if elf else '53 48 89 cb') # save the incoming receiver in RBX
    calls=variant in ('helper untouched','helper partial','opaque helper','call budget')
    if calls and not elf:
        code.add('48 83 ec 20')
    if variant in ('alternative','bypass'):
        code.add('85 d2')
        code.short('74','alternate')
    if variant=='permuted':
        code.add('41 54 4c 8d 63 18 31 d2 90') # compute the published subobject early in R12
        code.near('4c 8d 15',table)
        code.add('4c 89 53 20')
    else:
        code.near('48 8d 05',table)
        code.add('48 89 43 20 48 8d 5b 18')
    if variant in ('alternative','bypass'):
        code.short('eb','publish')
        code.label('alternate')
        if variant=='alternative':
            code.near('48 8d 05',table-0x10)
            code.add('48 89 43 20')
        code.add('48 8d 5b 18')
    if variant=='partial field':
        code.add('c6 43 0f 00')
    elif variant=='unknown alias':
        code.add('48 89 02')
    elif variant=='conditional RMW':
        code.add('48 0f b1 53 08')
    elif variant=='opaque helper':
        code.add('41 ff d0')
    elif calls:
        for _ in range(25 if variant=='call budget' else 1):
            code.add('48 89 df' if elf else '48 89 d9')
            code.near('e8',helper)
    code.label('publish')
    write=fn+len(code.code)
    code.near('4c 89 25' if variant=='permuted' else '48 89 1d',root)
    if variant=='root overwritten':
        code.near('c6 05',root+2)
        code.add('00')
    if variant=='permuted':
        code.add('41 5c')
    if calls and not elf:
        code.add('48 83 c4 20')
    code.add('5b c3')
    clobber='c6 47' if elf else 'c6 41'
    callee=bytes.fromhex(f'c1 e2 05 {clobber} {"0f" if variant=="helper partial" else "10"} 00 c3')
    target=bytes.fromhex('89 11 8d 41 07 c3')
    reader,_=branch('positive',root=root)
    bodies=[(ENTRY,reader),(helper,callee),(TARGET,target),(0x1090,target),(fn,code.finish())]
    origin=ENTRY if elf else 0x200
    data[origin+0x40:origin+0x200]=bytes(0x1c0)
    for start,body in bodies:
        offset=origin+start-ENTRY
        data[offset:offset+len(body)]=body
    if elf:
        struct.pack_into('<H',data,56,7)
        elf_frames(data,[(start,len(body)) for start,body in bodies])
        struct.pack_into('<QIIQ',data,0x2418,table+8,8,0,0x1090)
        struct.pack_into('<Q',data,0x3858,48)
    else:
        struct.pack_into('<I',data,OPT+240+8,0x200)
        struct.pack_into('<I',data,OPT+140,12*len(bodies))
        for i,(start,body) in enumerate(bodies):
            struct.pack_into('<3I',data,0x4e0+12*i,start,start+len(body),0)
        struct.pack_into('<Q',data,0x400+table+8-0x2000,BASE+0x1090)
    return data,site,write


def stack_motion_fixture(variant, *, elf=False):
    code=RttiBody(ENTRY)
    code.near('4c 8d 1d',TARGET)
    if variant=='adjusted spill':
        code.add('48 83 ec 28 4c 89 5c 24 20 57 59 48 8d 64 24 f8')
    elif variant=='narrow push':
        code.add('66 41 53')
    else:
        if variant=='stack bypass':
            code.add('85 c9')
            code.short('74','site')
        code.add('41 53')
        if variant=='stack bypass':
            code.label('site')
        if variant=='stack pivot':
            code.add('5c')
    site=ENTRY+len(code.code)
    if variant=='adjusted spill':
        code.add('ff 54 24 28 48 83 c4 30 c3')
    elif variant=='stack overlap':
        code.add('ff 54 24 04 48 83 c4 08 c3')
    else:
        code.add('ff 14 24 48 83 c4 08 c3')
    body=code.finish()
    if elf:
        data=elf_fixture(call=True,relative=True)
        data[ENTRY:ENTRY+len(body)]=body
    else:
        data=program(body)
        struct.pack_into('<I',data,0x4e4,ENTRY+len(body))
    return data,site


def returned_receiver_fixture(variant, *, elf=False):
    factory,helper,overwrite=0x10b0,0x1060,0x1070
    table=0x3050 if elf else TABLE
    if variant=='mutable table':
        table=0x4050 if elf else 0x3050
    data,_,_=writer_fixture('positive',elf=elf)
    reader=RttiBody(ENTRY)
    reader.add('53' if elf else '53 48 83 ec 20')
    call=ENTRY+len(reader.code)
    reader.near('e8',factory)
    if variant=='different receiver':
        reader.add('85 d2')
        reader.short('74','use')
        reader.add('48 89 d0')
        reader.label('use')
    if variant=='later alias write':
        reader.add('48 8d 08 c6 41 03 00')
    elif variant=='later unknown store':
        reader.add('48 89 0a')
    if variant in ('later direct call','later helper partial','later opaque call'):
        reader.add('48 89 c3')
        reader.add('48 89 df' if elf else '48 89 d9')
        if variant=='later opaque call':
            reader.add('41 ff d0')
        else:
            reader.near('e8',overwrite if variant=='later helper partial' else helper)
        reader.add('48 89 d8')
    if variant=='permuted':
        reader.add('49 89 c2 31 c9 4d 8b 1a 90')
        site=ENTRY+len(reader.code)
        reader.add('41 ff 53 18')
    else:
        reader.add('48 8b 00')
        site=ENTRY+len(reader.code)
        reader.add('ff 50 18')
    reader.add('5b c3' if elf else '48 83 c4 20 5b c3')
    code=RttiBody(factory)
    use_frame=not elf or variant=='returned stack alias'
    code.add('53 48 83 ec 20' if use_frame else '53')
    if variant=='returned stack alias':
        code.add('48 8d 7c 24 18' if elf else '48 8d 4c 24 18')
    code.near('e8',helper)
    code.add('c1 e2 05')  # Other integer work leaves the returned pointer intact.
    if variant=='permuted':
        code.add('48 89 c3 31 d2 48 89 d8 90')
        code.near('4c 8d 15',table)
    else:
        code.add('48 89 c3')
        code.near('48 8d 05',table)
    write=factory+len(code.code)
    code.add('4c 89 13' if variant=='permuted' else '48 89 03')
    if variant=='partial field':
        code.add('c6 43 04 00')
    elif variant=='returned stack alias':
        code.add('c6 44 24 1c 00')
    elif variant=='unknown alias':
        code.add('48 89 02')
    elif variant=='helper partial':
        code.add('48 89 df' if elf else '48 89 d9')
        code.near('e8',overwrite)
    code.add('48 89 d8')
    code.add('48 83 c4 20 5b c3' if use_frame else '5b c3')
    allocate=bytes.fromhex('48 89 f8 c3' if elf else '48 89 c8 c3')
    clobber=bytes.fromhex('c6 47 04 00 c3' if elf else 'c6 41 04 00 c3')
    target=bytes.fromhex('89 11 8d 41 07 c3')
    bodies=[(ENTRY,reader.finish()),(helper,allocate),(overwrite,clobber),(TARGET,target),(factory,code.finish())]
    origin=ENTRY if elf else 0x200
    data[origin:origin+0x200]=bytes(0x200)
    for start,body in bodies:
        offset=origin+start-ENTRY
        data[offset:offset+len(body)]=body
    method=TARGET+(variant=='interior')
    if elf:
        struct.pack_into('<H',data,56,7)
        elf_frames(data,[(start,len(body)) for start,body in bodies])
        struct.pack_into('<QIIQ',data,0x2400,table+24,8,0,method)
    else:
        struct.pack_into('<I',data,OPT+140,12*len(bodies))
        for i,(start,body) in enumerate(bodies):
            struct.pack_into('<3I',data,0x4e0+12*i,start,start+len(body),0)
        slot_file=0x400+table+24-0x2000 if table<0x3000 else 0x600+table+24-0x3000
        struct.pack_into('<Q',data,slot_file,BASE+method)
    return data,site,call,write


def answers(exe, path, requests):
    output = subprocess.check_output([exe, path, '--session=full', '--json=v2'],
                                     input=('\n'.join(requests)+'\n').encode(), timeout=30)
    return list(map(json.loads, output.splitlines()))


def check_writer_orders(exe,path,requests):
    def projection(reply):
        return tuple(reply.get(key) for key in ('lines','scope','coverage','limited','next'))

    expected=tuple(map(projection,answers(exe,path,requests)))
    for offset in range(1,len(requests)):
        order=[*range(offset,len(requests)),*range(offset)]
        received=answers(exe,path,[requests[i] for i in order])
        assert tuple(projection(received[order.index(i)]) for i in range(len(order)))==expected


def run(exe, root):
    for build in (pe_fixture, elf_initial_fixture):
        for variant in ('positive', 'permuted', 'stack schedule', 'pivot before read', 'pivot between reads',
                        'jump', 'file only', 'nested relocation absent', 'interior',
                        'overlapping relocation', 'partial root', 'partial member', 'partial at load',
                        'partial helper', 'write at earlier join',
                        'bypass', 'alias', 'call between reads', 'iat', 'guard'):
            if build is elf_initial_fixture and variant in ('iat', 'guard', 'nested relocation absent'):
                continue
            jump = variant == 'jump'
            data, site = build(variant, jump=jump)
            path = root / f'{build.__name__}-{variant}.bin'
            path.write_bytes(data)
            selected = f'explain 0x{site:x}[0x{ROOT:x}]'
            listing, candidates, page, later, bad, xref = answers(exe, path, [
                'asm func:entry 32', f'explain 0x{site:x}[*] 1', selected+' 1', selected+' 1 1',
                f'explain 0x{site:x}[0x3998] 1', f'xref 0x{TARGET:x} 32',
            ])
            ok = variant in ('positive', 'permuted', 'stack schedule', 'jump')
            expected = '[possible] if loads read initial pointers'
            at_site = next((line['text'] for line in listing.get('lines', []) if int(line['at'], 16) == site), '')
            assert (expected in at_site) == ok, (build.__name__, variant, listing)
            for answer in (candidates, page, later):
                text = '\n'.join(line['text'] for line in answer.get('lines', []))
                if ok:
                    assert expected in text, (build.__name__, variant, answer)
                    assert '[+0x3020]=+0x3040' in text and '[+0x3048]=' in text, answer
                    if build is elf_initial_fixture:
                        assert '[+0x3068]=+0x1080' in text, answer
                else:
                    assert expected not in text, (build.__name__, variant, answer)
            assert 'error' in bad, (build.__name__, variant, bad)
            edge = 'indirect-jump' if jump else 'indirect-call'
            assert not any(line['text'] == edge and int(line['at'], 16) == site for line in xref['lines']), xref
            if ok:
                key = 'jumps' if jump else 'calls'
                assert f'unresolved {key}=1' in xref['scope'], xref
    for padding, expected in ((2045, True), (2046, False)):
        data, site = pointer_state_budget_fixture(padding)
        path = root / f'budget-{padding}.exe'
        path.write_bytes(data)
        page, = answers(exe,path,[f'explain 0x{site:x}[*] 1'])
        assert bool(page.get('lines')) == expected, (padding,page)

    for elf in (False, True):
        variants = ('positive', 'permuted', 'two leaves', 'leaf budget', 'leaf write',
                    'unset predecessor', 'different pointer', 'unknown callee')
        for variant in variants if elf else (*variants,'handler'):
            data, site = saved_stack_fixture(variant,elf=elf)
            path = root / f'stack-{variant}-{elf}.bin'
            path.write_bytes(data)
            hits = answers(exe,path,[f'xref 0x{target:x} 32' for target in (TARGET,0x1090)])
            expected = variant in ('positive','permuted','two leaves')
            for target,page in zip((TARGET,0x1090),hits):
                found = [row for row in page['lines'] if row['text']=='indirect-call' and int(row['at'],16)==site]
                assert bool(found) == (target==TARGET and expected), (elf,variant,target,page)
        for variant in ('push','adjusted spill','narrow push','stack pivot','stack bypass','stack overlap'):
            data,site=stack_motion_fixture(variant,elf=elf)
            path=root/f'motion-{variant}-{elf}.bin'
            path.write_bytes(data)
            page,=answers(exe,path,['xref 0x1080 32'])
            found=[row for row in page['lines'] if row['text']=='indirect-call' and int(row['at'],16)==site]
            assert bool(found)==(variant in ('push','adjusted spill')),(variant,elf,page)
        for selector in (None,0,1):
            data,call=caller_select_fixture(selector,elf=elf)
            path=root/f'caller-{selector}-{elf}.bin'
            path.write_bytes(data)
            first,second,*refs=answers(exe,path,[
                'explain 0x1044[*] 1','explain 0x1048[*] 1','xref 0x1080 32','xref 0x1090 32',
            ])
            for index,page in enumerate((second,first)):
                if selector==index:
                    row,=page['lines']
                    assert int(row['at'],16)==(TARGET if index else 0x1090), page
                    assert f'call +0x{call:x} if reached' in row['text'], page
                else:
                    assert 'error' in page,(elf,selector,index,page)
            assert all(not any(row['text']=='indirect-call' for row in page['lines']) for page in refs),refs
        for variant in ('positive','called leaf','unwitnessed leaf','interior','field overwritten',
                        'root overwritten','unknown alias'):
            data,site,write=writer_fixture(variant,elf=elf)
            path=root/f'writer-{variant}-{elf}.bin'
            path.write_bytes(data)
            row=f'explain 0x{site:x}[0x{write:x}]'
            listing,slots,selected,later,bad,xref=answers(exe,path,[
                'asm func:entry 32',f'explain 0x{site:x}[*] 1',row+' 1',row+' 1 1',
                f'explain 0x{site:x}[0x3998] 1','xref 0x1080 32',
            ])
            root_rva=0x4020 if elf else ROOT
            member_rva=0x4048 if elf else MEMBER
            condition=f'[possible] if write +0x{write:x} to [+0x{root_rva:x}]=+0x{member_rva-8:x} retained'
            assert not any(condition in line['text'] for line in listing['lines']),listing
            ok=variant in ('positive','called leaf')
            for page in (slots,selected,later):
                if ok:
                    line,=page['lines']
                    assert condition in line['text'] and f'load [+0x{member_rva:x}] reads +0x' in line['text'],(elf,variant,page)
                else:
                    assert 'error' in page,(elf,variant,page)
            assert 'error' in bad,bad
            assert 'unresolved calls=1' in xref['scope'],xref
            assert all(line['text']!='indirect-call' for line in xref['lines']),xref
            if variant=='positive':
                check_writer_orders(exe,path,[f'explain 0x{site:x}[*] 1',row+' 1','asm func:entry 32',
                                              row+' 1 1','xref 0x1080 32'])
        for variant in ('positive','permuted','alternative','bypass','partial field','root overwritten','unknown alias',
                        'conditional RMW','helper untouched','helper partial','opaque helper','call budget'):
            data,site,write=publication_fixture(variant,elf=elf)
            path=root/f'publication-{variant}-{elf}.bin'
            path.write_bytes(data)
            row=f'explain 0x{site:x}[0x{write:x}]'
            page,selected,later,xref=answers(exe,path,[f'explain 0x{site:x}[*] 4',row+' 1',row+' 1 1','xref 0x1080 32'])
            expected=variant in ('positive','permuted','alternative','bypass','helper untouched')
            assert bool(page.get('lines'))==expected,(variant,elf,page)
            if expected:
                choices=page['lines']
                assert {int(line['at'],16) for line in choices}==({TARGET,0x1090} if variant=='alternative' else {TARGET}),page
                reg='rdi' if elf else 'rcx'
                for line in choices:
                    assert f'[possible] if write +0x{write:x}' in line['text'],line
                    assert f'=entry.{reg}+0x18 retained and load [entry.{reg}+0x20] reads' in line['text'],line
                    assert 'from store +0x' in line['text'],line
                    assert ('across intervening calls' in line['text'])==(variant=='helper untouched'),line
                if variant=='alternative':
                    assert 'ambiguous write' in selected['error']['message'],selected
                else:
                    assert all('[possible]' in reply['lines'][0]['text'] for reply in (selected,later)),(selected,later)
            elif variant in ('opaque helper','call budget'):
                assert 'partial writer coverage' in page['error']['message'],page
            unresolved=2 if variant=='opaque helper' else 1
            assert f'unresolved calls={unresolved}' in xref['scope'] and all(line['text']!='indirect-call' for line in xref['lines']),xref
            if variant=='permuted':
                check_writer_orders(exe,path,[f'explain 0x{site:x}[*] 1',row+' 1','asm func:entry 32',
                                              row+' 1 1','xref 0x1080 32'])
        for variant in ('positive','permuted','partial field','helper partial','unknown alias',
                        'different receiver','interior','later direct call','later helper partial',
                        'later opaque call','later alias write','later unknown store','returned stack alias','mutable table'):
            data,site,call,write=returned_receiver_fixture(variant,elf=elf)
            path=root/f'getter-{variant}-{elf}.bin'
            path.write_bytes(data)
            select=f'explain 0x{site:x}[0x{write:x}]'
            page,first,later,xref=answers(exe,path,[f'explain 0x{site:x}[*] 4',select+' 1',select+' 1 1','xref 0x1080 32'])
            expected=variant in ('positive','permuted','later direct call')
            qualifier=f'[possible] if result of call +0x{call:x} to +0x10b0 retains vptr +0x'
            for answer in (page,first,later):
                if expected:
                    assert 'lines' in answer,(variant,elf,answer)
                    row,=answer['lines']
                    assert qualifier in row['text'] and f'from store +0x{write:x}' in row['text'],(variant,elf,answer)
                    assert f'unresolved indirect target at +0x{site:x}' in answer['scope'],answer
                else:
                    assert 'error' in answer,(variant,elf,answer)
            unresolved=2 if variant=='later opaque call' else 1
            assert f'unresolved calls={unresolved}' in xref['scope'] and all(line['text']!='indirect-call' for line in xref['lines']),xref
    for variant in ('writer count','xref page','writer beyond xref page'):
        data,site,writes=writer_budget_fixture(variant)
        path=root/f'{variant}.exe'
        path.write_bytes(data)
        list_query=f'explain 0x{site:x}[*] 1'
        select=f'explain 0x{site:x}[0x{writes[0]:x}] 1'
        page,choice=answers(exe,path,[list_query,select])
        if variant=='writer beyond xref page':
            for answer in (page,choice):
                assert 'partial writer coverage' in answer['error']['message'],answer
        else:
            for answer in (page,choice):
                assert 'partial writer coverage' in answer['scope'],answer
                assert '[possible]' in answer['lines'][0]['text'],answer
            if variant=='writer count':
                last,missing=answers(exe,path,[list_query+' 15',f'explain 0x{site:x}[0x{writes[-1]:x}] 1'])
                assert len(last['lines'])==1 and not last['limited'] and 'partial writer coverage' in last['scope'],last
                assert 'partial writer coverage' in missing['error']['message'],missing


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        os.environ['DFA_CACHE'] = str(Path(directory)/'cache')
        run(Path(sys.argv[1]).resolve(), Path(directory))
