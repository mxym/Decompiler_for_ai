# Trace the preserved parts of a dword after a partial register write

This change affects explicit x86-64 `origin` only. It keeps the partial-write line and its unresolved status. When already established local control flow and a bounded backward check identify one earlier full-width physical writer, Origin adds that writer for the bits outside the narrow destination. It does not compute a runtime register value, infer a source signature, or change ordinary Explain or raw assembly.

## Real A/B

Use two CPU DFA executables and send the same commands to each with `--gpu=off --session`, then repeat with `--session-compact`. These commands read the libraries as data and never execute them.

- Cairo `libcairo.so.2`, SHA-256 `55e6961d9c35923426aca75b85e10d69977428ffb6569719be13a87eb4fcab66`: `origin 48968,eax` keeps the +48965 `OR AH,0x7c`, and adds the +48962 `MOV EAX,R8D` as the source of mask `0xffff00ff`. EAX is live at the return.
- FFmpeg libavutil `libavutil.so.59`, SHA-256 `f68557ea26affa7f3a974feccefdf84c097aed8b695f132a6acb8cabc35077a2`: `origin 4fbd4,edx` keeps +4fbd1 `OR DH,4` and adds +4fbcf `MOV EDX,EAX` for the same mask. EDX is consumed by the later +4fbda CMOVNE; its condition and actual value remain unknown.
- libvpx `libvpx.so.9`, SHA-256 `51f64c8e2780d957b8ddce74ec0e8a325eb493f8fa4004687cf520c8739deed0`: `origin 15cc32,eax` reaches +15cc26 MOVZX across the independent +15cc29 store, after +15cc30 MOV AH,DL. This is a traversal control rather than a third recovery at a consumer: the later +15cc41 AX consumer's query already had its original byte sources and remains unchanged.

In both modes, each Cairo and libavutil standalone JSON reply grew from 153 to 223 bytes including LF; the libvpx shape control grew from 153 to 225. Removing the single new witness row leaves the prior Origin answer intact. Ordinary Explain, raw assembly, negative full-register/narrower queries, and repeated/primed queries retain their prior evidence. One-row pagination and `next` reproduce the full new witness.

## Guard and test scope

The earlier adjacent OR/MOV sketch was not used. The admitted physical partial-write ranges are 8 or 16 bits, and the mask excludes their entire destination. Even for OR, this intentionally makes no claim about preserved bits inside that byte. The same local register writer can be found across unrelated instructions in the proven path, within eight additional decode attempts. Discontinuities, opaque operations, control flow and alternate entries, ambiguous/conditional writes, and narrower writes to the same root all stop the extra proof. No default-rendering latency or performance improvement is claimed.

The candidate CLI SHA-256 is `8312487af38c76afc00193519334574e590d5654ce579fa1a85522932e933b49`. Linux CPU suite: 52/52; JUnit SHA-256 `7e92e50524712b835b485b9b9863e63f64e313fe6f4d35b3269cd370c7a194ed`. The newly registered Origin fixture was separately exercised against this CLI in both modes: MOV AX after a flag-only instruction, and ADD AH after an unrelated NOP and an earlier LEA, succeed; six controls cover a different root, intervening partial/conditional definitions, a branch skipping the seed, a call-to-next, and an alternate direct CALL entry. Every case checks full RAX stays out of scope, raw anchors persist, and warm output is unchanged. No native Windows build was performed.
