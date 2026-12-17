# Trace the old input lanes of a packed qword add

An explicit Origin query on the final paired write in libaom's `aom_img_flip` stopped at `paddq xmm0, xmm4`. That instruction adds two independent 64-bit values. The earlier load of the old pair was present in assembly, but not in Origin. Ordinary Explain and Fields already retained the actual read/write evidence; this does not fix a wrong value there.

On a closed SysV ELF entry block, the new explicit Origin rule traces the requested complete qwords of both old registers through an exact legacy register-to-register XMM `PADDQ`. The existing lane demand merges identical registers, so `paddq xmm0, xmm0` refers back once to each required definition. A partial 32-bit demand, a later partial write leaving incomplete qwords, a memory operand, and VEX remain on the old path. The rule uses the same bounded history; it does not change the shared decoder, expand the control-flow walk, infer pointer or floating types, or calculate the offset.

## Reproduce and verify

With the deployed libaom ELF (SHA-256 `85a81615a4994aa59be5795aecd60b4146926ef2c0e88812d2f38aa8e91f894f`), run each comparison build with `dfa --session --gpu=off /path/to/libaom.so.3` or `--session-compact`. Send:
```text
origin 2e573,xmm0.u128
origin 2e573,xmm0.f64
origin 2e573,xmm0.f32
explain 2e510
asm 2e56f 1
```
The whole-register and low-qword Origin replies now include the previous `movdqu xmm4, [rdi+0x40]` at +2e527 and its physical entry base. They still report unresolved vector inputs at the other operand's interleave. The `.f64` query syntax selects width here, not the source type. In both modes, full replies grew 134→315 bytes and low-qword replies 138→312 bytes (JSON Lines with newline). The half-dword Origin, default Explain, and assembly replies were byte-identical. No token-count or speed claim.

An independent GCC 14.2 `-O2` vectorized build of the same three-update pattern gave the same result: the original packed load became visible, while the other arm remained unresolved; its scalar `-fno-tree-slp-vectorize` counterpart was byte-identical. Registered Origin tests cover two distinct old input registers, one shared register, full/low qwords, a later low-lane overwrite leaving a complete high qword, and rejection of incomplete lanes, VEX and memory forms.

The #24 comparison build and this candidate were kept separate. Candidate CLI SHA-256: `3573b0a9dee73383c83f9fbc553257e81f466c5312e49ae14f1b9f8baa7d50d7`. Focused tests `evidence_views`, `native_elf_split`, `native_callsite`, `native_origin_joins`, and `native_origin_slots`: 5/5, XML `a1b2761efe451e6b67eb843680d17c8ec80777a28361e6ba9fe35fd01d0b5b55`. Selected CPU suite: 52/52, XML `c43d6552287dfad0d246886a2fbd267437d385120dc1914988896ef0689d4fa2`. GPU-on, the GPU decoder unit and standalone tests were not included. None of the analyzed binaries was executed.

Independent WebRTC check on stripped `libwebrtc-audio-processing-1.so.3`: `origin 4f190,xmm0.u128` reaches the existing m128 load at +4f170. `origin 4f194,xmm3.f64` follows the real MOVHLPS high-lane consumer and reports only the old high lane of that load, not the low lane. The other operand still stops at the original PUNPCKLQDQ. The partial .f32, ordinary Explain, and function-asm receipts remain byte-identical in both session modes. The two commits together pass the same 52 CPU tests (combined JUnit SHA256 `87dc6d302ffb18c355906492dc996f0c375d5697dfa4e787236a479d235fc8d2`), plus both original real case checks.
