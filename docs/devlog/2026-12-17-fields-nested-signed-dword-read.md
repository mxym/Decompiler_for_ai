# Keep the signed result width of a single nested dword read

In stripped CHOLMOD `cholmod_nnz` (+0x177f00), existing Fields already reports an indirect indexed m32 read at +0x177fea and one first-pass m32 read at +0x177fb0. Both physical instructions are MOVSXD, producing a signed 64-bit value. Fields now keeps that fact on each same proven read, separate from its physical memory width. It does not infer a declaration, a negative run-time value, or that the read always happens.

The extra observation is limited to exactly one unnamed nested m32 read with a same-instruction r64 destination and no writes or multi-observation aggregate. The existing root observation, m16 MOVSX/MOVZX, write rows, later casts and real m64 loads stay unchanged. Ordinary Explain and raw assembly do not change. The wider V1 was dropped after it also modified legacy independent m16 display rows. This correction is confined to decoding the actual sign extension that a reader previously needed to inspect separately.

Run `dfa LIBCHOLMOD --session --json --gpu=off` with `fields 177f00 40`, `explain 177f00`, `function-asm 177f00 160`, then the same three queries at +0x16a6f0 (long-index negative). Repeat compact. Only the two original Fields rows change; all five other responses per mode and raw addresses are byte-identical. Test `native_fields` registers positive, ordinary/indexed, aggregate, m16 and real m64 controls.

Linux GCC14 Release CPU suite: 52/52, zero skips; JUnit SHA256 `4d623c6de75e4d2e62d45b4cbd0feaf37fc43671bb7d289cb7d7664d50d34657`. Local build-only compatibility line omitted from product. No target execution, first-page or latency claim. Revert independently of earlier conditional field proofs and SSA bit-slice work.
