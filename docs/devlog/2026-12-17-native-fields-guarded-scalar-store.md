# Fields: first guarded indexed scalar stores

Fields now reports an original legacy m64 scalar store when the existing indexed-address proof reaches that store on one verified conditional fallthrough. For example, in CFITSIO quickselect, Fields previously showed the indexed comparison reads but omitted the first corresponding write on each of two swap paths. Ordinary Explain already showed both paths correctly.

This is a narrow addition to the existing first-store observation. The store must have an exact 64-bit memory destination, a typed XMM source, and the already-proved live address. The original store and branch RVAs are retained. The result says the store occurs on that fallthrough, not that it executes on every path or iteration. It does not claim that two addresses are distinct, infer a source-level type, or evaluate the stored value. The existing replay, step, and output limits are unchanged.

## Exact A/B

Deployed x86-64 SysV CFITSIO, `qselect_median_dbl +57640`: the original 10 Fields rows stayed in order. Candidate appended precisely these two physical observations in both session formats:

| Original store | Captured address | Original guard |
| --- | --- | --- |
| `+576a5` | m64 at the address from `+57697` | `+576a3 JBE` not taken |
| `+576c7` | m64 at the address from `+576b8` | `+576c5 JBE` not taken |

The later `+576ad` write remains outside this proof, as it is not the first store reached by the bounded one-fallthrough check. No loop-wide or second-store recovery is claimed. Ordinary Explain, raw function assembly, and Decompile were byte-identical in both formats. Nested GSL Cholesky code at `+101250` was unchanged; this feature does not extend the proof to a pointer read from a structure.

An independent small C fixture, compiled with GCC 14 at `-O2`, reads an indexed volatile double and conditionally writes it. The original m64 read stays at `+1004`, and the candidate adds the original m64 write at `+100e`, after `+100c JBE` is not taken. VEX, packed m128, a partial address-register update, an alternate predecessor, and an intervening call did not gain the stronger observation. Both modes were exercised with cold and repeated queries. The registered `native_fields` cases cover the positive and VEX/m128 exclusions. The selected CPU suite passed 52/52.

To reproduce the main case, query `fields 57640 64`, `explain 57640`, repeat the Fields query, then use `function-asm 57640 180` and `decompile 57640 120` in each session format. No analyzed ELF was executed, and no speed or token comparison was made.

- CFITSIO ELF SHA-256: `ddadb7c4de64a5e21dcc2f34b9cce16371cfc506f9b55db9f4e3c8a9399bd99a`
- Baseline CLI SHA-256: `6a095c9f023d79a1d9a05e9eab726fccd68ad66a387096db8d106b5670b87305`
- Candidate CLI SHA-256: `f21d3025e9ef8250e70d3002e512d9e2225b42c9fdbd3cfc353545c7cb428b13`
- Exact A/B receipt SHA-256: `596e30a7bcdb81a0a58a945b4d544945eac21d624f007e31aec0dfaf6683f8ed`
- CPU JUnit SHA-256: `e97abf0a8692e82d126e1702d8131d0097a1cfc89af45e050caa9018ee83b898`
