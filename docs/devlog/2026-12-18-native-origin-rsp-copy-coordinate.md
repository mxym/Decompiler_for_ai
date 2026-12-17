# Preserve the entry-frame coordinate of a copied stack pointer

At a direct CALL, a register previously assigned RSP contains the pointer from **the assignment**, not necessarily RSP at the later CALL. Explicit Origin displayed the physical MOV but, unlike the equivalent LEA, did not normalize its value to the entry frame. In a short Imath wrapper it also reported “earlier source unresolved” despite a known frame displacement.

| Library and direct CALL | Observed B change | Original anchors |
|---|---|---|
| Quadmath cexpiq +0xc7d4 | RDI copy is entry rsp−40; peer RSI already reports entry rsp−24 and is unchanged | MOV +0xc7d1, original SUB32 +0xc7c8 and PUSH +0xc7c4 |
| Quadmath ccosq +0xc9ad | RDI copy is entry rsp−40, not the current RSP−72 at the CALL | MOV +0xc992, SUB32 +0xc988, PUSH +0xc984; two more PUSHs and SUB16 occur after the MOV |
| Imath jacobiSVD wrapper +0x6cc0 | RDI copy is entry rsp−88; the obsolete unresolved tail is gone | MOV +0x6ca9 and unchanged SUB88 +0x6c74 |

ELF hashes: `libquadmath.so.0` `da70fb5c2cbdc1a3fbe984f44dd06a3b19454c75ca40bd92684328cc7a4d275a`; `libImath-3_1.so.29` `dcf5400ee224af08e57cf2098476ab3c84db66512307343b22e2c087b0b9bea5`. Reproduce normal/compact queries `origin c7d4,rdi`, `origin c7d4,rsi`, `origin c9ad,rdi`, `origin c9ad,rsp`, and `origin 6cc0,rdi` against the corresponding ELF. Inspect the raw function from its own entry to distinguish the MOV-time and CALL-time frames.

The change replays up to 16 known predecessor instructions using the existing stack transfer with callee and ABI frame inference disabled. It attaches an entry coordinate only to the original typed full-width MOV from RSP on a complete, unambiguous SysV function path. The frame coordinate must remain known throughout that prefix. No stack bytes, parameter declarations, source-level return roles, or imported target behavior are inferred. Original physical rows and call anchors remain available.

## Validation

- Exact isolated analyzer with the coordinate change: SHA-256 `abcb791a2183d9f2624e7da751de62a7d3f1a3006e9bab0383c5eb4dd50887a4`; 52/52 CPU tests in the pre-registration run (JUnit `5f212dff3b3124a50dd377349ea1120460e5ab2e26f9b29d0eef137462cff37d`).
- A/B independent stripped ELF fixture: two positive copies (including capture before later stack adjustments), one equivalent LEA unchanged, and five old replies byte-identical for dynamic alignment, 32-bit ESP, earlier CALL, multiple entry depths and the capped prefix. Normal and compact, cold and repeated results agree after decoding the compact previous-scope reference.
- Both normal Quadmath RDI replies were 165→180 bytes, and the Imath reply was 160→148 bytes (JSON excluding LF). The recorded ordinary and raw replies did not change. In compact sessions an adjacent header can change only because the evidence scope now agrees with the previous reply; it does not change that query's sources or values. No latency or token claim. No analyzed target was run.
- The native test uses the existing ELF/FDE fixture builder, without an installed compiler. It asserts preservation of the MOV/SUB/PUSH anchors and uses equivalent LEA, alignment, width, non-CALL and CALL-to-next cases. The original A fails at the absent MOV-time coordinate.

Final integrated retest: both physical families have their same candidate replies in regular and compact form, including cold/repeat and raw/ordinary controls. The earlier ordered/unordered floating-point guard reproductions also stay exact. The complete registered Linux CPU selection passed 52/52. CLI `c6ab0087730112c18e9a361c6af33ffab5b0727f599f5772e7d044a6e2a933ca`, JUnit `9477d6b7964f83da553985cda29a7736f9043143b15f115aed3e08e5241aeefd`. No default-mode, Windows, GPU, timing or model-token claim.
