# Trace selected lanes through legacy XMM interleaves

`Origin` stopped at legacy UNPCKLPS/UNPCKHPS and UNPCKLPD/UNPCKHPD even when the caller explicitly asked where the selected register lane came from. Preserve the original instruction and trace just the selected old register lane(s). The provider maps the four physical dword lanes of two XMM inputs. Packed singles alternate dwords from the selected half of the old destination and source; packed doubles alternate their qwords. Self-interleave still uses the same pre-instruction register version, without duplicating a source row.

This is the previously tested V2 provider ported to draft parent `8fdf31fce566c0ede6e00a45d120f8824b832fdd`. The legacy register encodings have one 128-bit destination; the exact decoder reports source width 64 for UNPCKLPS/UNPCKLPD/UNPCKHPD and 128 for UNPCKHPS. The mapper waits for the existing explicit local XMM Origin walk and uses its current decoded operands, lane demand and history. It does not change shared `xmm_write`, body rendering, memory or VEX/EVEX forms, default queries, function signatures, or unknown callees. It adds no scan, analysis budget or index.

## Deployed answers

All comparisons retained exact ordinary, raw and Fields output; both session formats and repeated Origin checks exercised the same physical anchors. Figures below are raw JSON reply bytes, not tokenizer counts or latency. Absolute stock paths are under `/lib/x86_64-linux-gnu/`; the binaries are read-only fixtures, never executed.

| ELF, question | What the exact port shows | A → B bytes |
|---|---|---:|
| `libblas.so.3` `origin 55653,xmm0.f64` in `zdotu_` | Original +5564b UNPCKHPD from the old high qword, +55647 MOVAPD and +5561f m128 read with its high qword. Other shuffle/backedge/base sources remain unresolved; the first Origin page is limited. | 182 → 880 |
| Same BLAS ELF `origin 556f1,xmm0.u128` in `zdotusub_` | The two selected low 64-bit lanes both lead to the same original +556e8 call. The callee result is explicitly still unresolved, not linked to a guessed implementation. | 136 → 228 |
| `liblcms2.so.2` `origin 34016,xmm0.u128` in `cmsXYZ2xyY` | Full selected chain: original m128 XY at +33fe4, separate m64 Z at +34000, verified file value 1 at +33fe8, ordered ADD/DIV and the original broadcast before MULPD. `origin 34005,xmm4.f64` separately selects the high qword of +33fe4, not another load. The later write cannot erase the earlier Z read. | 280 → 674 (combined); 140 → 291 (separate Y) |
| `libgsl.so.28` `origin 7e654,xmm1.f64` in `gsl_complex_add` | +7e650 high→low selection now reaches the packed ADDPD and the two distinct earlier PUNPCKLQDQ writers. Those writes remain unresolved; no full-return or source-level complex ABI claim. XMM0 low-origin reply stays 313 bytes. | 140 → 379 |

Frozen ELF hashes: BLAS `2b3fdbf8e9daa85ce62e449b9738cad4c8b50ba220342f51501c9ade19670895`; LittleCMS `a0afaac586186b4e6b06c157e48c49480fde35d671052ee1309f36881a4508e7`; GSL `87a9a67154abe9d63a6cd2c1acaf9312d93c6e70c30cd16edc37c111fc209bf0`.

## Reproduction and limits

For each image compare the same `explain ENTRY`, `function-asm ENTRY 90`, `fields ENTRY` and listed `origin RVA,REG` in DFA via `--session --gpu=off` and `--session-compact --gpu=off`. Entries are BLAS 55590/556e0, LittleCMS 33fe0, GSL 7e630. Repeat the Origins in the same session; compact `scope_ref: prev` refers to the prior resolved scope, not a changed proof. Inspect machine operands separately with `objdump -d --start-address=0xSTART --stop-address=0xEND`. Preserve the read width and site rather than reproducing a particular textual register suffix.

The existing `evidence_views` suite covers all four legacy forms, independent low/high inputs, self-interleave deduplication, and refusal of memory and VEX cases. The added `native_origin_slots` fixture independently assembles three physical m64 reads, broadcasts one, and verifies both output-bank low lanes and the full packed demand against original raw addresses, in both output modes and cache orders. It failed on the previous provider and passed on the existing V2; the final port ran the full fixtures.

The exact port CLI is `ceacd8b96401f26410047eed5d224481fe325f47e6070acc0245bdf5dda533da`; all six real streams verified (receipt SHA256 `a90f6f8e967153686860f43b557e0f6c9db62c0db19dea8724d6f4586d61121c`). The clean serial selection passed 52/52 CPU tests (excludes `standalone`, `gpu_decode_unit`, `analysis_gpu_on`), JUnit SHA256 `deee5a29a1ddc74116ecef21c7e8e521d65e1b842dc2a88188776fbbd56a6621`. An earlier same-CLI run failed in setup of the large `search_ranges` fixture with ENOSPC before checking the product; the rerun with sufficient temporary-file space passed. To rerun the selected CPU suite use `ctest --test-dir BUILD -j1 --output-on-failure -E '^(standalone|gpu_decode_unit|analysis_gpu_on)$'` with a temporary filesystem large enough for the search fixture. No hosted CI, ordinary improvements, or performance claims.
