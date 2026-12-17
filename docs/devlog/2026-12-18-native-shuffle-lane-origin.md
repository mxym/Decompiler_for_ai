# Trace selected lanes through a legacy SHUFPS in explicit Origin

Legacy register-to-register `SHUFPS` uses its immediate to pick four dwords: the low two come from the **old** destination register and the high two from the **old** source. Explicit Origin can now follow only the demanded output lanes to their physical input version. If the operands are the same register, repeated demands for one old lane are combined. This does not infer a parameter type, evaluate the SIMD expression, or replace an original 128-bit read with a smaller read.

The pilot is limited to exact legacy register forms in SysV ELF history with no incomplete or ambiguous control-flow evidence. Memory-source SHUFPS, VEX/EVEX forms, PE and ordinary/decompile/raw views retain the existing treatment. Existing short predecessor replay is allowed only if the original explicit query accepted a shuffle and still needs a predecessor. Its old limits and unresolved results remain. This can spend extra already-bounded query work; it is not a no-extra-work or performance claim.

## Installed-library reproduction

- libm.so.6 SHA256 `6d567d53e895273ca14a1f9dc164fc6c8d39aed2f60aa46a733c2784228915f3`: `origin 5f2d4,xmm0.f32` at the first use after +5f2d0 SHUFPS now finds physical entry XMM0 bits 32–63. Check `origin 5f2d4,xmm0.u128` too: the same selected old dword is reported once, not an inferred four-value input.
- libcodec2.so.1.2 SHA256 `acb069dc8f3ed8e5c4ee1ea39ddd3ad1b3919f9329f9ba7619eb35531db82cb5`: `origin f94f,xmm0.f32` traces the +f94b shuffle's low result to bits 96–127 of the original +f940 MOVUPS m128 source. The address/input beyond that read remains unresolved where the old proof cannot establish it.

Use JSON sessions and check both normal and compact Origin, including a warm repeat after raw disassembly. Compare ordinary Explain, Decompile, and raw assembly separately; selected instruction sites stay intact. Final V3 runs paired against exact prior PR head `1c2b2531` showed 145→181 B for libm and 144→256 B for Codec2 in both modes, with original ordinary/raw/decompile unchanged. These are evidence-size measurements, not token or latency estimates. V2 failed the original Win64 PE negative by broadening platform scope, so the final revision explicitly restricts this new transfer to SysV ELF without changing that old test.

## Regression gates

`native_origin_slots` registers distinct old input loads for all four source selections, same-register reuse, REX register coverage, low-lane overwrite, and unsupported memory/VEX/EVEX. Its diamond controls preserve a known m128 source and unresolved VEX sibling, and preserve two full, distinct known sites when both predecessors prove them. Existing PE `evidence_views` remains the baseline for unchanged scope. Exact V3 confirmed the same real byte pairs and original Win64 PE expectation. Run `ctest --test-dir BUILD -R '^(native_origin_slots|evidence_views)
 --output-on-failure`. The selected Linux CPU suite passed 52/52 with `ctest --test-dir BUILD -j1 -E 'standalone|gpu_decode_unit|analysis_gpu_on'` (matching GCC14-only build shim, not shipped); CLI `def487b6a42a…` and JUnit `46dae3f3c3e5…`. Windows and GPU were not run. Independent rollback: revert this commit without changing ordinary Explain behavior.
