# Identify the original XMM half behind a qword stack reload

A direct explicit GPR Origin could show a stack reload but stop before its original vector store. The new evidence uses the existing bounded stack-write history to identify one exact same-frame covering legacy MOVAPS m128 store. Only the low or high qword of that store's actual XMM input is named, at the store's physical address. The original reload is retained. This is the vector value **at the store**, not its current or function-entry value, a new read, or a guess about a concrete number, object, or floating-point type.

| Installed x86-64 ELF and query | Physical qword read | Original m128 store | Store-time slice | First session reply A → B |
| --- | --- | --- | --- | --- |
| libquadmath, `origin 13b28,rax` | +13b23 | +13b1e | XMM0 bits 64–127 | 128 → 187 B |
| libquadmath, `origin cc07,rsi` | +cc02 | +cbf8 | XMM2 bits 0–63 | 128 → 185 B |
| GEOS, `origin 20c11e,r9` | +20c119 | +20c114 | XMM0 bits 64–127 | 129 → 190 B |

Previously the exact explicit use reported an unresolved stack load, and the original store had to be checked separately. It is now included in the same question. The byte measurements are newline-terminated cold `--session --gpu=off` replies, not token or performance numbers. To reproduce, feed the table's Origin queries to each analyzer with the corresponding installed library. Analyzer A `6b5e9444c2f3f7880b4eda5b9b749e63d8d58d10492c430fd7a02e5c126b3be7`, B `a693819f17b08e75a805dde3153c7be5775135b5611d5c78dad0aad24224fecc`.

All three real sites across two projects, in both session modes, kept the original load and added the independently verified store and exact m64 slice. Ordinary Explain, raw assembly, Decompile, and Fields were byte-identical; fresh and repeated Origin agreed. The original unknown-write barrier still rejects the libgcc STMXCSR case, and the AOM loop query remains unchanged. The old YMM proof stays separate. No write classification, memory alias condition or unknown callee behavior changes.

Both session modes also passed 11 independent fixture shapes, including a disjoint write and a later change to the XMM register after the exact covering store, and preserving conservative fallback on overlap, scalar overwrite, unknown alias, MXCSR, spilled paths with another entry, RSP movement, narrow destination, and a different vector form. The portable regression is in `test_native_origin_slots.py`. Its scalar-overwrite golden expectation keeps the exact unchanged old RSI-entry suffix and raw store anchor. No analyzed target was executed.

Using the already identified original store address, the previous equivalent workflow was the table's Origin query followed by a separate `asm STORE_RVA 1`. That was 2→1 commands (255→187 B, 254→185 B, and 261→190 B including LF, normal/compact equal). This counts only that manual evidence workflow and is not a claim of fastest possible search or latency. Selected Linux CPU suite 52/52 at exact prior draft `286a7ad0`; JUnit `ce078b81f3ccd71bdacb2a0b905b8598cbd81e87a36af5102c5764708d5cd3b7`. Run `ctest --test-dir BUILD -j1 -E 'standalone|gpu_decode_unit|analysis_gpu_on'` in matching GCC14 compatibility builds (private header shim not shipped). No Windows/GPU test. Revert independently.
