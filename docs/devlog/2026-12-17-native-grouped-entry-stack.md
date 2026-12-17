# Entry stack coordinates inside grouped Explain rows

The original SysV ELF entry-stack tracker could already identify these reads. The final ordinary Explain renderer used that result only for a standalone move, so grouping the same move into a call setup or a load/store pair could hide its entry-relative address.

This follow-up renders the original typed move from its recorded instruction address and frame coordinate. It covers a single grouped call-setup move or an exact two-move chain with a working-slot store. The original read width, destination, call, store and ordering remain. No additional analysis pass, budget increase, string-based address matching or source-level signature inference. Compact sessions, assembly and Decompile keep the previous presentation.

## Two stripped SysV ELF checks

Use the packaged library binaries below, identified by SHA-256, and run the same ordinary command on each build. The binaries are only read as data.

```sh
dfa --gpu=off --json --explain=f840 /lib/x86_64-linux-gnu/libcaca.so.0
dfa --gpu=off --json --explain=76ea0 /lib/x86_64-linux-gnu/libavutil.so.59
```

- **libcaca**, `b80b23c448c4099ab6b23da5e14ad5ee86cba6ff32d26dc23edd6b6c3d69e13e`: the first call at `+f869` still displays its original R9D setup, now as `r9d=mem32[entry_rsp+16]` from the exact read at `+f864`. That read was previously shown as `[rsp+72]`. The reply changed from **253 to 264 bytes**, including LF. The continuation with two later calls did not change; the existing proof stops at the first call.
- **FFmpeg libavutil**, `f68557ea26affa7f3a974feccefdf84c097aed8b695f132a6acb8cabc35077a2`: in `av_samples_copy`, the m32 read at `+76ed2` is now `mem32[entry_rsp+8]`. The m32 working-slot write at `+76ed6` remains `[rsp+12]=edi`, and the direct call at `+76eda` stays after it. The reply changed from **287 to 297 bytes**, including LF. Its continuation did not change.

Both original first pages already exposed the physical read. These are two address clarifications, not two newly recovered argument values or parameter declarations. The first-page anchors, scope, cursor, compact replies and checked raw assembly pages were unchanged.

## Regression

The tracked ELF fixture uses an exact anonymous unwind range so it exercises the existing frame proof, not a guessed function extent. It tests the call-setup path, m32/m64 load/store pairs, an unrelated store, and a second call after the prefix has ended. Tests preserve working-slot destinations and do not infer an incoming coordinate for a store or for a later read across a call. The additional independent A/B matrix covered four held-out cases in four modes: one expected ordinary replacement and three unchanged ordinary controls; every compact, assembly and Decompile stream matched byte-for-byte.

The exact #26 baseline CLI was `888a5f6321dee4c045fd827add12cf1f4b9833a858d198d856f92cd7e64344b3`. The exact GNU 14 x86-64 Linux candidate (`ac198b17f93831a11772f6397271d3884c2ff8439f1e00a7b990991a903e08bb`) passed all **52 selected CPU tests** with no failures or skips (JUnit SHA-256 `e5e8287cdbab514facbf5d3127c847723e0480fde5e4d250c9b02e4a994ce593`). The three unrun registrations were `analysis_gpu_on`, `gpu_decode_unit`, and `standalone`. No new platform, GPU coverage or general argument-recovery claim.

## Timing spot check

One interleaved cloud A/B sample, not a speed claim. For each library and version, start 32 fresh `dfa LIB --session --json --gpu=off` processes (alternate A/B and B/A per round). Send `explain RVA` plus a newline once and repeat it 16 times in the same process. Measure with a monotonic clock through the reply newline: process launch to first reply, then each write/flush to its reply. These are process/session timings, not isolated decoder time. Median/P95 in ms, A → B:

- libcaca: first **2.389/3.372 → 2.243/3.259**; repeated **0.022/0.069 → 0.024/0.070**.
- libavutil: first **2.885/3.998 → 2.600/3.867**; repeated **0.023/0.061 → 0.023/0.067**.

No A/A noise qualification or tokenizer was run for this sample. The verified changes are the two coordinates and their recorded byte counts.
