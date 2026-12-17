# Explicit origin for legacy XMM byte alignment

Baseline: draft PR #24 head `4c2217f9fa14159469c10fa9894f41eb427637df` on upstream main `a1207927c76d3f1615370b4176784d6bcc5d1ba4`. Linux x86-64 CPU, same GCC 14 and CMake 3.31.8 Release builds, same local GCC compatibility workaround on both builds (not part of this change). The analyzed programs were inputs to the static CLI and were not executed.

## Root cause and limit

An explicit XMM Origin query recognized the legacy register-register `PALIGNR` writer but stopped before its inputs. Its unsigned immediate byte count selects a 16-byte window in the concatenation of the original explicit source (low 16 bytes) and original destination (high 16 bytes), padded with zero. Dword-aligned in-range offsets map the requested lanes to the existing pre-instruction source dependencies; counts of 32 or greater need no source bits. When the registers alias, both dependencies still refer to the same pre-instruction version. A sub-dword offset smaller than 32 is deliberately outside this model. The original memory-operand, VEX/EVEX and MMX cases are not treated as these register-register forms.

The existing explicit SysV ELF Origin gate is unchanged. No general predecessor expansion, default decompile, value read, runtime target, argument or type is inferred. Where the predecessor evidence cannot discriminate, retain unresolved sources. This makes no speed, ABI or cross-platform claim.

## Actual answers

The task is to identify the original reads for a specified downstream register lane, not merely to show the align instruction. In A, after the first Origin answer, ask Origin at the align instruction for the applicable pre-operation register(s). In B, one answer retains the original align anchor and links the original read(s). Counts and total JSON bytes including the LF per response, in both session modes and before or after the ordinary-body query:

| ELF | Function entry | Origin use and lane | A → B queries | A → B bytes |
|---|---|---|---:|---:|
| libvpx.so.9 | 26d90 | 26dc2,xmm3.f32 | 2 → 1 | 316 → 238 |
| libvpx.so.9 | 28b10 | 28b4f,xmm3.f32 | 2 → 1 | 316 → 238 |
| libvpx.so.9 | 292e0 | 2931f,xmm3.f64 | 2 → 1 | 316 → 238 |
| libaom.so.3 | 141680 | 1417d1,xmm0.f32 | 2 → 1 | 340 → 262 |
| libaom.so.3 | 141680 | 1417d1,xmm0.u128 | 3 → 1 | 579 → 408 |
| libaom.so.3 | 141680 | 1417e6,xmm12.f32 | 2 → 1 | 342 → 264 |

The per-use first answer is larger than the old short unresolved reply; the totals above include the old follow-up requests. Raw instructions for all six and the control queries were unchanged. The run checked 24 combinations (six uses, two modes, cold/primed). Real files SHA-256: libvpx `51f64c8e2780d957b8ddce74ec0e8a325eb493f8fa4004687cf520c8739deed0`, libaom `85a81615a4994aa59be5795aecd60b4146926ef2c0e88812d2f38aa8e91f894f`. For the first row, run `origin 26dc2,xmm3.f32`, `origin 26db6,xmm1.u128`, and `function-asm 26d90 41` in a CPU session; verify the same decoded read at `+26d94`. For the AOM full-width row compare the two pre-align requests `origin 1417be,xmm1.u128` and `origin 1417be,xmm0.u128`; the two original read anchors are `+1417a6` and `+1417a0`. Use exact library builds for the listed RVAs.

## Controls and reproduction

- Registered portable test: `ctest --test-dir BUILD -R '^native_origin_joins$' --output-on-failure`. Cases include 0/12/16/28/32/255-byte counts, exact boundary refusal at 31, separate and aliased sources, overwritten low lane, fractional count, m128 source and VEX; both session modes. No product dependency on sample layout.
- Separately checked 5 independently constructed alias/control cases in both modes: swap the halves of one old source, replace the whole old source before the instruction, clear it after the instruction, let two possible writers reach the use, and bypass the instruction on one edge. The second case traces only the newer load; the third does not trace any old load. Both control-flow cases remain qualified. ASM/Explain/Decompile and within-session repeats checked.
- Held-out real libswscale.so.8 SHA-256 `02f8d2d03bba5904361cb2e474708ad156dbd66d66b3ee0db188010e4703ec79`: fractional count 3 plus a bypass path, actual `PALIGNR` at `+677d7`, no added provenance; both modes byte-identical including `origin 677de,xmm9.u128 48 0 677c0`. A 597-entry, size-stratified FDE sample in ten separate installed libraries gave 1,194 byte-identical ordinary queries in the two modes.
- CPU validation command: `ctest --test-dir BUILD -j1 -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure`. 52/52 selected tests passed; Linux CPU only. Did not exercise GPU, standalone rebuild or Windows in this run. No timing or token estimate.
- Rollback: revert the isolated change in `native_local.cpp` and its registered regression/log. No CLI, architecture, saved index or cache format changes.
