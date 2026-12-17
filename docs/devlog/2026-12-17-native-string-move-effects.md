# Ordinary Explain: single-instruction MOVSD effects

## Problem

The unprefixed long-mode instruction `A5` is a string move, not an SSE scalar copy. In an ordinary Explain loop body it appeared as bare `movsd`. The bare mnemonic did not state the two implicit memory operands, the transfer width, or the direction-dependent pointer updates.

## Change

On an already selected ordinary Explain line, the exact decoded one-byte, address-64, operand-32 string form now reads:

```text
movsd /* mem32[rdi]=mem32[rsi]; rsi,rdi += DF ? -4 : 4 */
```

This describes one normally completed machine instruction, not the whole loop. There is one source and one destination observation; they need not be disjoint. Nothing assumes DF is initially clear or performs a new analysis of DF, memory values, aliasing, or loop bounds. The existing inline-assembly status, row anchor, branch, pagination, and rendering choices are preserved. SSE MOVSD, REP, address/segment overrides, and wider string moves do not match. No new decoder pass is performed.

## Reproduce

On Linux x86-64, use the same binaries from the build comparison, or first verify the installed shared objects:

- Tcl `libtcl8.6.so`: `209f61ff2bca70b84450e7e40f664efeb05f533b12e79b49a55da295e8150af9`.
- SoX `libsox.so.3`: `493e4e3ae2129373ebe188c6a72c3bdd7c354f24035ce66a7efcc12fd42f0b4e`.

```sh
dfa "$tcl" --explain=16ea90 --from=16eac0 --native-limit=8 --json --gpu=off
dfa "$sox" --explain=34c60 --from=34dc0 --native-limit=8 --json --gpu=off
dfa "$sox" --explain=403d0 --from=40480 --native-limit=8 --json --gpu=off
ctest --test-dir build -R '^native_paths$' --output-on-failure
```

The three comparisons intentionally use addressed ordinary fragments, not default function-entry pages. Independently disassemble near each `--from` RVA to confirm the original `A5` and the loop boundary. The compared targets were only read as static data and never executed.

## Result

The three addressed ordinary fragments show the note on the same physical instruction. At default page length, Tcl's original operation is on page 2 and SoX's `+34c60` example is on page 5; the SoX `+403d0` example was checked with the addressed fragment, not credited to any of the first nine default pages. This is not a first-page recovery, speed, or token claim.

The tracked `native_paths` regression covers CLD, STD, and unproved direction; body and single-row page anchors; separate SSE MOVSD; REP, address-size, FS, and qword negatives; and unchanged raw, Decompile, and terse behavior for the added note.

Final #28 comparison: the three fragment JSON replies measured **243→295**, **227→279**, and **218→270** bytes. Each gained one 52-byte inline note; removing it reproduces the baseline byte for byte. Raw, Decompile, and compact replies in the same comparisons were byte-identical.

- Candidate CLI SHA-256: `7e7feb24766e885c7e6a660ce04b21bad0b677f68505e34ae089e5cfb6044859`.
- Focused `native_paths` and `native_call_inputs` passed 2/2 (JUnit SHA-256 `630ac48eda9e94c2467541a5321e10bbdb504f86cd8d743686e30f11154e9e51`).
- Selected CPU tests passed 52/52 with no failures or skips (JUnit SHA-256 `6196064f0df264d933c361d662bc8ef0a44af0bcee660c611fafd15a5ab2cc43`). The 55 registered cases include three not run here: `analysis_gpu_on`, `gpu_decode_unit`, and `standalone`. The focused tests are included in the CPU selection and should not be added to that count.

The comparison used the same uncommitted GCC 14 compatibility shim for
both builds. It was a local Linux CPU run, not hosted CI.
The isolated change and its test can be reverted independently.

```sh
ctest --test-dir build -R '^native_(paths|call_inputs)$' --output-on-failure
ctest --test-dir build -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure
```
