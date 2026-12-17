# ABI: exact full-width Boolean return on the first explanation

## Why

Anonymous x86-64 ELF helpers in the distro Zstandard and LZ4 libraries already
produce a correct, typed return expression with `decompile`, but ordinary and
compact `explain` show only assembly. The inexpensive leaf evaluator already
knows the value. This change reuses that proof under the existing short-choice
cost allowance rather than raising the cost ceiling or scanning more of the image.

## What is proved

Only a successful leaf evaluation can certify a terminal `SETcc AL` whose
complete RAX value is the typed comparison (available at width 64, maximum 1).
There are no outstanding memory reads, no declared narrow ABI result, and no
new proof on an unvisited or recursive control-flow path. An AL-only answer,
AH write, unknown or nonzero retained higher bits, or a later flags change
does not inherit a stale comparison. The cached bit is reset with the leaf
result. This does not add a source-language signature.

## Reproduction and results

Run `dfa LIB --session-compact --gpu=off --json` and send `explain RVA`,
`decompile RVA`, `explain RVA`. The two queries below can also be run as
`dfa LIB --explain=RVA --gpu=off --json` (ordinary), with `--function-asm`
and `--asm` to inspect unchanged original evidence.

| Artifact and entry RVA | Expected complete value | First JSON line, including LF |
| --- | --- | ---: |
| `libzstd.so.1` `9ee0`, SHA-256 `2b6086dc619ad12d716a5a6a6cec162b7ff9a71bd772b1d07b51751c503afefd` | `u64(arg1) > u64(0xffffffffffffff88)` | 123 → 159 B |
| `liblz4.so.1` `124f0`, SHA-256 `67bf8b84af77e962e09be661944f7c61393c4806746734e36db9fbdaebc1de36` | `u64(arg1) > u64(0xffffffffffffffe8)` | 122 → 159 B |

Same typed results in ordinary and compact; re-query yields the same answer.
Explicit decompile and original assembly are unchanged. For the task of
obtaining the expression, the first answer is now sufficient; its standalone
JSON is larger but a separate decompile query is unnecessary. Bytes are not
tokens. No token measurement or broad recovery-rate claim.

Independent builds: GCC 14.2 `-O1` unsigned/signed threshold variants with
a final `MOVZX` unchanged; `-Os -fcf-protection=branch` produces both correct
typed threshold expressions. Independent two-argument GCC tests recover u32
equality, u64 unsigned ordering, i64 signed ordering (3/3), with three
high-bit/narrow negatives unchanged. Zig Clang 0.15.2 x86-64 `-O2` has
different frame/code, its six already-correct answers are unchanged. Four
separate raw-assembly regressions cover AH, prior tagged or unknown high bits,
and TEST overwriting an earlier CMP. Nine additional ordinary real-program
controls across liblzma, GLib, and libxml2 are byte-identical.

Linux CPU release, GCC14/CMake 3.31.8, same compiler-compatibility workaround on
both trees and not part of the product change:
`ctest --test-dir BUILD -R '^native_elf$' --output-on-failure` (1/1,
five registered fixture cases), and
`ctest --test-dir BUILD -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure`
(52/52). This does not constitute a Windows build, a GPU run, or a runtime
execution of any target.

A/B and A/A screening: interleave each pair and input on one pinned logical CPU.
32 fresh child processes per side and case, with 24 repeat queries apiece; time
fresh process launch through first complete JSON line and time each warm
command/response. System file cache is not flushed. Zstd cold p50/p95
1.625/2.695 → 1.669/3.014 ms, LZ4 1.542/2.061 → 1.530/2.126 ms. Warm p95
0.0170 → 0.0166 ms and 0.0176 → 0.0169 ms. The Zstd A/A cold p95
spread was 2.145–2.600 ms, and the unchanged GLib control showed larger
cold-tail variation. Do not interpret these as a latency gain or regression.

Risk: wider default pseudo-C selection can make an already-correct answer
longer; only the existing short expression allowance is used. Revert this
change alone to restore the previous choice. It does not depend on a new
compiler, public declaration, or optimizer-specific sample name/address.
