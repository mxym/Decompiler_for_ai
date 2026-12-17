# 2026-12-17 — BMI2 register-shift operand origins

## What changed

An explicit Origin query for a register-to-register `SHLX`, `SHRX`, or `SARX` result can now cite the prior physical definitions of the data and count registers. The original shift row stays at its original address. If only one definition is available, the other remains unresolved. The two operands are read before the destination is written, even when an operand aliases the destination; when both read the same physical version, report one row with both roles.

This is a reaching-writer result, not an evaluated shift, a source type, or a function signature. Hardware count masking (5 bits for a dword, 6 for a qword), dword destination zero-extension, and unaffected flags are unchanged. Source memory contents are not re-read. The proof is restricted to an owned, complete local graph and its already selected continuous predecessor history. It stops at control transfers, discontinuities, and the first potentially overlapping write; a partial or conditional write cannot be bypassed to reach an older full definition. It makes at most eight additional decode attempts in one shared backward pass, with no new graph walk or persistent cache. No latency reduction was measured.

## Reproduce

Compare base `76a26e2f` with the candidate, using GCC 14 compatibility builds. Baseline executable SHA-256: `268f71530273fe1ce644a9fa41652d3f877585e938912073813b82bf24038a35`. Candidate: `5fa9a1f6178795fa68a15d374e8d708fba3cd4a08f1e15233bc12560246ad0cd`. These commands inspect the libraries without executing them:

```sh
printf 'origin 628c,rax\nasm 6287 1\norigin 628c,rax\n' |
  "$DFA" "$ZSTD" --session --json --gpu=off
printf 'origin 98cee,r9d\norigin 53144,rax\nasm 98ce9 1\norigin 98cee,r9d\n' |
  "$DFA" "$JXL" --session --json --gpu=off
"$DFA" "$ZSTD" --explain=6180 --json --gpu=off
"$DFA" "$JXL" --explain=981f0 --json --gpu=off
```

Repeat the sessions with `--session-compact`. Use the following exact files and expect the following changes in ordinary and compact Origin JSON (bytes include the LF):

| File SHA-256 | Queried result | A → B | New evidence |
| --- | --- | ---: | --- |
| libzstd.so.1 `2b6086dc619ad12d716a5a6a6cec162b7ff9a71bd772b1d07b51751c503afefd` | `+628c,rax` | 103 → 195 | Count at `+6284`: `movzx eax, byte ptr [rax]`. This is the old EAX consumed at `+6287`, not the shift result. R8D remains unresolved. |
| libjxl.so.0.11 `744b133b96514aa4be6093450eac6ba775b20394a39932c8b75b0261078477f6` | `+98cee,r9d` | 105 → 186 | Data at `+98cdd`: `mov edx, 0x01`. The count R12D remains unresolved; distinct predecessors include a partial write. |

Raw assembly and default Explain were byte-identical on both files. Repeating each Origin query in its session produced the same result. The JPEG XL fragment with a partial extent at `origin 53144,rax` was unchanged.

The focused CTest run passed `evidence_views`, `native_origin_joins`, and `native_origin_slots` (3/3, JUnit SHA-256 `d8e1b79b434f01a52d1babbbb07635d27273cd0a972584a4eeb6d8d851e5ad75`); the CPU suite passed 52/52 with zero skips (JUnit `8fe2386149fbc374bc6541b26baf6365ea11a08470d97432e285eba0d072d0d7`). Independent GNU ELF checks covered a byte load supplying an aliased count, qword SHRX fed by dword zero-extension, an intervening CL write that must not recover the older full ECX as count, and unchanged alternate-entry and memory shift controls. The tracked fixture also covers a shared data/count register, legacy CL shift, and an over-budget NOP suffix.

## Direct-entry review and final validation

V1 was not sufficient for a second, local CALL entry into a shift. An unexecuted ELF fixture has an ordinary fall-through that sets EAX to 7 and loads ECX from a byte, but also an E8 at `+103c` that calls the same SHLX at `+102c` with EAX=100 and ECX=3. For `origin 1031,rax`, V1 gave the two fall-through witnesses in a cold query but not after Explain primed the graph. The baseline had no added witnesses. Treating all labels as alternate entries in V2 was too conservative: it misclassified an ordinary canonical-entry definition and removed JXL's genuine EDX witness.

V3 instead gives the optional Origin operation a one-bit gate from the existing Graph construction pass, using the known physical target of a call within the discovered instruction span. Such a call can enter without a graph predecessor edge; the new proof declines if any such target is possible in the body. This covers both the decoded and Explain-primed paths without relying on their differing transfer-label presentation. There is no extra graph traversal, source-value assumption, or call-target cache. The normal shift output, flags, original sites and ambiguity scope remain intact.

Final candidate SHA-256 `59c6104e34b78c752acb93838db4a43755a1aa40ee6ceda1131d87237fedc008`. CPU suite 52/52, zero skips, JUnit `add009c92628ad00665a01de70375d157db5bf273a998eed62947212f9bd7e8c`. The tracked ELF tests cover a call to the shift, a call to the canonical first writer, and a control whose call lands beyond the discovered span. The first two suppress optional witnesses and the control retains them, both in cold and Explain-primed sessions. On the two natural ELF files, all eight V1→V3 streams (ordinary/compact × Origin-first/Explain-first × two files) were byte-identical; the baseline→final sizes and the specific sources remain those in the table above. To reproduce the primed tests, prepend `explain 6180` for ZSTD or `explain 981f0` for JPEG XL in a fresh session before the first Origin query.
