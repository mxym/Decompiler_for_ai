# Preserve an entry XMM source through a GPR round trip

On the installed GSL 2.8 ELF (SHA256 87a9a67154abe9d63a6cd2c1acaf9312d93c6e70c30cd16edc37c111fc209bf0), the ordinary `gsl_hypot` answer correctly exposes two nominal `gsl_isinf` calls. At +21f1c5 XMM0 carries its original low qword. At +21f1e5 the same call slot instead carries the original low qword of XMM1, via `movq r14,xmm1` (+21f1b6) and `movq xmm0,r14` (+21f1e0). R14 preservation across the first PLT call requires the existing SysV callee-save assumption; it is not a proof of the target's body. This difference is visible through the machine instructions, but before the change the second Origin answer stopped at the capture and required another Origin query at +21f1b6 to identify the entry vector source.

The call-result controls prove that +21f1cc and +21f1ec separately consume EAX from +21f1c5 and +21f1e5. The nominal same-library `gsl_isinf` export returns zero for values not ordered above DBL_MAX after clearing the sign, otherwise returns +1 or -1 from the original sign. The calls use a dynamic JUMP_SLOT; the caller's Origin is right to leave the callee result unresolved. The numeric routine's remaining path independently computes a scaled square root, and its normal zero shortcut and infinity arm are separate. Do not count those ordinary continuation pages or this nominal callee inspection as gains from the origin patch.

The candidate accepts only an exact legacy MOVQ low-qword round trip whose original GPR scan delivers the physical source version unambiguously. It verifies a short, contiguous already-chosen entry span before that capture without launching a nested Origin or callee analysis. Overlapping vector writes, calls or control transfer before the capture, ambiguous restore, incomplete histories, non-full-width moves, and other lane demands preserve the old answer. The added row is about an entry bit range, not a source-language type or whole signature.

```sh
"$DFA" "$GSL" --explain=21f1b0 --json --gpu=off
"$DFA" "$GSL" --origin=21f1c5,xmm0.f64 --json --gpu=off
"$DFA" "$GSL" --origin=21f1e5,xmm0.f64 --json --gpu=off
ctest --test-dir build --output-on-failure -R '^(evidence_views|native_origin_joins|native_origin_slots)$'
```

Original affected Origin response had the two real transfer rows, the known-path scope and the SysV callee-save caveat. Original tracked fixture prototypes were run by having DFA read a deterministic PE from a memory-backed descriptor; the PE was not run. The two positive shapes stop at the original MOVQ capture in the old binary. The controls cover 32-bit MOVD, upper-half or partial demand, overwritten vector or GPR, call before capture, and volatile register overwritten by a direct leaf. The candidate passed all three selected suites (`evidence_views`, `native_origin_joins`, `native_origin_slots`; none skipped) in its separate a120 GNU14 compatibility build. The three standalone B commands above read the original ELF only, exited zero, and emitted no stderr:

| Evidence | Before | After |
|---|---|---|
| Second call's XMM0 low qword | Two MOVQ rows, 184 bytes | Same two physical transfers and entry XMM1 low-qword source, 231 bytes |
| First call's XMM0 low qword | 130 bytes | 130 bytes, identical |
| Ordinary first page | 345 bytes, next_skip=12 | Identical bytes and cursor |

Removing only the new entry row from the second answer reproduces the original JSON bytes including LF, with the same SysV callee-save caveat. This avoids the one follow-up entry-source query for that call on this ELF; it is not default argument recovery, proof of runtime binding, or a performance improvement.
