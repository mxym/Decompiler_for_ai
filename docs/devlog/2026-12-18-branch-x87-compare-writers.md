# Explicit Branch: possible x87 comparison writers

## What was missing

The explicit `branch` query showed an original Jcc and its architectural flag test, but not the x87 comparison that could have written those flags. For example, GSL `gsl_matrix_long_double_max_index` at +11eb22 shows JP reading PF; +11eb20 is its adjacent FUCOMIP. libgcc `__mulxc3` has two normal-path FUCOMIP producers followed by FSTP and JNBE. The ordinary body, raw encodings and branch targets need no rewrite.

## What is safe to report

Legacy FCOMI, FCOMIP, FUCOMI and FUCOMIP can write the tracked integer compare flags CF, PF and ZF. However, an unmasked x87 exception can leave the previous outcome flags intact, and #MF delivery may be deferred until a later waiting instruction instead of the intervening integer Jcc. The [Intel opcode description](https://intel.github.io/SDM/instruction/FCOMI-FCOMIP-FUCOMI-FUCOMIP.html) and [Intel SDM Vol. 1 §8.7.1, Native Mode](https://cdrdv2-public.intel.com/825743/325462-sdm-vol-1-2abcd-3abcd-4.pdf#page=236) distinguish these cases. Seeing an adjacent comparison or falling through to Jcc is not proof that EFLAGS changed.

The candidate adds **conditional** compare evidence to the existing explicit-Branch scan. Its comparison outcome is labeled only for the fully covered single candidate, and only if the comparison updated those flags. It preserves the original unresolved prior-flags alternative and original scope text. If a separate concrete writer is already known, it remains first even at a short output limit. It does not claim surviving ST values, masked exception state, or that a trap could not occur. The payload is the original producer line and Jcc outcome, not a synthesized floating comparison or stack transition. Other query modes and the scan's bounds are unchanged.

## Reproduce

```sh
printf 'branch 11eb22\nbranch 11eb35\nbranch 11eb2f\n' |
  dfa /usr/lib/x86_64-linux-gnu/libgsl.so.28 --session --json --gpu=off
printf 'branch 6774\nbranch 6784\n' |
  dfa /usr/lib/x86_64-linux-gnu/libgcc_s.so.1 --session --json --gpu=off
ctest --test-dir build -R '^evidence_views$' --output-on-failure
```

The existing stride/stack cases are separate. Here +11eb22/+11eb35 are expected to retain the original PF and CF/ZF branch lines and show possible +11eb20/+11eb33 writers. At libgcc +6774/+6784 the possible writer anchors are +6770/+6780; do not discard the intervening FSTP or turn it into an exception-mask proof. The real checker compares these sites in both modes and orders against exact first branch lines, scopes, raw, Explain, Guards, Origin, and repeat. GSL +11eb2f and libm +3f7f8 remain the original integer-writer controls.

The portable registered fixture is a static PE byte container. Its normal no-pop/pop instruction families and a real intervening FSTP are paired with a non-I FCOMP, integer TEST overwrites, and a two-writer join at both full and short output lengths. Three additional inputs have FNINIT with empty tags, then default masked invalid, literal unmasked FLDCW 0x037e, or unknown FLDCW. A prior CMP EAX,EAX gives CF=0; a masked stack-invalid compare can establish unordered CF=1, while the unmasked case can leave CF=0 for the branch. Their expected analyzer output retains the old unresolved alternative; the tool does not execute the fixture or try to infer any of these control words.

Current preceding draft #24 `b616439f` (indexed tree `621379348b7c4019be37f8e27082045953ce1523`, baseline CLI `5d1c989a1dd0851f589deaa7a2aec1f3e1d61f964fd7754dbd927a2cd06d0b2f`). Candidate and registered test have exact index-apply checks; both product translation units pass GCC14 syntax-only. Baseline positive omissions and the three counterfixture physical instruction anchors were verified statically. Linked V2 real, independent and full CPU regression results should be recorded after they complete. No native Windows/GPU execution, runtime performance or ordinary-body recovery is claimed.

## Exact combined validation

With the conditional float-Origin draft as the base, the exact Linux
CPU Release build passed all 52 selected tests, including the tracked
`evidence_views` portable fixture. The A/B checks cover 16 real
query/mode/order combinations plus four unchanged control streams in
GSL and libgcc, and 16 independent fixture positives, six negatives,
and two mixed-writer scopes. Raw assembly, Explain, Guards, and Origin
controls were unchanged. The older unresolved note is retained in every
conditional answer. No inspected code was executed.

Exact tested DFA SHA-256:
`8c12cbe71ac5448dcfafa4cdf11554dab0d127ea27c8c59cb570008bfbf81baa`.
JUnit SHA-256:
`92db10eccbbb54304cd4a36b692652b6cd428f22c86532ac03f92a97989ae83d`.
