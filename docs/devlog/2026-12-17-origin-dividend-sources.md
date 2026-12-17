# 2026-12-17 — Show the sources of the low dividend in explicit Origin

A shallow Origin query already separated the low dividend, high dividend, divisor, quotient and remainder. In two real ELF libraries it stopped at the ADD or LEA defining the low dividend, so finding that expression's inputs required a second Origin request. The candidate adds those reaching sources to the explicit query without replacing any of the original roles or claiming a computed result, a source type, or recovered function arguments.

## Reproduce

Use CPU mode and session JSON with these exact libraries. The comparison base includes the BMI2 direct-entry fix, not the earlier all-label gate. Candidate SHA-256: `bae968219e75c7976b93feeb2d5eb2040ccea5e0a9e7b53e42d91243d32026a6`.

```sh
printf 'origin c62a,eax\norigin c62a,edx\nexplain c610\nasm c610 6\n' |
  "$DFA" "$SPEEX" --session --json --gpu=off
printf 'origin 28a73,rax\norigin 28a73,rdx\nexplain 28a20\nasm 28a20 5\n' |
  "$DFA" "$GMP" --session --json --gpu=off
```

Repeat with `--session-compact`. Ordinary and raw disassembly rows were byte-identical; explicitly relocating the query just to the low ADD/LEA via `--from=c624` or `--from=28a69` was also unchanged.

| File SHA-256 | Real evidence | Quotient A → B | Remainder ordinary A → B | Remainder compact A → B |
| --- | --- | ---: | ---: | ---: |
| libspeexdsp.so.1 `1807fc27993c37d92c7e802baf1829f812f80ed4a4ef635411958012cdfffd56` | ADD `+c624` now shows `+c614/+c61a/+c61c` and the old EDX chain `+c620/+c622`. The actual high-half write is the later `+c626` XOR. Physical `+c617` is one read serving divisor and dividend RHS. | 333 → 664 | 334 → 665 | 281 → 612 |
| libgmp.so.10 `d15e1585c6c267296459570c8ac217ca9123044bcd4e896d2f686b32333445d2` | LEA `+28a69` gains its old RDX index `+28a49`, not the later `+28a6e` XOR. The same `+28a65` RCX definition serves divisor and dividend base, without repeating that read. | 385 → 465 | 386 → 466 | 333 → 413 |

Sizes include LF; quotient sizes are identical in ordinary and compact sessions. The original unresolved scope remains because the entire value computation is not independently closed.

## Guard and tests

Only an exact unsigned register-divisor request uses this optional evidence, in an owned, complete graph and an ordered predecessor history of up to 24 instructions. It declines a possible same-body direct CALL landing, including a call that enters the ADD or jumps straight to the instruction being queried. The already existing graph pass provides this gate. The optional check can re-decode up to 24 supplied history instructions and run two existing shallow operand traces before the actual defining ADD/LEA; no new CFG traversal, stack model, callee proof or timing claim. The role deduplication keys off the same physical definition in that history. A new write to ECX between the numerator calculation and DIV must keep the older and newer versions distinct.

Focused CTest passed 4/4 with zero skips: `evidence_views`, `native_integer_division`, `native_origin_joins`, `native_origin_slots`; JUnit SHA-256 `a9370d952845a25929adcb6e205f019f34513497b53f7d3785d3409a53f6b2cb`. The tests preserve signed IDIV, memory-divisor, self-subtract, narrow output limit, and the two alternate CALL entries. Independent libsndfile `+16ae5` signed quotient/remainder retained the original exact rows. Default Explain does not pay this extra work or gain any new evidence. No runtime targets were executed.

Integration check: the reconciled existing PR #24 branch with the BMI2, unsigned DIV and scalar-spill proofs passed the selected Linux CPU suite 52/52 (zero skips). CLI SHA-256 `6597e6335970a97e30477b070c73cb4440e62d88404149759894865496c4a991`; JUnit SHA-256 `0bd41e1776898d9d6c2390826c44ac67c8cce14030a33eefb73cbb2a016d5951`. The frozen real streams reproduced the isolated answers. This was not hosted CI; the build-only GCC 14 compatibility shim was not committed. No Windows, GPU or standalone packaging result is claimed.
