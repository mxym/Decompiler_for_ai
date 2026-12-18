# Open the original caller page from a direct CALL row

Verified on #23 base `d386e206708fa201fca1d719b37c0c2671b70a0c` with the exact owner-interval candidate and registered regression (Debian 13, GCC 14.2.0, CMake Release / Unix Makefiles, `BUILD_TESTING=ON`, existing GCC14 compatibility shim only for this run).

## What was missing

Using `calls direct:CALLER` exposes physical E8 sites. Starting an Explain fragment at the selected E8 deliberately discards the actual entry state, guard path and earlier register setup. The existing `explain @N` instead canonicalizes to the ordinary function entry. Neither goes straight to a later ordinary caller page that already has the evidence.

- AVUTIL 59, SHA256 f68557ea26affa7f3a974feccefdf84c097aed8b695f132a6acb8cabc35077a2: `calls direct:62440` row 2 is +624c6, target +62100. `explain @2` on the old binary opens the ordinary first page; two successive next requests yield the original four physical values ECX=2, RDX=R13, RSI=RBX, RDI=entry.RDX at this second site. An explicit fragment at that exact E8 is bare. The physically separate +624ae call has different prepared values.
- Speex 1, SHA256 d1afb3cb87da8bfde6e2c47292e2c4a0292b6cf6be3876fc34548d6fe6c81237: `calls direct:a3e0` row 5 is +a584, target +3050. The ordinary eighth page already shows physical EDX=5 and RDI=entry.RDX. ESI is conditionally selected and is not proven by that old answer. The first page instead describes two different E8s from the other branch; their common target does not identify this row. Bare old `explain @5` returns the first page.

## Candidate and controls

In the existing normal or compact session, bare `explain @N` immediately following an owning `calls direct` result can select the ordinary page that already contains that E8. A different command consumes the typed page context. Raw RVAs, explicit LIMIT/SKIP/FROM, ordinary grouping, assembly row addresses and existing handler/outline anchors retain their current behavior. Creating the direct-call list does not build an Explain body for this feature.

Both bounds of the original ELF owner and the exact legacy near relative E8 are verified again against the decoded Explain body. The opt-in may compare up to 4096 already planned row references, including an exact inline action; multiple or missing matches, unsupported layouts, overlap or incomplete coverage preserve the old entry response. It causes no additional decode or callee proof. The current first-page boundary is computed by the existing code before any targeted selection, and the later selected page uses its ordinary absolute row offset. `next` then continues after it. Existing scope, control-flow facts, actual values, and sequential addresses are not recomputed, relabeled or widened.

Reproduce with `dfa ELF --session --json --gpu=off` and issue the calls command followed by the exact bare Explain above. Compare with a separate ordinary Explain followed by next to the same page. Repeat using `--session-compact` for the compact form. The real checker verifies the ordinary and compact pages, next, first/residual ordinary pages, old explicit fragments, and exact physical call rows. The registered synthetic ELF has two E8s to the same anonymous function carrying 11 and 41 on different ordinary pages. It also exercises an error and raw, explicit fragment, limit, and assembly controls. All verification is static; analyzed programs are not executed. This is a navigation change, not new argument recovery, dynamic reachability, or a latency improvement.

## Results

- AVUTIL: the ordinary third page is reached directly after the call list, in both session modes, saving two intervening `next` requests relative to the old bare anchor workflow.
- Speex: the ordinary eighth page is reached directly in both modes, saving seven intervening `next` requests. The physical E8 reaches a PLT thunk; the change does not resolve its runtime implementation.
- In all four real checks, the following `next` still returns the original continuation. The direct list, normal first page, and explicit origin-losing fragment are unchanged. Independent review on a third project agreed with the ordinary page, without confusing a different physical call to the same target; stale, explicit, raw, and continuation controls were unchanged.
- The selected CPU suite passed 52/52 with zero skips. Candidate CLI SHA256 `4ee70f7bca7dd3c9de1c20f1184f72dcc8d2e0a8d333769750a87f89fb02957a`; CTest JUnit `6fc0330119e5300c311c720a165125e77b70460eb612e00616f17e255bb01c37`; two-project checker log `1092701a15a4bb70ca7450051da18df86c952153fcbe890d9e41a5fb213c380a`. These checks do not measure latency, aggregate recovery, or GPU behavior.

## Task-level measurement

Across 32 paired fresh-session runs per case, measured from sending each command to receiving its complete LF-terminated response, with the preceding `calls direct` list warming the session. Only the post-list requests needed to reach the same original evidence page are included below, on this machine:

| Case | Post-list requests A → B | JSON bytes A → B | Median A → B | Empirical P95 A → B |
| --- | ---: | ---: | ---: | ---: |
| AVUTIL | 3 → 1 | 889 → 391 | 0.570 → 0.525 ms | 1.869 → 1.789 ms |
| Speex | 8 → 1 | 2750 → 379 | 0.911 → 0.685 ms | 1.440 → 1.074 ms |

The plain list-plus-Explain controls retained the same bytes; the post-list median differences (+0.077 ms and +0.023 ms) were within observed noise. The sampled RSS was 10624 KiB for each version. These are measurements of two navigation tasks, not evidence of fewer internal analysis passes, population tail latency, memory neutrality, or tokenizer savings.
