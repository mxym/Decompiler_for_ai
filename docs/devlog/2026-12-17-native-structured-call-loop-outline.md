# Native Explain: bookmark a late loop containing a direct call

## Change

The default complete-function Explain view can already bookmark a late CFG cycle. The existing proof stops at every CALL, so a real later loop with a call in its contiguous body may require several continuations before the backedge is visible. The new fallback considers an already structured loop only when there is no earlier outline candidate. It checks the original relative backedge, a contiguous same-owner route with no interior entry, and a physically selectable header row. A near direct E8 outside the owner contributes a normal CFG fall-through edge, not proof that the call returns. Partial, windowed, overlapping, split, alternate-entry, or switch-owned cases are ineligible; known no-return and unresolved transfers break the path. Original loop text and instructions remain in their existing order. As with an existing outline, the bookmark uses one displayed row, so the continuation boundary may move by that one row.

## Verified workflows

Use the normal or compact session, query the owner with `explain RVA`, and verify the new first-row anchor using `asm @1 1`. Repeating the ordinary paging workflow still yields the same body text after removing the outline.

| Stripped ELF | Owner and observed backedge | Old header / latch pages | First reply bytes excluding LF, normal / compact |
| --- | --- | --- | --- |
| SoXR | +d780: +d845 → +d800 (PXOR); physical E8 at +d817 | 3 / 5 | 260→302 / 260→302 |
| GSL | `gsl_bspline_calc_deriv` +77d60: +77e56 → +77e00 (MOVSD); physical E8 at +77e1c | 4 / 6 | 389→451 / 385→447 |

The full structured loop is not reproduced in the first reply; the new evidence is the exact backedge and verified raw header anchor. The SoXR transfer targets the existing sincos thunk; no claim is made about its runtime resolution. The first-page annotation does not infer a predicate value, signature, iteration count, or callee effect. It adds bounded bookkeeping to the existing scan; no latency or token claim is made.

## Controls and reproducibility

- Exact baseline #20 `1b31592c60f90949f239f1e6229e0d5664800464`, base `a1207927`; CLI A `a0b56770b80bec25df9adca36e9e65afcb03aa7dcc2b4c45e2293d0c25f5ce2e`, B `1724daa7ccc65f906e16240b4f611612c9ed871160dff50b8a8b86e67099e09f`. Exact patched B uses product plus tracked patch SHA-256 `f84c9e2563524ff7886e9c74d6cbbfc22bd8c989dc706a319f6b5ec9f17e786e`.
- SoXR ELF SHA-256 `9a4eaf0a939b7e96377bab1464b36a88cae334be5a9377c76204b240e965fbfa`; GSL ELF `87a9a67154abe9d63a6cd2c1acaf9312d93c6e70c30cd16edc37c111fc209bf0`. Validated both modes, full continuation body row parity, raw selected opcode, unchanged first scope, and exact explicit limit/raw-mode controls.
- zimg owner +19e90 has a real backedge +19f7b→+19f40 but its grouped setup entry shares the header address without owning its physical operation. It remains byte-identical; we did not relax the anchor rule. mpg123_add_substring +3afe0 contains a backward branch to shared RET +3b066, not a loop; its output also remains byte-identical.
- Tracked `native_rich_cycle_unit` controls cover a real physical call-loop edge, no-return, in-owner call, alternate interior entry, and a synthetic label with no physical header op. Three independent GNU assembler fixtures exercise a real out-of-owner E8 loop, an alternate interior entry, and a backward edge to a return; all six mode/fixture cases passed. The inspected ELF samples were not executed.
- Independent root verification repeated the frozen real and assembled checks. Serial selected CPU suite: 52/52; JUnit SHA-256 `88d22422d745ae2eea1f3fe24baafce4300545179340d21e5689c7be8f4a0fa1`.
