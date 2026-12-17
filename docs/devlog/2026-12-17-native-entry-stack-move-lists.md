# Native Explain: entry-stack coordinates for grouped moves

Ordinary Explain can now express a grouped run of stack loads relative to function entry when every load already has an independently verified coordinate. Previously the group used the adjusted RSP even when the same evidence produced entry-relative coordinates for neighboring standalone rows. This change identifies the original effective addresses; it does not recover parameter types, ordinals, or entry-time memory contents.

## Implementation

The final ordinary renderer reuses the existing physical-read ledger for an already-selected MoveList. It checks each original MOV and its exact RVA, an m32 or m64 RSP-relative read, the same verified frame adjustment across the list, and an exact ledger match at every position. A missing or incompatible entry leaves the whole list unchanged. The analysis budget, row grouping, register order, and pagination rules are unchanged. Compact Explain, raw assembly, and Decompile do not use this replacement.

## Tests

Compared unmodified #26 head `94f2955194684ec9711c7da8fc67128ced6e64bd` with the candidate on the same x86-64 SysV ELF files:

| Deployed library and entry | Original physical loads | Grouped RHS, before → after | Ordinary first JSON bytes |
| --- | --- | --- | --- |
| CFITSIO, `fits_quantize_float +110be0` | m64 at `+110c0b/+110c13/+110c1b` | `[rsp+192..208]` → `[entry_rsp+8..24]` | 349 → 352 |
| LAPACK, `cgetsqrhrt_ +7ccc0` | m64 at `+7ccde/+7cce6/+7ccee/+7ccf6/+7ccfe` | `[rsp+208..240]` → `[entry_rsp+8..40]` | 328 → 331 |
| GSL, `gsl_multilarge_nlinear_eval_df +14e020` | m64 at `+14e02b/+14e030/+14e035` | `[rsp+32..48]` → `[entry_rsp+8..24]` | 288 → 293 |

The verifier checks the original registers and load sites, requires only the coordinate change in the ordinary first reply and its warm repeat, and compares continuation, raw function assembly, and Decompile replies byte for byte. All corresponding compact session replies were byte-identical. These are JSON byte counts, not token counts or speed measurements. The analyzed libraries were not executed.

Registered `native_elf` regression cases cover ascending m64 and m32 lists, descending m64 loads, mixed local and entry slots, an unknown intervening call, and a different base copied from RSP, as well as raw anchors and successive page cursors. The selected CPU gate passed 52/52; this is not a GPU or cross-platform result.

Reproduce the tracked test with `ctest --test-dir build -R '^native_elf$' --output-on-failure`. For deployed libraries, use `--session` with `explain <entry>`, `next`, `asm <entry>`, `decompile <entry>`, then repeat `explain <entry>`; repeat the same sequence with `--session-compact`. The real-case runner records the full fixture hashes and checks the raw read RVAs.

- Baseline CLI SHA-256: `419865c400a081dcfdd9c18df2398f9a27051aadab1a475f4c350795ef9fcc3b`
- Candidate CLI SHA-256: `3ec9650360eddf6cf2abf54570a50c294407a57b9d1d45fd15d0741df4bb6578`
- CPU JUnit SHA-256: `920fe974903abcebb3ea9ac2f9e27c024337ae54cfeb6dd308a57f1c1b5d88ef`
