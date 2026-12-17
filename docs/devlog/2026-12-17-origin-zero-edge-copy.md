# Origin: an exact zero value on a copy's incoming edge

A reaching definition tells us which instruction wrote a value, but not always what that value was on the path to a copy. Keep the original definitions and report a zero constraint only at the qualifying copy. This is not a new write, a function signature, or a claim about a callee's unconditional return value.

## Evidence and implementation

Debian libogg (`libogg.so.0`, SHA-256 `642a3280273c5ecd8e1ff6c58c9fac3bffc1da41b878c9362473f59174937f77`), `ogg_stream_reset_serialno` at RVA `0x3940`: `TEST EAX,EAX` at `+0x3952` and `JNE` at `+0x3954` split the result of an unresolved PLT call. Only its equality edge reaches `MOV R12D,EAX` at `+0x3959` with the tested EAX version intact. The other path writes `0xffffffff` at `+0x3978`. Both still reach the final copy at `+0x396b`; the second PLT call does not have a proved EAX value.

Reuse the old bounded first-write and predecessor scan. Require the complete nonoverlapping CFG, a unique qualifying incoming edge, distinct conditional successors, and a full matching 32-bit self-TEST or compare against zero immediately before the branch. A write to the demanded register slice or an opaque prefix invalidates the proof. Retain the old source rows and assumptions. Use only leftover budget after original sibling collection; do not change its search order, credit, or reachability. The branch and comparison are identified on the original copy line, not emitted as writers.

## Reproduction and verification

On a built CPU DFA, send `origin 396e,eax` to `dfa libogg.so.0 --session --gpu=off`. Use the same library and CPU settings for both revisions. Only the original `+0x3959` row gains `eax=0 on edge from +0x3954 (compare at +0x3952)`; the real JSON receipt went from **224 to 274 bytes**. The other definitions and scope remain unchanged. Default Explain and raw assembly were unchanged, and the same-session repeat produced the same answer. The independent libimagequant multi-predecessor negative was byte-identical. AOM and FLAC retained their separately frozen origin results in the integrated check.

Registered regression: `native_origin_joins`. It checks the original writer RVAs, edge polarity, a narrow overwrite, and cold versus after-Explain answers. The independent matrix checked **15** cases: **14** byte-identical, including **three straight-line cases outside this join-only scope**, and one common-RET case in which only the proved guarded MOV gains the note while its sibling MOV 7 stays unchanged. Do not count the straight-line cases as improvements or claim that a common RET has a unique value.

Standalone candidate: **4/4** directed checks and **52/52** CPU checks (binary `90debc8e…`, full-suite XML `b7c61abd…`). Integrated #24 tree plus this change: **52/52** CPU checks (binary `1c3211ef…`, XML `32e3d5c0…`); all 15 matrix outputs matched standalone candidate output and the four real-library receipts matched their frozen candidate counterparts. Samples were statically inspected, not executed. No latency, token, or default-explain recovery claim.
