# Origin: zero upper bits across a partial-register join

The explicit Origin view lists the actual writers reaching a use. A low-byte write does not erase the higher bits. A complete predecessor proof can report their common zero bits without replacing its original writers or guessing the value of a status bit.

## Reproduction

Use `libmpg123.so.0` SHA-256 `b5963c5d72f19d4c86010150277a9630a13ce784b4f8af27659b66b69b25b3b8`. Run `origin b153,rax` in `dfa libmpg123.so.0 --session --gpu=off`. In `mpg123_getvolume`, one path reaches the use with complete zero from `+0xb138`. The other has complete zero from `+0xb13f`, a compare at `+0xb141`, and a low-byte SETNE at `+0xb148`; EAX zeroing cleared the entire RAX, and SETNE writes only AL with zero or one. The executed predicate value remains unresolved.

Standalone candidate output retains the two original writer rows byte for byte and adds only `rax bits 63:1 known zero` to scope, keeping `additional sources unresolved`. The raw JSON receipt grows from 204 to 230 bytes. Ordinary Explain and raw assembly are unchanged, as is the repeated Origin answer within each revision. This is a value constraint at one explicit use, not a default answer, a source type, a table value, or a performance claim.

## Regression and boundaries

The predecessor walker meets only structured zero-bit facts from the existing bounded paths. The original writer/unknown results are emitted unchanged. The same block's already charged suffix can demonstrate an exact full-width zero before a low-byte SETcc. A conflicting write, opaque transfer, incomplete CFG or budget, or unsupported context cannot establish the mask. No extra predecessor graph walk is added.

Registered `native_origin_joins` has a zero/boolean join and three distinct negatives (known nonzero high bits, unknown high bits, and SETcc AH) with cold and after-Explain checks. Independent negatives compare old and candidate full JSON: an intervening AH overwrite, a preceding zero outside the 128-instruction block history, and a six-arm join that exceeds the original 512-instruction shared predecessor budget. All are byte-identical (202, 202, 396 bytes respectively); in the last case only the five disclosed partial writers remain, with the original budget warning.

Standalone targeted gate: 4/4 (binary `27b7fa05…`, JUnit `17d2b209…`). Independent comparison receipt `41a12650…`. These results are for static analysis only; no target program was executed. The integrated branch requires its own gate.

## Expanded CPU gates

Selected CPU tests (standalone and two GPU checks excluded; not hosted CI) passed 52/52 both on the original independent product and on exact draft #24 head `8c092bc618d2cc78ab15212e2e972e081b85ccae` plus this follow-on. Independent CLI `27b7fa057b681c71d4e13f40b88eba648b31fa9d651ce4d6e672c164dac43b13`, JUnit `71317d7f244310a0563fcd1bbbda3ec6e0b8b78b17fa9ee2ea9c08c0f88ddb6d`. Exact draft composition CLI `20503f4151a04211371fe196bfed89995bc23074060e185368f83e9b9d4f91b8`, JUnit `904d505ea256d6c7dce70d2373627c23c0ffd689fb27c96ba6f057084f57dedd`. Both genuine mpg123 and earlier libogg replies matched their isolated validated references. The three budget/alias negatives and the 15 existing scoped libogg controls also matched exactly.
