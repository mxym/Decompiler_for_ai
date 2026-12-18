# Follow a direct-call selection even when ordinary Explain folds the result

Live #23 base d381b287367dae6d1d86e9e427c88b3e1b1e4ceb, linked baseline SHA-256 daf62046f425925b462009ff9cb2319568ac4b2a07dc1ab547760637dac40414. Product and tracked patches apply on the exact source, GCC 14 syntax passes with the normal private build-only compatibility shim. No linked candidate result yet.

Previously the call-site page chooser matched only the original operation pointer. An already selected projected expression stores a text alternative, so an exact visible direct E8 could have no match and return the owner page without the requested call. The rework carries the decoded original E8 RVA alongside the selected alternative. It must pass the existing direct instruction, owner, unique row and page eligibility checks. It does not re-parse text, use the callee address as the key, rerender the selected expression, change normal page sizes/metadata, or restore values. It keeps scoped selection and the existing absolute next cursor. No change to raw, Decompile, ordinary unselected, explicit address/fragment/limit or expired-selection behavior.

| real input | reproduction after starting a fresh session | selected call in original ordinary pages |
| --- | --- | --- |
| libwavpack.so.1 f3ec334f8b40e90af42120a52f06372b917e166b0564aaa9dae00dce8b779fb9 | `calls direct:15940` then `explain @1` | E8 +1596d→+134c0, exact projected EAX conditional on page 2 |
| libbz2.so.1.0 c630f057efedc12f848710d71f40283895591e5b4608539f387895c64e0553da | `calls direct:e8a0` then `explain @2` | E8 +e98d→+2170, exact +e992 EAX→R12D projected copy on page 3 |

Both baseline selections erroneously reply with the first page. Same already-planned evidence takes 2/3 follow-up queries after the list today; expected one after repair, pending measured B. Tests compare exact pages and absolute continuation, including normal and compact explanations, raw/decompile and expired or explicit selectors. The new registered fixture has projected calls to the same target on pages 1 and 3, with actual distinct inputs 11/41 and distinct original E8 RVAs +1009/+1083. Exact existing A reproduced the failure and preserved controls. Analysis inputs were not executed. This is navigation, not added call arguments, shorter engine work, or a token or speed claim.

## Exact linked #23 result

The staged #23 candidate (baseline head d381b287, linked B 0a071434…) passed 52/52 selected CPU tests (JUnit ccc5c6c7…), including the registered same-target/wrong-site test. Separate real comparisons test the existing session sequence `calls direct:OWNER`, then `explain @N`, against the old owner page reached with repeated `next`. The selected page remains the original typed Explain page, and its next cursor remains the original absolute continuation. Raw assembly, explicit fragment, forced limit, stale selectors, and ordinary owner pages keep their previous behavior. In the generated fixture two real E8 instructions target one helper but carry distinct values, and the selected later line cannot match its earlier sibling.

- WavPack `calls direct:15940; explain @1`: physical E8 +1596d, projected conditional row on old page 2; 2→1 after-list queries, 563→249 ordinary JSON bytes and 493→249 compact.
- BZip2 `calls direct:e8a0; explain @2`: physical E8 +e98d, original EAX-copy row on old page 3; 3→1 after-list queries, 1011→396 ordinary JSON bytes and 931→392 compact.

Response totals exclude the unchanged list and the CLI line terminators. This is navigation to existing evidence, not new argument recovery, control reconstruction, or a timing claim. The candidate applies only to an explicit bare selector following a qualified direct-call list; it does not recover projected rows by matching text or by treating distinct sites with the same target as interchangeable.

Independent holdout: libsamplerate's `calls direct:1d10 16` then bare `explain @2` with `--native-limit=8` lands on the original +1d87 call's third page in both modes. The first same-target call, explicit limit, stale selector, malformed argument behavior, raw E8 and absolute continuation stayed as before. A second independent GSL two-call holdout already navigated correctly and remained exact. The linked Linux CPU JUnit SHA-256 is `ccc5c6c79363ef5e8d602b6d9cf82a074dfbc31a995e4ae9f25787b85b204599`. Run the registered suite with `ctest --test-dir build -R '^native_query$' --output-on-failure`.
