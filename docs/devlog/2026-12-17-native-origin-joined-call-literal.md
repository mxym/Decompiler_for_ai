# Trace an exact caller-frame reload through a direct call

A PROJ numeric metadata routine has two branches that reload the same frame coordinate after different physical calls to one small local callee. A separate path with a unique history already showed the 64-bit literal store, while the path whose earlier frame traversed a loop join stopped at “stack value unresolved.” The local history alone did not establish that the byte range was owned by the current caller.

V1 is an explicit Origin pilot. It adapts the existing bounded stack predecessor/frame-merge analysis and the existing exact direct-callee literal receipt. The immediate call/reload form is only a way to select one candidate. The actual proof still requires a verified entry-rooted caller frame, exact m64 coverage, one true callee store and the original caller-owned slot. A branch merge keeps each original reload and distinct caller instruction anchored; it does not add a global “all paths yield the same value” assertion. The existing barriers for other calls, writes, missing ancestry and unresolved bytes are not removed. This V1 is not a release decision.

## Reproduction

Use deployed libproj.so.25 (SHA-256 `8290d3e1116139cea04d2e74336aa077d8974f3e3c285e1a2420c1f210973fa4`). In a session, request `origin 351168,r15`, `origin 3511e4,r15`, `origin 350441,r15`, and `origin 350474,r15`. Repeat the first after ordinary Explain and assembly queries of caller +0x3503c0.

- The formerly unresolved +0x351163 reload now reports 0x3a from +0x346e84, with its original CALL +0x35115e. The cold and repeated normal JSON replies are 154→211 bytes before LF.
- The +0x350474 join keeps both original reloads. The two anchors distinguish calls +0x350462 and +0x35115e even though the proved callee write is the same. Its measured ordinary-session JSON line is 169→324 bytes.
- The old standalone positive (+0x3511df, 0x3a) and the different target's +0x350439 reload (0x62) remain unchanged. The recorded ordinary Explain and raw assembly responses are byte-identical. These are static path witnesses, not claims that a particular branch ran at runtime.

The exact V1 build `4b33709c9af2acce211505253f5fb62b068323eee72aa01bbc2e0363e52cec7c` passed 52/52 CPU tests with JUnit SHA-256 `eaba9f82384c56339f8498e005ec197f4ae6f29323f444e45752dbcbb07b79b2`. Independent stripped ELF controls covered two owned positive cases and six negatives: different slot on an alternate arm, outside frame, newer overwrite, narrow callee store, overlapping double store, and wrong slot. A separate same-bucket cache control alternated two different call sites and literals five times in ordinary and compact sessions without cross-contamination. Gapped controls are intentionally outside V1.

## Request latency

On this one cloud run, interleave A/B for 40 cold single-request sessions and 256 warmed round trips per build and site, measuring send-to-line completion. The new answer at +0x351168 had cold median/P95 of 4.267/6.067→4.346/5.709 ms and warm 0.0241/0.0806→0.0315/0.0893 ms. Existing +0x3511e4 had cold 4.954/7.987→4.535/5.469 ms and warm 0.0243/0.0952→0.0263/0.0872 ms. The unmodified control moves noticeably across the cold sample, so these figures are a point measurement, not a speed claim. The new explicit route can pay the existing predecessor budget; ordinary output remains unchanged. No target ELF was executed.

## Follow-up: select the actual write barrier, not the adjacent instruction

V2 resolves the first unknown write for the demanded bytes, rather than requiring the instruction immediately preceding the reload to be a CALL. It checks at most eight decoded instructions in the reload's original block. The existing stack transfer and reverse write test must identify the same exact direct CALL without any intervening overlap, unknown write, or change of the tracked stack pointer. The new explicit route only publishes a true callee receipt, not an unrelated local writer or entry-frame input.

Exact V2 analyzer SHA-256 `7d5f69807886332409b65aaa1aeaa3a11f245f26212577540e8987f8edd0d36c`. Independent 16-case static ELF comparison, in both normal and compact sessions, retained all ordinary and raw replies byte for byte. Five cases showed the original load with its own callee store and CALL address: two immediate forms, NOP gap, independent 32-bit register write, and disjoint m64 stack store. Eleven Origin controls were byte-identical to A. They cover an overlapping byte, irregular SP history (including restore), unknown-address write, an intervening different CALL, conditional overlap, and the prior ownership and width controls. Full response-stream SHA-256 `243d553b9e8fcf7f3f7e7cfffdfb20d76948151fc3e2ab1edd1cab874c148614`→`9329d228dd3a6fbe25edbec306775bf97421e188736517ad0757cfa20ec15907` in each mode. The five-query collision streams remained identical to V1. V1 latency above is not a V2 performance measurement.

A separate repository-native FDE fixture passed eight cases in V2, with cold, warmed Explain→Origin and repeated answers equal after decoding compact scope references. The original A fails the adjacent case and V1 fails the gap case. This test does not depend on an installed compiler or execute the analyzed ELF.

### Final V2 gate

With the already-published #24 parent as A, V2 reproduces the PROJ V1 exact output in both normal and compact, including the two distinct reaching CALL addresses at the join. Raw and ordinary remain identical to A. The independent registered suite passed 52/52 selected Linux CPU tests: CLI `7d5f69807886332409b65aaa1aeaa3a11f245f26212577540e8987f8edd0d36c`, JUnit `9af9cac712c1d89ce014316d3e4ff950ce12c5c0b682a8526f8d1a73cfd836d6`.

In matched A/V2 explicit Origin smoke timings (24 new-process pairs, 256 repeated commands; median/P95 in ms), the affected query was 3.9992/4.6979 → 4.0900/5.3249 cold and 0.0238/0.1120 → 0.0386/0.1103 warm. The existing positive varied more across its controls. This records the bounded optional query cost, not a speedup or default-mode regression conclusion.
