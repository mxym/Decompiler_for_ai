# Focused direct-call pages and prior register copies

A focused direct-call explanation can land on a later normal page while the instructions preparing the call remain on the preceding page. The selected call can show the reaching copy's physical destination, source register and copy RVA, without pretending to recover the value held in that source at the copy.

## Real reproduction

Use read-only liblz4.so.1, SHA-256 `67bf8b84af77e962e09be661944f7c61393c4806746734e36db9fbdaebc1de36`, with DFA in JSON session mode and GPU disabled. Send `calls direct:8070 12`, then `explain @1`. This selects the exact call at +80b7 to +73e0. Before the change, the selected page shows RDI, RSI and R9D, but the copies for RDX, RCX and R8D are on the earlier page. The changed call carries `[prior rdx=rsi@+0x80ae,rcx=rdx@+0x80ab,r8d=ecx@+0x80a8]`. This answers the copy-location question with one selected-page query instead of that query plus re-opening the entry page. It does not answer what those source registers contain; a value-origin question may still need another query.

The isolated V0 validation passed in both session modes, including exact old list, normal entry and next, different selected site, explicit fragment and raw instruction output. No target execution, runtime effect, general ABI recovery, or performance claim.

## Scope

Only the existing focused-call path for a later page can append a suffix. The copies must already occur as separate original rows immediately before that page, reach the exact selected call without a competing write or alternate entry, and match widths from the existing physical call layout. The pilot uses at most eight already planned earlier rows and eight already decoded operations; it does not decode new instructions, change page size or claim source-level parameter indices.

The V1 port on exact #23 parent `06adf460` admits contiguous decoded one-byte, operand-free NOPs within the same eight-step bound. Linked candidate SHA-256 `daf62046f425925b462009ff9cb2319568ac4b2a07dc1ab547760637dac40414` passed all 52 existing CPU tests (JUnit SHA-256 `023f9b587c72c0c54af9933b588302d04538cb92b0f9c949a23e2ea52a8c2aa3`), both real LZ4 session modes, and the separate six-case fixture checker. The newly tracked `native_query` case checks two scheduling positives, a call on the initial page, only one prior copy, intervening partial DI overwrite, and a reachable branch that bypasses both copies. It also checks nonexistent selection, exact focused/next equivalence except the paid-copy suffix, no changes to ordinary first or next, and no suffix on explicit fragments. The tracked test function was run directly with static in-memory fixture transport: old #23 failed its first expected suffix, and the exact linked candidate passed both modes and every control. This direct test-function run is separate from the 52-test suite run, which was before registration.

Final registered suite on the exact port: 52/52 selected Linux CPU tests passed, JUnit `fe6b1c6f50c7f192efa777014ebe18e711223ada91f6576cffc46108ee63e025`.
