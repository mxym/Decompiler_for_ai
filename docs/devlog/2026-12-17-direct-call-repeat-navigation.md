# Navigate repeated ordinary ELF direct calls from their group

Base a1207927, compatible GCC14 baseline. In a stripped synthetic arithmetic caller, code prefix fills the default raw assembly first page. Two opposite arms call the same true numeric target at +10b7 and +10c9. Baseline `calls 1030` shows one row `+0x1000 x2`, first anchored at +10b7; `asm @1 1` confirms that first E8; it cannot recover the other address. Separate exact `guards` queries independently show fall-through at the first site and taken at the other, both with original test +10ae and JNZ +10b0. Starting from that calls page, the proposed suffix saves the separate assembly-location request before querying the second guard. It does not prove guards or two runtime executions. A user who already knows both RVAs needs neither this listing nor assembly location.

Candidate keeps row count, order, xN, scope/pagination and the first row's navigation anchor. Only complete, nonoverlapping anonymous ELF ordinary direct groups without import, callback text or terminal evidence can add up to the two already-recorded secondary addresses. Each is a five-byte executable E8 with decoded displacement to the same target, inside the verified owner range. The displayed suffix does not wire extra result rows or mint a shortcut; callers may use exact addresses with the existing guards command. If xN is larger the bounded preview uses an ellipsis. No indirect targets, callback logic, alternate entry binding, byte mode or detached-handler scope changes. The bounded suffix is extra output; see the measured size on libm below.

Exact patched native_flow.cpp passed GCC14 C++20 -fsyntax-only; patch and tracked test apply cleanly. The new native_elf_split regression was executed as an anonymous memory artifact on compatible A, and stopped at the exact new assertion because only x2 was present. Before the red, row and asm first-address equality passed. Candidate results are below. Revert the isolated flow and test diffs if site provenance is not preserved. No analyzed input was executed.

### Independent installed libm observation (baseline A)

With the same a120 + GCC 14 compatibility build (CLI SHA-256 `dc29dd9a2d7b07f9c2911117aa26067b9eb75df103474efbfa5964638c52a823`), the installed 977,112-byte `libm.so.6` (SHA-256 `6d567d53e895273ca14a1f9dc164fc6c8d39aed2f60aa46a733c2784228915f3`, build ID `befc0308f899f79b901d4e738992787368cf70f7`) has no SYMTAB or DWARF sections. It has a debug-link section but no companion at the standard local paths checked. `modff128` is a dynamic export; the repeated target is unnamed in the dynamic symbol table and DFA output. The caller FDE spans `[+18660,+187fd)`.

```sh
printf '%s\n' 'calls 18660' 'asm @2 1' 'guards 18776' 'guards 187ed' | dfa libm.so.6 --session --gpu=off
```

The second `calls` row was `+0x89700 x2`, `at=0x18776`. The assembly query anchored at that row showed only the first E8 at `+18776`. Independent disassembly from the caller entry shows E8 `85 0f 07 00` there and E8 `0e 0f 07 00` at `+187ed`, both targeting `+89700`. The explicit second-site guard query reported the taken JNZ at `+18740` with the TEST at `+1873d`, among its known intrafunction path conditions. The second address is needed before issuing that query: starting with `calls`, exposing the address would save one site-discovery step, not prove a guard or a runtime call count. No analyzed image was executed.

### Candidate revisions and scope

Root's v1 real A/B `calls` JSON changed from 152 to 171 bytes, only by adding ` ; also at +0x187ed` (19 bytes, not a token measurement). The following `asm @2 1` and both direct-site `guards` results stayed byte-identical. Three of four targeted registrations passed. The existing `native_callsite` lifetime-alias test failed because an empty display name did not distinguish an anonymous target from two colliding symbolic names. V1 is not suitable for publication.

V2 (source diff SHA-256 `61140ed73683418795c4b908d106d87b28c2a6b237b8bd81294103f21f680a6d`) checks for an explicit empty `NativeSymbols::evidence_name` result from the already loaded, non-truncated table before attaching second sites, rather than treating a failed display name as decisive. No value means ambiguous; a non-empty value is named. Both retain the old row. GCC 14/C++20 syntax-only passed for the changed translation unit. The existing lifetime-alias exact-output check stays unchanged as the negative control.

### Final v2 validation

The v2 candidate passed all four targeted registrations: `native_elf_split`, `native_transfer_paths`, `native_callsite`, and `evidence_views`. This includes the existing unchanged constructor/destructor alias assertion. On the same libm input, the four v2 result lines matched the corresponding v1 candidate lines byte for byte: `calls` still changed from 152 to 171 bytes, with only the 19-byte second-site suffix, while the first-site assembly anchor and both independent guard responses were unchanged. No analyzed binary was executed. This is a navigation result, not a change in argument recovery, a token saving, or a runtime or latency claim.
