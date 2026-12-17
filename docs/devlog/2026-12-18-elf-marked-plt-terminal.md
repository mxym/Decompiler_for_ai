# Close known terminal imports in strictly certified marked PLT entries

GNU ld's [`-z mark-plt` option](https://www.sourceware.org/binutils/docs/ld/Options.html)
puts a nonzero marker in the x86-64 JUMP_SLOT addend and writes three
dynamic tags. Previously the terminal-import collector rejected every
nonzero addend. In the tested libm this left an exact function extent
with a false fall-through at its final `__stack_chk_fail` CALL.

The terminal collector now accepts the nonzero value only after
proving the marked form and its physical relocation slot. It requires
the original trusted terminal binding, immediate binding, one valid
set of the three tags, an original contained file-backed executable
bank of aligned 16-byte entries, and a plain RIP-relative JMP to the
specific GOT slot. Nonzero non-PLT records, unknown/weak bindings,
conflicting mappings, unproved tags/stubs, and lazy or IBT forms retain
the old uncertainty. No change to ordinary ELF symbol or file-value
discovery, no claim about runtime symbol interposition.

## Reproduce

On an x86-64 Linux CPU build, compare `dfa LIB --session --gpu=off`
and `--session-compact` on libm SHA-256
`6d567d53e895273ca14a1f9dc164fc6c8d39aed2f60aa46a733c2784228915f3`.
Run `explain 11540` to see the false fall-through disappear.
`explain 118e0` and `explain 11770` no longer report a partial
extent on their first replies; their terminal CALLs occur later.
Run each Explain with limit 80 followed by Calls and raw CALL/RET
queries: the real return path, original x87/SSE operations, and raw
CALL/RET are retained at all three sites. For `explain 11540`,
JSON with LF is 321→259 bytes normal and 321→257 compact.

Independent GNU binutils ld 2.44 normal binding with `-z mark-plt`
closes a separate abort path in an inert linked fixture (total JSON
508→413 B). The bitwise-matched unmarked, lazy and IBT variants show
no change. This is a second linkage experiment, not another installed
library. The registered portable test also checks malformed,
duplicate, mismatched and nonterminal relocation/slot controls.
Run `ctest --test-dir build -R '^native_elf_exits$' --output-on-failure`.

The exact combined selected Linux CPU Release suite passed 52/52.
DFA SHA-256 `556f727966e536bed94aadea72bd89b06aac13ca7fe1df5b2f40d196c3f68ad0`;
JUnit `873d05d95a1a031bbeaea7edc03d8143686d2c1bf7f07d386ceefa42521d0d3a`.
Only the analyzer ran against these static inputs. No token, latency,
cross-platform, or broader control-flow completeness claim. Revert
this change to remove the marked-form terminal recognition independently.
