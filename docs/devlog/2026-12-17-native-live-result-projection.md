# Preserve a live return register when folding a call-result copy

## Problem

In stripped ICU `u_digit_76`, the first answer represented the direct +e3472 CALL and its following +e3477 MOV EDX,EAX as `edx=u_charDigitValue_76(edi).eax`. The actual +e3479 TEST AL reads that same post-call value. The folded text failed to keep the return version visible: the only displayed EAX assignment before it was the radix preparation. For example, U+0061 with radix 16 has prior AL=14, but the actual character classifier returns EAX of 0xffffffff. The statically verified path must test AL=255 and take the letter branch, returning 10. File-backed read-only data in the same ELF confirms that the classifier uses the word 2 for U+0061 and word 0x209 for U+0037, giving −1 and 7 respectively. These are ordinary cases; the fix does not know about Unicode, ICU, or those table addresses.

## Change

Only fold an observed/untyped result copy when the existing bounded alias-liveness analysis proves that the original accumulator is dead at the later machine instructions. Otherwise retain the actual call and MOV. A live alias, a partial byte overwrite, one live branch, an implicit return, or an unresolved proof is not enough to remove the displayed copy. The renderer does not guess upper bits or a callee prototype. Typed projection, condition-only projection, call-input and callee analysis, and raw decoding are unchanged.

## Tests and real answer

Stripped ELF `libicuuc.so.76` SHA256 `a8e433e81075732faf255b17d4a25ce28632e41fef1a75e727ee7f4ed73ab151`. A and B use the same a1207927 compatibility base and unrelated GCC14 exception-pair shim. B candidate CLI SHA256 `6a7484e5c8c14d013f8ebf2be4a9cd0aa80236539e7392bdabad80e12e5c446f`; JUnit SHA256 `58f1f6d8a8f439bcea3e3f0f3c432a7a624d976590ebe3bc622a0664f24092d3`. Static tool runs only; no analyzed binary executed.

```sh
printf 'explain e3440\nnext\n' | build/dfa /path/to/libicuuc.so.76 --session --gpu=off
ctest --test-dir build -R '^(native_callsite|native_rejoin|native_scalar_ssa)$' --no-tests=error --output-on-failure
```

- B shows the invocation, an explicit `edx=eax`, then the original `if (i8(al) < 0)`. They correspond to +e3472 CALL, +e3477 MOV, and +e3479 TEST in the same ELF. The visible test no longer appears detached from the post-call accumulator.
- Replacing only the old fused row by those two distinct rows makes the common logical text of A/B identical. The old final condition assignment moves to the next page; both first and second page still have 12 rows, `next_skip` 12/24, and unchanged scope. The second page starts at +e34c0 rather than +e3490. JSON including LF: A 342/268 B 329/259, a pagination effect, not a size/speed gain. Matched logical text grew by one byte. B page SHA256 prefixes `5578106e1fb5` and `9767b080c017`.
- CTest passed 3/3. Registered fixtures check AL/AH/AX/EAX/RAX dependencies, high-byte survival after an AL write, one live successor, direct return, full overwrite as a genuine fold control, separate call/copy page anchors and original instruction order. Older tests that only tested folding now prove the source dead; tests whose original accumulator reaches RET keep the explicit copy instead.

Rollback: revert the one projection guard and associated tests. No cache or schema change.
