# Evaluate fixed-width register bit edits

The first explanation of GNU GMP's ordinary signed getter showed the three early reads and the negative and zero paths. The positive result was on a second page: `rax=rdx; btr rax, 63; ret`. The existing answer was not wrong, but answering what all inputs return took a second query.

An immediate bit edit on a register can be an ordinary bitwise value transfer. Reduce the index modulo the destination width and use OR for set or AND for reset. The evaluator does not model the resulting flags: if it sees a later flag reader on that path, it uses the existing view instead. This does not model the memory form, register-selected bits, 16-bit partial writes, call tails, or uncertain function extents. It adds no new scan, pattern of surrounding instructions, or paging rule.

## Test results

Use two separate Release builds of `a1207927c76d3f1615370b4176784d6bcc5d1ba4` and the candidate. The measured Debian 13/GCC 14.2 builds used the same unrelated compatibility change to default-initialize the handler array without the empty brace initializer in `native_exception.hpp`. That change is not part of the product patch.

The installed GMP 6.3 x86-64 ELF had SHA-256 `d15e1585c6c267296459570c8ac217ca9123044bcd4e896d2f686b32333445d2`; no Project or debug types were used. Both builds analyzed it statically; the library was not executed.

- Signed getter at +0x1e9c0: ordinary and compact each now give the same **complete 290-byte reply**, including LF. Ordinary previously took 238 bytes for the incomplete first page; compact took 232 bytes plus a 97-byte continuation to show the positive result. The new expression reports the positive result's low 63 bits, the zero result, and the negative result's negated limb with bit 63 set. The two output modes agreed with the independent bit calculation on 80 count/limb examples. These were evaluations of the emitted formula, not executions of the library.
- The first answer keeps the eager pointer, count, and limb reads before the conditional expression. The 14-line raw assembly is byte-identical (569 bytes); it still shows the three reads at +0x1e9c4, +0x1e9c8 and +0x1e9cc and the bit edits at +0x1e9dc and +0x1e9eb.
- The unsigned getter at +0x1ee80 is byte-identical at 183 bytes. Its two dereferences remain conditional on a nonzero count, unlike the eager reads of the signed getter.

The `native_returns` fixture checks equivalent OR/AND forms, a different register, index reduction at both widths, and fallback for flag observations, memory, a register index and a 16-bit write. Its first gate mistakenly required ordinary `explain` to prefer a longer expression over a three-instruction raw body. The corrected fixture checks the same formulas through the existing `decompile` mode; no change to the binary or cost selection was needed.

Run the three selected registered tests with Python 3.10 or newer available to CMake:

```sh
ctest --test-dir build -R '^native_(returns|stack_inputs|scalar_ssa)$' \
  --no-tests=error --output-on-failure
```

All three passed after the test-only correction, with no skips. To reproduce the real comparison, substitute the two binaries for `dfa` and use the same hashed library:

```sh
dfa libgmp.so.10.5.0 --explain=1e9c0 --json --gpu=off
printf 'explain rva:1e9c0\n' | dfa libgmp.so.10.5.0 --session-compact --gpu=off
dfa libgmp.so.10.5.0 --function-asm=1e9c0 --native-limit=32 --json --gpu=off
dfa libgmp.so.10.5.0 --explain=1ee80 --json --gpu=off
```

Append `next` to the baseline compact session to verify the former second page. This is one measured development example of needing one fewer query, not a claim about overall recovery rates, latency, or a full test suite.
