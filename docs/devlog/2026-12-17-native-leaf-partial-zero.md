# Omit a proven zero in a partial register result

A partial register write changes only its addressed bits. The scalar evaluator already combines a known low byte or word with the preserved upper bits. When the replacement is proved to be the literal zero, the upper mask is the entire result: `(previous & keep) | 0` becomes `(previous & keep)`. The evaluator still tracks the same widths, reads and flags. An unknown or nonzero low value keeps its original expression, and a partial write cannot establish unknown upper bits.

## Real first answer

Compare a1207927c76d3f1615370b4176784d6bcc5d1ba4 with this revision, built in Release with GCC 14.2 and the same isolated compatibility edit (the handler array declaration in `native_exception.hpp` omits its brace initializer). This is not an unmodified or cross-platform build result. ELF: `libfreetype.so.6.20.2`, SHA-256 `ed0d261ba36446b43a101662c177805035537404b6925fd097e7724c36da362a`. No library code was executed.

| Ordinary default | Before | After |
| --- | --- | --- |
| `FT_RoundFix` at `+100f0` | Complete seven-line assembly, 160 JSON bytes | Complete return expression, 186 JSON bytes |
| `FT_CeilFix` at `+10110` | Complete four-line assembly, 118 JSON bytes | Byte-for-byte unchanged |

The counts include the trailing LF. `FT_RoundFix` retains its original modulo-64 addition and sign-dependent bias, then clears only the low sixteen bits with `0xffffffffffff0000`. The old assembly already gave the correct result and the expression could be requested in decompile. The ordinary answer now gives it directly without changing the representation-selection rules. The expression was checked against 19 signed 16.16 boundary inputs, including ties on either side of zero. No latency or token claim.

## Regressions and reproduction

`native_returns`, `native_callsite`, and `native_scalar_ssa` passed: three selected tests, no failures or skips. The new cases preserve upper bits when clearing either the low byte or word, retain unknown and nonzero low results, refuse to fabricate upper bits, and keep the original `XOR` followed by its flag reader `ADC`. The raw writes remain at their original RVAs. Synthetic PE inputs were only inspected, not executed.

Configure both checkouts with the same Release compiler and local compatibility edit, if needed, then build `dfa`. Use Python detected by CMake and CTest 3.21+ for the JUnit option. With `A` and `B` the two build directories and `ELF` the file above:

```sh
ctest --test-dir "$B" -R '^native_(returns|callsite|scalar_ssa)$' \
  --no-tests=error --output-on-failure --output-junit directed.xml
for rva in 100f0 10110; do
  for build in "$A" "$B"; do
    env LC_ALL=C DFA_CACHE=/dev/null XDG_CACHE_HOME=/dev/null DEBUGINFOD_URLS= \
      "$build/dfa" "$ELF" --explain="$rva" --gpu=off --json
  done
done
```

This normalization is independent of calling convention and is not a FreeType instruction recognizer. Revert this commit to restore the earlier expression spelling and default selection.
