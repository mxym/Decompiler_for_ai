# Retain complete value flow for closed register-only SysV leaves

## Scope and mechanism

On base `a1207927`, scalar SSA rejected register-only paths twice: the fallback admission required a memory observation, and the completed builder required an effect, branch merge, or loop. The ordinary instruction rendering remained available but could stop before a long scalar calculation's return.

This change admits a narrow exact-bound, straight-line SysV leaf with no declarations, frame, calls, memory operands, hidden register operands, flag readers, or unproved partial writes. It reuses the existing SSA evaluator and first-page limit. The new projection names physical entry lanes, not source parameters. It retains the final physical RDX value at its last writer when that lane participates; the original independent-result gate, assembly and fallback remain unchanged. This is not a new calling-convention or type inference.

## Measurements

Identical static CPU-only queries on A (base with the local GCC 14 build fix from #12) and B (same build fix, plus this change). JSON byte counts include the newline. GNU runtime ELF SHA-256 `30c61ab012a4241bed033725a09b61f5fdd3bb7df95ee852d0b096520524c7af`.

- GNU `__popcountdi2` at +5d60: 285 bytes / 12 lines and no terminal value → 366 bytes / 4 lines with complete return.
- GNU `__popcountti2` at +5dc0: 12 lines with continuation → 595 bytes / 7 lines complete. The 35-row original assembly is byte-identical. The separate parity first answer and both shorter GNU raw controls also matched.
- Unchanged official Zig 0.15.2 `lib/compiler_rt/popcount.zig`, built with the default frame: all three A/B first replies matched exactly.
- Same Zig source in a separate normal omit-frame configuration: its 32-bit answer stayed at 234 bytes; its 64-bit answer was already complete (310→359 bytes); its 128-bit answer at +1410 changed from 284 bytes / 12 lines without the terminal value to 648 bytes / 9 lines complete. All three assembly replies were byte-identical. These are two implementations of the same arithmetic family, not population coverage.

A small independent parser checked 134 64-bit and 292 128-bit fixed boundary and seeded values **per runtime**, against the mathematical bit count, with a separate assertion for the original final RDX. The input DSO was never executed. The 128-bit function's two physical input lanes represent one source value, not two source parameters. This change can use more output bytes; no token or latency gain is claimed.

## Reproduce

```sh
ctest --test-dir build -R '^(native_elf|native_returns|native_scalar_ssa)$' --output-on-failure
dfa libgcc_s.so.1 --explain=5d60 --json --gpu=off
dfa libgcc_s.so.1 --function-asm=5dc0 --native-limit=64 --json --gpu=off
zig build-lib "$ZIG_LIB/compiler_rt/popcount.zig" -dynamic -O ReleaseFast -target x86_64-linux-gnu -mcpu=baseline -fstrip -fomit-frame-pointer -femit-bin=libzig-popcount-omitfp.so
dfa libzig-popcount-omitfp.so --explain=1410 --json --gpu=off
```

Zig no-frame DSO SHA-256 `8c02ef864eabd142fe57b15519225e16f38af436628be4f25aebda75995a58da`; default-frame variant omits the omit-frame flag, SHA-256 `6f71f56cbecb77a18029eebf477d260911c6edabb4a9a5c741a7c21035824adf`. Build and run the three selected repository tests on the same environment; they passed on B. The newly registered deterministic ELF test needs no external compiler. It fails specifically at the new physical-lane assertion on old A, passes on B, and checks two layouts over five values each plus byte-write and store fallbacks. The separate richer independent assembly gate passed 15 arithmetic checks and kept three negative answers byte-identical.

## Review and rollback

Review preserved width and entry-versus-final RDX plus the fallback boundaries first. The change is local to scalar SSA and its registered test. There is no production dependency on other drafts, though reproducing on GCC 14 without another compiler requires #12's one-line build fix. Reverting this commit reinstates the original admission and output behavior.
