# Ordinary Explain: memory XCHG is an atomic exchange

## What changed

Ordinary Explain rendered memory `XCHG` as a bare assembly instruction. Unlike an ordinary load followed by a store, memory `XCHG` implicitly uses the processor's locking protocol even without a `LOCK` prefix. [Intel instruction reference, XCHG](https://cdrdv2-public.intel.com/929356/334569-093-sdm-vol-2d.pdf#page=35)

The selected SysV ELF ordinary Explain row now keeps the original instruction and adds one physical-width annotation:

```text
xchg [rdi], eax /* atomic mem32 exchange */
```

The corresponding qword form is labeled `atomic mem64 exchange`. The register receives the prior memory value and memory receives the prior register value. In the OpenMP example the subsequent test of EAX still follows the exchange. The change neither models runtime concurrency nor infers a source-language memory order or function signature.

The change is limited to a single decoded legacy XCHG row with a typed register and memory operand both marked read/write, exact 32- or 64-bit data width, and 64-bit addressing. It excludes register-register exchange, already explicit LOCK, other legacy prefixes including address-size and segment overrides, and other widths. Win64 PE and unrelated instructions remain unchanged. No pass or decoder call was added; selection, scores, scope, and paging are unchanged.

## Static comparison

Use matching x86-64 binaries; addresses are ELF RVAs. The targets were not executed.

| Library and SHA-256 | Ordinary Explain entries | Original exchange sites |
|---|---|---|
| GLib, `980ab64e995225de1543779e3bafafac9d705904d42ca3b5eb76e7a336cc5e1d` | `263f0`, `264d0` | `263f6`, `264d7` |
| GCC libatomic, `9558489f171274c220104894258f483055853ed8a23d4ff754c850ce55765aa2` | `34a0`, `3640` | `34a6`, `3647` |
| GCC libgomp, `6456b504ac347bd50c419667440b691f6966ad8aff5309d2f06c977fe2f9debe` | `23aa0` | `23aa6` |

For each case run `dfa "$library" --explain="$entry" --json --gpu=off`. For a physical contrast, use `--asm="$site" --native-limit=1` and compare `--fields="$entry"` and `--decompile="$entry"`. Run `explain ENTRY` in `--session-compact --gpu=off` for the terse view. The application comparison covered the default first ordinary page of each of the five functions; it did not measure speed or token use.

On the final SysV ELF candidate the ordinary JSON replies were 127→155 B (each GLib entry), 126→154 B (each libatomic entry), and 173→201 B (libgomp). Each difference is the 28-byte inline annotation. The original exchange operands and libgomp’s prior-value branch remain intact; the corresponding raw, fields, Decompile, and compact replies were byte-identical. An earlier candidate also annotated a pre-existing Win64 snapshot; the final ELF-only change does not, and the old snapshot test was not relaxed.

## Final regression

The tracked static fixtures put all eight cases in independent ELF function ranges. Only the two ordinary implicit-lock memory exchanges gain annotations; register-register, unlocked CMPXCHG, explicit LOCK and out-of-scope width/address/segment forms do not. A Win64 memory exchange stays unannotated. Tests also check single-row original addresses and no annotation in raw, Decompile or terse.

- Independent static ELF receipt SHA-256: `4fc9fafdaebf1dc9f86533faa0d68a35e13fecd687728739db5ce7d2baff5ec1`.
- Final CLI SHA-256: `a115a8451c8c0cd8c39f67489a92ba4efac3011809a4a3827198c1a98faab7a6`.
- `native_paths`, `native_call_inputs`, `native_scalar_ssa`: 3/3 (JUnit SHA-256 `36a30a00fa706b8ba1f4e1a4977bc73d100ba251024c0a23129220aa5b966f71`).
- Selected CPU regressions: 52/52, zero failures/skips (JUnit SHA-256 `a59615fe861cc67e4c5b173bfba07b12be595b33bb8bb20eef666922efebfe97`). `analysis_gpu_on`, `gpu_decode_unit`, and `standalone` were registered but not run. The focus run overlaps the CPU selection.

Both local Linux builds used the same uncommitted GCC 14 compatibility
shim. Reproduce the tracked tests after building (the narrower set is
included in the 52 selected tests):

```sh
ctest --test-dir build -R '^native_(paths|call_inputs|scalar_ssa)$' --output-on-failure
ctest --test-dir build -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure
```

Rollback is an independent revert of this handling and test. This local
run does not establish hosted CI, deployment, or platform-wide coverage.
