# Keep changing RSP displacements tied to the original entry

A stripped OpenJPEG wrapper reads three times using the same machine text `[rsp+40]`, but pushes between the reads. The respective source locations are actually entry RSP+24, +16, and +8. The old ordinary reply faithfully repeated the dynamic displacement; distinguishing them required following the stack changes or asking three separate origin questions. The coordinate does not determine the slot's value or source-level role.

The compact view now records up to eight original stack reads while walking the first 32 already decoded instructions of a verified SysV ELF entry block. It applies known SP deltas only, stopping on a call, an unproved transfer, an outside entry, a gap, an unknown implicit effect, or an unproved SP write. Grouped NOPs each count against the same limit. Only an original single read in the already chosen compact page receives the coordinate replacement; each machine width, sign/zero extension and instruction anchor remains. The raw and decompile views preserve the encoded displacement. The earlier candidate rendered its longer coordinates before the assembly-versus-pseudocode cost comparison and regressed OpenJPEG to pure assembly. The final change applies the address replacement after that selection rather than weakening or adjusting the score.

## Reproduction and limits

```sh
dfa /usr/lib/x86_64-linux-gnu/libopenjp2.so.7 --explain=58fa0 --json --gpu=off
dfa /usr/lib/x86_64-linux-gnu/libwebp.so.7 --explain=63500 --native-limit=32 --json --gpu=off
dfa /usr/lib/x86_64-linux-gnu/libfftw3.so.3 --explain=125020 --native-limit=32 --json --gpu=off
ctest --test-dir build -R '^(native_elf|native_callsite|native_rejoin|native_frame|native_returns|native_scalar_ssa)$' --no-tests=error --output-on-failure
```

| File | SHA-256 | A→B JSON bytes including LF | Checked result |
| --- | --- | ---: | --- |
| OpenJPEG | `aa1654c4757c8b37f744d1b12c75f19166b298c05c0c8dbcff5467e300e3da18` | 213→245 | OpenJPEG +58faa/+58faf/+58fb4: m32 at entry SP+24/+16/+8, same full pseudocode page |
| WebP | `5f547b804f9c8f70aa2d64a70d49eb406ec4e295fa0772ebcadfba719f8c8668` | 549→581 | +6351e sign-extended m32 at +16, +63536 m32 at +8, +63557 m64 at +24 |
| FFTW | `cd2c5964adadc66703a8c88cd308bf4bf75fc674e6490559482fdbfa182dc6cb` | 782→782 | Entire output unchanged |

WebP's last two reads were checked with the explicit 32-row page, not on the default first page. Undoing the three intended substitutions on either positive exactly restores the old JSON content and pagination. No value has been bound across either call site. Branch-join, unknown adjustment, over-budget NOP prefix, same-read fragment, raw address and width variation regressions are registered. The six named tests passed on an isolated GCC14-compatible stack with the direct-call predicate maintenance branch; candidate CLI SHA-256 `6687381ad1154d921478fbcef6ba78121027f0777367d32486e147756d374b59`. This is not a full-suite, latency or token-reduction claim; no target libraries were executed.
