# Distinguish AVX2 masked stores from full-width writes

Fields previously described VEX masked stores with the same `write256` text as unmasked vector stores. That is the decoded operand span, not an unconditional write of 32 bytes. Now the existing row marks the width as nominal and gives the original store's lane width, mask register and RVA. For a mask such as `{ymm0.sign}`, each store lane is selected by the sign bit of its corresponding mask element.

## Real evidence

| Stripped ELF / function | Masked sites | Physical writes |
|---|---|---|
| libzimg `+53ca0` | `+53ce0/+53d32` | `VMASKMOVPS`: 8 lanes of 32 bits, YMM0 sign mask |
| libzimg `+7bc50` | `+7bc9a/+7bcf7` | `VMASKMOVPS`: 8 lanes of 32 bits, YMM0 sign mask |
| NumPy multiarray `+58a1a0` | first-pass row `+58a74a` | `VPMASKMOVQ`: 4 lanes of 64 bits, separate YMM1 at `+58a74a` and YMM15 at `+58ab06` |

Exact ELF SHA-256: libzimg `7dc2573d9394347949132ccc3826a8ab7ff0bb534b52ad329c5764979f04f0fb`; NumPy `58db7bfae037f398785f0c90e1fdc24c5c8f2c107e8c896b822a99bb400d9a52`. The full unmasked zimg stores at `+53d0b/+7bcca` keep their original text. The existing NumPy overlap and first-pass scope remain; the row reports additional masked sites without inventing another address for them. Its masked load at `+58a8f0` is unchanged.

The mask evidence comes from the already-decoded VEX store and is attached to the same observed row. It adds no root, alias, layout, forwarding, CFG, or query-budget facts. An existing first-pass row only carries masks for its own newly reported write observations. The text does not predict active lanes, actual bytes written, store order, or fault behavior. The EVEX path and VEX loads are outside this change.

## Reproduce

Use matching GCC 14 Linux builds of draft #22 `e01044ed0a48ee62b917005020dd93848d9448be` and the candidate with the same build-only shim. Set `CLI`, `ZIMG`, and `NUMPY` to absolute paths. Repeat with `--session-compact` for compact JSON:

```sh
printf '%s\n' 'explain 53ca0' 'fields 53ca0' 'asm 53ce0 1' 'asm 53d32 1' \
  'explain 7bc50' 'fields 7bc50' 'asm 7bc9a 1' 'asm 7bcf7 1' |
  "$CLI" "$ZIMG" --gpu=off --session
printf '%s\n' 'explain 58a1a0' 'fields 58a1a0' 'asm 58a74a 1' |
  "$CLI" "$NUMPY" --gpu=off --session
ctest --test-dir BUILD -R '^native_(fields|stride|stack_inputs)$' \
  --no-tests=error --output-on-failure --output-junit focus.xml
```

- Fields response sizes including LF, ordinary / compact: zimg `+53ca0` 464 → 572 / 374 → 482 bytes; zimg `+7bc50` 600 → 708 / 480 → 588; NumPy 955 → 1,078 / 763 → 886. No rows were added or moved. Every non-target row and ordinary Explain/assembly reply was byte-for-byte unchanged.
- OpenCV's independent `VPMASKMOVD` at `+363097` has a computed base not proved by Fields and does not acquire a row. Its full Fields reply remains 1,482 / 1,162 bytes. Separate controls preserve full writes and the distinct RVAs of repeated same-location writes, even when they use a redefined mask register.
- Candidate CLI SHA-256 `6d3ea6023bd728f98de31a799b97271e63e727220943392fb598cccfc2749aea`. Directed tests: 3/3, JUnit `0dc335d565caf402907c59a50388cea30a24df3b5107ffabd2fa9eb32303fb34`. Selected Linux CPU set: 52/52, JUnit `1fe8c90949086b2cf7d68f3e03a76828c343cb65a29fee1b120a4fd47ff5ebb9`, using `ctest --test-dir BUILD -j4 -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure --output-junit cpu.xml`.

The analyzed targets and fixtures were not executed. The change corrects static write evidence; it is not a performance, token, GPU, or cross-platform claim. Revert the observer and its fixture together to roll back.

The locally reconciled portfolio passed 52/52 selected CPU tests, and
all six complete zimg, NumPy, and OpenCV output streams exactly matched
the isolated candidate. Combined CLI SHA-256
`4aafcb8e251c48c52c93877ae658bec3aca983779d8b71780f5c6801515071bc`;
JUnit SHA-256
`afc10bde06ffb3165bdd3550567400d3cd271f2b91d2dfc5eb4c2f28c5b06907`.
No hosted CI or merge is implied. This observer and its regression are
independently reversible.
