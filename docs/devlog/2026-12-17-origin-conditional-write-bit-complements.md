# Keep complementary register bits together in Origin

For a directly traced 32-bit EAX conditional move, the unselected arm may keep a byte or word written recently and the remaining bits from an older whole-register literal. The old answer stopped at the partial write. The new answer identifies both contributors and, for SETcc, its own flag producer. It makes no claim about which arm ran, and does not infer all of RAX.

## Real check

GLib 2.84, x86-64, `libglib-2.0.so.0` SHA-256 `980ab64e995225de1543779e3bafafac9d705904d42ca3b5eb76e7a336cc5e1d`. In `g_double_equal`, query at return `+4ada9`:

```sh
printf 'origin 4ada9,eax 3\nnext\norigin 4ada9,eax 1 3\norigin 4ada9,eax 4\n' |
  dfa /usr/lib/x86_64-linux-gnu/libglib-2.0.so.0 --session --json --gpu=off
```

The old EAX answer showed CMOVNZ at `+4ada6`, the condition's UCOMISD at `+4ad9a`, true-arm EDX=0, and false-arm SETNP AL at `+4ada3`, but marked additional sources unresolved. Independent AL and prior-word queries already proved those pieces separately. The candidate keeps the same four rows. Its last row now reports SETNP's 0..7 bits, flags from `+4ad9a`, and bits 8..31 from XOR EAX,EAX at `+4ad98`. Both addresses are explicit; the row's navigation anchor is still `+4ada3`. The library was never executed.

An intermediate candidate attached the evidence as separate rows: final pagination could show the byte write without the matching older definition. The final version places both facts inside the original row. Default and limits 4/5/6 are byte-identical to one another (386 bytes). With limit 3, Next and explicit skip 3 give the same intact final row (228 bytes including JSON framing). RAX and AH controls are unchanged byte-for-byte, and the raw view keeps the original instruction. More information is carried on one row; this is not a token-reduction result.

The proof is restricted to explicit Origin, the named 32-bit register write, one contiguous predecessor, and an exact prior whole-register immediate or zeroing XOR. An intervening call, opaque transfer, another writer, or unknown flags prevents the new proof. It uses the existing bounded flag lookup only after finding the older definition, so it may perform additional local decoding; no timing claim.

## Regression

Same GNU 14-compatible build setup on base `a1207927c76d3f1615370b4176784d6bcc5d1ba4` and candidate. Candidate CLI SHA-256 `5b95137d54be28fd90ff2d78247f810c392e77ca9e66ef6c2587254b3cbdb18b`.

```sh
ctest --test-dir build --output-on-failure \
  -R '^(native_query|evidence_views|native_predicates|native_origin_joins|native_origin_slots)$'
```

Five suites passed, zero failures or skips. The deterministic fixtures check low/high partial writes against nonzero older bits, separate flag producers, overlapping and unsupported definitions, 64-bit fallback, raw instruction preservation, and pagination. JUnit SHA-256 `d895bf7bd7ec71da97ac932e016a8e40211ae5282131a4719f8331b60589bf9c`. Not a full-suite run.

A clean-main three-commit Origin-only composition passed all 52 selected CPU tests (excluded standalone and the two GPU-only checks; not hosted CI), and the stable whole replies for both ICU queries, the Opus encoder/decoder reads (including the conservative unknown encoder continuation), and the four-row GLib reply all matched the isolated candidates. Combined CLI SHA-256: `a1892300f70928beebb601e3a1e89497385a33f80c35068a30945f0eb762413f`. The stand-alone tests and exact per-feature hashes above are from their respective isolated builds.
