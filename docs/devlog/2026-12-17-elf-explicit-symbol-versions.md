# Open an explicit GNU ELF symbol version

On stripped glibc, `sym:memcpy` correctly reported ambiguity, but `sym:memcpy@GLIBC_2.2.5` and `sym:memcpy@@GLIBC_2.14` both failed. The version strings identify distinct file entries; a reader should not have to fetch their numeric addresses outside DFA. The second is an IFUNC resolver entry, not the runtime-selected copy implementation.

An explicit `sym:name@version` can now resolve a matching local function definition. A double at sign additionally requires the default-version marker. A pre-existing literal spelling still takes priority. An unqualified name does not implicitly select the default. The resolver cross-checks the linked DYNSYM, VERSYM, VERDEF and string sections against the mapped dynamic table, then verifies bounded version records, names, hashes and executable addresses. Missing, truncated or conflicting records and duplicate defaults fail conservatively. No code executes a resolver or resolves a PLT binding. See [GNU ld symbol versioning](https://sourceware.org/binutils/docs/ld/VERSION.html#VERSION).

## Reproduce

Use a1207927c76d3f1615370b4176784d6bcc5d1ba4 as the baseline and compare the candidate on the same toolchain against these two stripped ELFs:

- libc: SHA-256 `c66a84daaeb6dc9e981282f22685037ba36914860f749c45dff6ab4273f4ffde`; `memcpy@GLIBC_2.2.5` → `adaf0`; `memcpy@@GLIBC_2.14` → `a6640`.
- libstdc++: SHA-256 `972bb2a18b71140dab0240f8a1f68ab3fb1d56bcd4c4f824a91b70888faf5a00`; `_ZNSt18condition_variable4waitERSt11unique_lockISt5mutexE@GLIBCXX_3.4.11` → `b1630`; the same name with `@@GLIBCXX_3.4.30` → `d7f30`.

```sh
for dfa in "$A" "$B"; do
  printf '%s\n' 'function-asm sym:memcpy@GLIBC_2.2.5 4' 'function-asm adaf0 4' \
    'function-asm sym:memcpy@@GLIBC_2.14 4' 'function-asm a6640 4' \
    'function-asm sym:memcpy 4' 'function-asm sym:memcpy@@GLIBC_2.2.5 4' |
    "$dfa" "$LIBC" --session --gpu=off
  name=_ZNSt18condition_variable4waitERSt11unique_lockISt5mutexE
  printf '%s\n' "function-asm sym:$name@GLIBCXX_3.4.11 4" 'function-asm b1630 4' \
    "function-asm sym:$name@@GLIBCXX_3.4.30 4" 'function-asm d7f30 4' \
    "function-asm sym:$name 4" "function-asm sym:$name@@GLIBCXX_3.4.11 4" |
    "$dfa" "$LIBSTDCXX" --session --gpu=off
done
ctest --test-dir build -R '^(native_query|native_elf|native_elf_split|native_macho|native_go)$' --output-on-failure
```

The final compatible candidate returned the exact numeric-view JSON for both qualified names in both libraries, including original anchors and pagination. Bare-name ambiguity, unknown versions and a double at sign on an old non-default version were unchanged. Five targeted suites passed, including the cross-checked section/dynamic metadata fixture, conservative controls for duplicate defaults, dynamic/section mismatch and unknown section type, and Go compatibility.

Name completeness is recorded before publishing the symbol index and is independent of later lazy import lookups. In fresh same-session controls, `bytes got:free 8` on libc and `bytes got:malloc 8` on libstdc++ first returned mapped bytes; the subsequent exact-version and negative replies matched the prior candidate byte for byte. This checks normal query order, not truncation at the configured limit. No full CI, runtime binding, dynamic resolver execution or performance claim.

For the matching GCC 14 builds, apply only the independent #12 initializer fix to A and B. It is not part of this diff. Candidate CLI SHA-256 `8c4bb37fb88aadab0f0b6f219beea19ff54d281ceaaa75df299d5a1c2f19c7ec`; five selected CTests, JUnit SHA-256 `7aea632f6f47e50829d17bce5e2938d895953bade4108beb5e1c6a780df475af`.
