# Report actual AVX2 gather accesses in Fields

Two float lookup kernels in the stripped x86-64 `libzimg.so.2` showed their scalar table reads and contiguous vector stores, but their complete Fields replies omitted the gather on the vector path. A gather reads one memory element per enabled lane at that lane's address. A YMM destination does not make this a contiguous 256-bit read.

## Evidence

The measured ELF SHA-256 is `7dc2573d9394347949132ccc3826a8ab7ff0bb534b52ad329c5764979f04f0fb` (GNU build ID `ac8ba79f9342d137d66d1c3ec9693adfb8909768`). The two separately bounded routines are [`+60f00`, `+6102a`) and [`+61090`, `+61283`). In both, RDI still holds its entry value at the gather. The original memory reads are:

| RVA | Index input | Mask input | Physical element |
|---|---|---|---|
| `+60f97` | signed dword lane of YMM0, scaled by 4 | old YMM3 dword's sign bit | 32-bit read |
| `+611df` | signed dword lane of YMM0, scaled by 4 | old YMM9 dword's sign bit | 32-bit read |

The first index is formed from binary16 conversion and the second from a clamped integer conversion. Each row gives the same untouched entry base, physical addressing and mask at its own instruction. The 0–8 count is a bound on enabled lanes, not a count of completed reads, distinct addresses, or bytes in a contiguous area. It does not prove aliasing, bounds, fault behavior, or a source type. The following stores remain at `+60f9d` and `+611e5`.

Fields now reuses the live, definite address base from its existing operands pass and the decoder's VEX AVX2 gather shape. It keeps the actual 32/64-bit memory element separate from the actual 32/64-bit index lane, and does not read a runtime mask value. This adds no CFG pass and contributes no pointer, layout, forwarding or value fact. The exact function owner is required; calls, remote entries, unknown control flow, a base loaded from memory, an ambiguous join, addr32/segment changes, and the separate EVEX K-mask form do not use this path.

## Reproduce and results

Use matching Linux GCC 14 compatibility builds on the draft #22 baseline `a27a944b439a674fe35843147f98f46199f6bc4e`, with the same build-only shim on both sides. Set `CLI` and `LIB` to absolute paths, then repeat for `--session-compact`:

```sh
printf '%s\n' 'explain 60f00' 'fields 60f00' 'asm 60f97 1' 'fields 60f00' \
  'explain 61090' 'fields 61090' 'asm 611df 1' 'fields 61090' |
  "$CLI" "$LIB" --gpu=off --session
ctest --test-dir BUILD -R '^native_(fields|stride|stack_inputs)$' \
  --no-tests=error --output-on-failure --output-junit directed.xml
```

- Each complete Fields reply gained one original-RVA row: 572 → 687 bytes in ordinary session JSON, 452 → 552 in compact, including LF. Both ordinary Explain and raw assembly replies remained byte-for-byte unchanged. Repeats matched within their modes. The original scalar and contiguous-vector accesses are unchanged.
- An independent real control, OpenCV core ELF SHA-256 `f858246820b4cfa078c0c0776ac08d56d2e664c7be89fd214b3dfe777bfab2fe`, stayed byte-for-byte unchanged in both modes. Its m64 gathers at `+2baa96/+2baa9c` use a base returned by a call, not a proved input root. The earlier GMP and ALSA real controls also stayed identical. Direct fixture and independent checks tested different element/index widths and rejected ambiguous or truncated bases, a loaded base, addressing/segment changes and unsupported mask forms.
- Candidate CLI SHA-256 `6193e85108463e09e0539446a9007d317216b83350c4d97a7a5e3632956530e7`. Three directed tests passed (JUnit `3aea07a87d1e456e9c65a7b7e7fa130f2a0edbf7e48e72ca1b99a3df5aff8cbb`). The selected Linux CPU set passed 52/52 (JUnit `a21a88c24afc660c7a5d07208cb5ff7d6172dd328823e6b0fd9978952de56adf`), via `ctest --test-dir BUILD -j4 -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure --output-junit selected.xml`.

The analyzed programs and fixtures were not run. This is a static Fields evidence gain, not an Explain change, dynamic observation, GPU/other-platform result, latency result or token reduction. Roll back by reverting this observer and its tests together; no cache or file format changes are needed.

An independently assembled ELF with an actual separate process entry
retained both valid function-root proofs and four exact negative results;
a separate process-entry control was not mistaken for a C ABI function.
The locally reconciled draft portfolio, including previously proved
Win64 stack-root tracking, independently passed 52/52 selected Linux CPU
checks; all eight real normal-mode zimg replies matched the isolated
candidate. This was not a Git merge or hosted CI. Combined CLI SHA-256
`f680053b6c9958b89e0ca4afab926e8e0b03968f74c1a90e9e1e8c26807b017d`;
JUnit SHA-256
`24ecad33cc2c456de7121a2c6ffad0b2a8b221276703a9714fd9e84a824ecc59`.
