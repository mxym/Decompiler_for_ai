# Keep the in-place signed half explicit in Explain

Use the existing signed-halving identity when the sign bias is added to the original dividend, rather than to the sign temporary. A signed input x at width N (32 or 64) is biased by its top bit and then shifted arithmetically by one. This gives division by two toward zero: −3 becomes −1, and the minimum signed value is in range after adding its bias. For a 32-bit destination the physical write still clears the high half. The pass uses already available rows, does not change scoring, and keeps raw and detailed views unchanged.

The candidate needs the same current dividend/sign versions and no live flags from the replaced steps. An independent full move remains in its original rendered order. A live sign temporary remains explicit; the old sign-building rows are omitted only if a separate full overwrite covers that register after its bias has been used and before the final shift, with no intermediate use or incoming seed edge requiring those rows. An unknown edge, partial writer, wrong width or observed flags keeps the original display.

## Reproduction and observations

Linux x86-64 CPU comparisons used the same GCC 14 compilation compatibility change over the exact combined `7a82d4a2` baseline. Baseline DFA `637568648020da5a6ea7b8a2389c473b864cbb9ba55a9d68bef84fc071c3eb79`; candidate `f30adc058917312323db9c4c4b9aeb273eb07b7c75fa5137902ef6b6c0de7f53`.

Use `dfa LIB --session --gpu=off` then `--session-compact`, and send `explain ENTRY`, `explain ENTRY 200`, `asm SITE 4` and `decompile ENTRY 200`. FFTW used `explain ENTRY 64`, `function-asm ENTRY 64` and `decompile ENTRY 64` for its additional views.

- FFTW `fftw_isqrt +28b10` (ELF SHA-256 `cd2c5964adadc66703a8c88cd308bf4bf75fc674e6490559482fdbfa182dc6cb`): sequence starts at +28b23, the real `mov rax,rdi` at +28b2d remains, and the signed loop latch at +28b3b now appears on both ordinary first pages. Normal JSON 256 → 258 B, compact 254 → 252 B; both still have a continuation. The same library's `fftw_power_mod +287c0` also renders signed division; it is not an independent project.
- GSL `gsl_sf_coupling_3j_e +1b3a20` (ELF SHA-256 `87a9a67154abe9d63a6cd2c1acaf9312d93c6e70c30cd16edc37c111fc209bf0`): +1b3b5f..+1b3b69 yields `ebp=i32(ebp)/2` in the extended reply. Normal 3379 → 3373 B; compact 3340 → 3334 B. The default reply, physical instructions and detailed reply are byte-identical. The different GSL case at +bd1a0 remained completely unchanged.
- LAPACK `dsptrf_ +2eb180` (ELF SHA-256 `7efae004d2cafae3d37c7690bbf3c1ad9e4cd01db01c125755d2db74f7a565b1`): +2eb729..+2eb730 yields `ecx=i32(ecx)/2` in the extended reply. Normal 3779 → 3774 B; compact 3706 → 3701 B. The default, physical instructions and detailed reply are byte-identical. In both projects the rest of extended JSON, including conditions and continuation metadata, matched exactly.

The portable `native_elf` regression has 32/64-bit positives and width mismatch, overwritten source, live flags and alternative writer negatives in both session modes. It reads encoded test fixtures via DFA; no analyzed target is executed. The added test function rejects the exact baseline at its first positive and passes on the candidate. Run the registered test with `ctest --test-dir BUILD -R '^native_elf$' --output-on-failure`.

No claim of a second project's first-page gain, speed, or token reduction. Revert the candidate and its regression together.

The exact combined Linux CPU Release gate passed 52/52 (selected suite excludes standalone and GPU-on tests), with JUnit SHA-256 `602b401919af0be98ce6a911c209b0a868106911c37b3cc97d268fb0b7fbdd2c`.
