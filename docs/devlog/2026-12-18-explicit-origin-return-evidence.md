# Combined explicit Origin splits on 6e636e4

Combined only conditional AL→EAX and one proved SysV ELF EAX return arm. Route resets both the AL zero-extension proof and opaque sibling state. Both tracked fixtures are retained unchanged. No native_function, default Explain or indirect target changes. Front and reverse git apply checks and git diff --check passed on exact source. No MSVC assertion.

Independent holdout (not tested in the historical builds): an intact direct CALL to an ELF numeric helper tests ESI; one path returns EAX=42, while the other has an observable m32 store. Mirror the store into the first visited path to verify the old refusal. In both modes require exact CALL/guard/source addresses, unresolved sibling and unchanged raw and ordinary view. Run from this tree:

    PYTHONPATH=tests python3 blind_store.py /absolute/A/dfa /absolute/B/dfa
    python3 tests/test_native_origin_slots.py /absolute/B/dfa
    python3 tests/test_native_elf_split.py /absolute/B/dfa

Only DFA runs; the ELF fixtures never execute.

Exact GCC 14.2 combined build passed; CLI SHA256 ef9e8c6025078a159df8d30fa08f323534148ff581dd125440e01fe2c58b8baa. Both tracked files and independent store matrix passed. Frozen LAME two real EAX sites returned 2/3 guarded routes, original CALL rows retained, AL/AX/RAX/AH normalized parity. Compact scope_ref must be resolved in original stream order before comparing otherwise protocol references reflect EAX scope change, not changed neighboring evidence.

## Migration and rollback

This is a focused port, not a merge of #24. The conditional narrow-return proof and its Win64 fixture come from `27e5d3de`. The separately gated SysV ELF partial route and its fixture come from `90b8151fd703d1d6ea39772a3967ffb6a4f47453`. The two proofs have distinct route fields, both reset on each advance. One does not certify the other. A confirmed return on one route does not certify whether the unproved sibling returns, and a Win64 partial return still uses the prior behavior.

For the independent matrix, `blind_store.py` and `check_lame.py` are archived verification scripts, not build dependencies. The registered commands do not depend on any installed library. The LAME file sha256 is `98d0d7579c760053242a1deac2ebe335b8f8636f44235580f05b732f5fa207bb`. To inspect its physical anchors manually, send `origin 11d25,eax` and `origin 11d38,eax` to both CLI builds with `--session --json --gpu=off`. In the candidate the original calls +11d20 and +11d33 remain, alongside two and three return arms respectively. Try AL/AX/RAX/AH as unchanged controls. Analysis commands do not run LAME.

Rollback as one feature by reverting the isolated integration commit (code, two test additions, this log). No persisted schema or cache migration is required. If reverting only one migrated proof, keep the independent reset and fixture for the other; rerun both test files to check the remaining behavior.

## Integration check

Exact main plus #13 at f0dfc93, #29 at ce2c2d1 and this code produced combined tree `35ea0dbbe72178b14a224da303b3a62d3fda8886` before this devlog. On Linux x64 Release, the two Origin/ELF suites, the two stack/return suites, the independent store matrix and the frozen LAME checks passed together. No dependency on either PR; each can be reverted independently. Windows was not run.
