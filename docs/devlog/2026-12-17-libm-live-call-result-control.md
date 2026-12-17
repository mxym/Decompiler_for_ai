# Preserve a still-live call result in the ordinary page

An independent control uses a system GNU libm ELF (`libm.so.6`, SHA-256 `6d567d53e895273ca14a1f9dc164fc6c8d39aed2f60aa46a733c2784228915f3`). For each build, run `DEBUGINFOD_URLS='' dfa "$ELF" --explain=4f8a0 --json --gpu=off`, then a separate process with `--explain=65dc0`. No target execution, project declarations, explicit page length, or continuation. A is the GNU14-compatible baseline (`dc29dd9a2d7b07f9c2911117aa26067b9eb75df103474efbfa5964638c52a823`), not pristine pre-compatibility main; B is `6a7484e5c8c14d013f8ebf2be4a9cd0aa80236539e7392bdabad80e12e5c446f`.

| Entry | Physical CALL → MOV → ADD | Output A → B (bytes with LF) | B stdout SHA-256 |
|---|---|---:|---|
| ilogb | +4f8a1 → +4f8a6 → +4f8a8 | 266 → 266 | `195bd3fe91661354d5fabfc0467547497ef1aec8f3035ee24c9587ba0d9e9298` |
| ilogbf | +65dc1 → +65dc6 → +65dc8 | 266 → 266 | `56c6e4953237f47563022214fc759205648eadbac1cbf00402b45a800fb5e401` |

The candidate separates the call and `ebx=eax`; the already visible `eax+=0x7fffffff` continues to consume that physical result. Reversing this one textual replacement reconstructs each original JSON, including the call-site group anchor, unsigned condition, both EBX-based returns, exceptional-path effects, scope and `limited:false`. The comparison is to archived ordinary JSON and the independent original machine listing. No new candidate raw-mode command ran. Both B commands exited 0 with empty stderr. This corrects an ambiguous use relationship, not the arithmetic itself, and does not infer a signature or improve pagination, speed or output size.
