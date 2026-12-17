# Independent XXHash register-swap control

System libxxhash.so.0 ELF SHA256 7dd49b353facbee50c371d0559ce29db5afee5ac33249ca5c7068420fb642762. A: a120 GNU14 compatibility build dc29dd9a2d7b07f9c2911117aa26067b9eb75df103474efbfa5964638c52a823. B: isolated register-swap candidate b65a1364862b6a0e34204bcf3bc0533a5baeb52f9e7a240e4e9bbff4be73427b.

Run each already-built CLI with the ELF as a data argument, DEBUGINFOD_URLS='', --json --gpu=off and separately --explain=7e00, --origin=7e13,rax, --origin=7e13,rdx. Do not execute the ELF. Independently decode with objdump -d -Mintel --start-address=0x7e00 --stop-address=0x7e14.

The default answer is complete and identical: setup, both loads, both byte swaps, the exchange, and RET. At RET, A origin for each register stopped at +7e11 (48 92). B RAX origin is +7e11, +7e0e bswap rdx, +7e07 m64 [rdi+8]; B RDX origin is +7e11, +7e0b bswap rax, +7e04 m64 [rdi]. Both final origins are distinct prior register versions, each with the original load width and source. All replies limited=false. This does not change the default answer or assert a source-level result ABI.

An independent already-correct flag/width control on the same ELF is --explain=7da0 (XXH128_cmp): full answer compares the m64 high halves unsigned, returns the modulo-32 difference of reciprocal less-than predicates when unequal, and only otherwise reads low halves. Raw CMP/SETB and CMP/SBB encode this exactly. A's u32 0xffffffff is the real register bits for -1, not a signedness error. No performance measurement, builds, or target execution.
