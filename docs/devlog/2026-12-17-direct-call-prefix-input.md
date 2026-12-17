# 不完整直调保留已证的入口整数值

旧版在未能完成递归被调分析时只保留已准备的实参；例如汇编已证明入口 EDI 低 32 位在分支或递归前无条件读取，调用方未改写该槽，普通正文仍只写 `call +0x1040 [esi=37]`。现在同址补 `[in edi=entry.edi]`。这是实际值来源的一条非位置事实，不是一个新原型、参数顺序或完整签名。未改变原有解析结果、指令额度和目标额度。

证据限普通直接 SysV 整数调用，区分原入口值与覆盖后的现场值。被调方只采集真正无条件的 32 位寄存器读取；条件读取、CMOVE 类、未知效应、失配位置或不透明控制边均不升级成无条件证据。调用方同一寄存器槽须沿原有回扫持有入口值。该事实由同一个进程内原子摘要字编码，与旧的完整/未决状态区分；不改持久化缓存格式。

- 合成递归对照 GCC14 `-O1/-O2`：两条普通首答各只增加上述值来源。紧凑模式 109 → 128 字节（两档），非递归对照 157/104 字节不变。不是 token 数或耗时。
- 两个不同调用点指向同一个目标：先问保留入口的调用点或先问已覆盖的调用点，重查输出一致；覆盖、先分支和先写栈的负例不新增入口值。新增条件读反例（`CMOVE EAX,EDI`，此调用的条件不成立）的 A/B 普通 JSON 逐字一致。
- `a120792` A/B 均在 Debian 13 GCC 14.2 用同一构建兼容行（单列 #12）。新增 `test_native_call_inputs.py` 精确验证 A 无 EDI 来源、B 通过。最终 B `native_callsite`、`native_call_inputs`、`native_scalar_ssa` 3/3，无失败或跳过；未执行输入 ELF，没有真实程序覆盖、完整集成或性能结论。

```sh
python3 -B -X utf8 tests/test_native_call_inputs.py "$DFA"
ctest --test-dir "$B_BUILD" -R '^(native_callsite|native_call_inputs|native_scalar_ssa)$' --no-tests=error --output-on-failure
```

B CLI SHA-256 `7c99dd20b7d5ae190237d90fb020660183530e3a577b363cdc3d5ee4843208b6`；JUnit SHA-256 `b6ec006427d005a1e5c332f1fcb89264d9e4fbee51ebc322a1d96249673764cd`。回退本次一个提交即可，不回退编译修复、#9 或 #11。
