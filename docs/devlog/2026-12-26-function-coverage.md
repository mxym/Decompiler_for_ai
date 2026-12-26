# 函数查询指出缺失的字节

对照 `255e0d3`。转储的 `.text` 在 RVA 0x1008 缺页时，单查 `--function-asm=1008` 已能指出缺页。批查 `--function-asm=entry,1008` 只说地址无效，`--explain=entry --from=1008` 和 `--decompile=entry --from=1008` 只提示检查函数范围。现在这几条路径都能报告 `+0x1008 .text not captured`。PE 文件也保留具体的节名和缺失原因。批量汇编中其他函数照常返回，无入口点的库单独说明 `entry` 不可用。

若函数首条指令的前四个字节在转储中，解码还需要第五个字节，旧版只报入口解码失败。现在在查询失败时核对解码器状态、可用字节和函数范围。确认缺失后可得到 `truncated instruction at +0x1000, +0x1004 .text not captured`。非法指令、已到函数末尾和虚拟地址连续的完整记录都不会据此误报缺页。只在查询层处理错误，保持控制流和正文生成规则。

## 静态复测

Windows x64、MSVC Release。用同一构建目录另存旧版后增量构建。测试只运行 DFA 和测试驱动。

```powershell
cmake --build build --config Release --target dfa --parallel 4
ctest --test-dir build -C Release --output-on-failure -R '^(native_query|runtime_image|native_elf|native_macho|native_apx|evidence_views|standalone)$'
```

- 7 项通过。`test_native_query.py` 覆盖 PE 虚拟尾部、文件尾截断和无入口点。`test_runtime_image.py` 覆盖缺页、跨两条逆序记录截断的 CALL、补齐后重新查询及非法指令。另把 PE 运行时函数范围终点设为首个缺失地址和更远的地址，只有后者报告指令缺字节。
- 用 `image()`、`fixture()` 和 `dump()` 生成 15 个静态输入，包含正常 PE、节偏移或长度为零、虚拟尾部、无入口、截断、无头转储，以及只保留入口前 0 至 6 字节的转储。三个命令分别查询 `entry`、`1008`、`1020`、`2000`、`1800`，检查文本及 `--json --json-errors`，另测 `--from` 与混合批查。加上行数和跳过行数边界，两版各 543 次，均为成功 125 次、参数错误 33 次、输入或分析错误 385 次。未出现无输出退出 1。独立字符串搜索无匹配仍按原约定退出 1。
- 普通及精简会话再核对 84 次分页参数。行数 1 至 4096，跳过行数 0 至 4294967295，超出范围会报错。独立命令和两种会话各试批量汇编 4096 与 4097 个地址，前者全部返回，后者报告上限。帮助补全了跳过行数和批量地址上限。
- 复用直接读取输入文件时的 32 份 DLL 和 1871 个调用点。按真值 `sites` 升序，以 `max(1, ceil(len(sites)/64))` 为步长。关闭 GPU，逐点查 `explain`、`decompile`、`function-asm`，再批量查一次 `function-asm`。两种会话合计 14968 条函数结果，另查 96 次单独命令，全部有正文，新旧标准输出逐字节相同，标准错误为空。可执行文件增大 1 KiB。
