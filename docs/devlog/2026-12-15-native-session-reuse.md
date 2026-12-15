# 同一函数先看正文再查调用

基线为 [fcf4b90](https://github.com/mxym/Decompiler_for_ai/commit/fcf4b90ef2099de1c0a06e9797e7b695c1fe806e)，改动见 [30cc61c](https://github.com/mxym/Decompiler_for_ai/commit/30cc61c47c80a9c27dc4ee79bca382882b03f215)，最终计时使用 [dd8ffd4](https://github.com/mxym/Decompiler_for_ai/commit/dd8ffd4fbc0fc60b30138c6ae32109fbdf807147)。收益集中在复杂函数和随后的调用查询。

## 原因与改动

同一会话中，`explain` 与 `calls` 会重复发现基本块、解析间接调用。现在两种查询可以共享已核实的指令边界和转移信息。需要完整操作数时重新核对指令长度、控制流类别和跳转目标。缓存不符合当前请求时，退回原来的独立分析。

同一张控制流图上的多次回溯共享解码结果与标志位信息。稀疏的冷分支按分段存放，避免按两段代码之间的地址差分配内存。正文还合并了可证明等价的栈帧建立、连续寄存器读写和调用参数复制。

## 怎么验证

Windows x64、Core Ultra 9 275HX、MSVC Release，使用普通 `--session` 和默认加速设置。32 个 PE 与 12 个 ELF 共 14,480 个地址。每份输入各开新旧两个会话，打乱查询顺序并交替先后，每个地址先查默认 `explain`，再查 `calls`，调用页上限为 128。计时包含客户端收发，进程启动另计。表中取五轮各项统计值的中位数。

| 指标 | 基线 | 改动后 |
| --- | ---: | ---: |
| 全部地址首次看正文的累计耗时 | 9.915 s | 8.557 s |
| 紧接着查调用的累计耗时 | 3.373 s | 1.377 s |
| 两次查询的累计耗时 | 13.288 s | 9.934 s |
| 单地址两次查询 P50 | 0.272 ms | 0.261 ms |
| 单地址两次查询 P95 | 3.214 ms | 2.663 ms |
| 单地址两次查询 P99 | 9.626 ms | 7.189 ms |

可用下面的命令在自己的 PE 上比较两个 Release 构建。两次使用同一份新版脚本。脚本对两种查询都取默认首屏，和上表的 128 行调用页有区别。计数依赖 Python 的 `tiktoken`，本次采用 `o200k_base`。

```sh
python tools/bench_native_context.py old/dfa program.exe --session
python tools/bench_native_context.py new/dfa program.exe --session
ctest --test-dir build -C Release --output-on-failure -R "native_(query|frame|callsite|transfer_paths)$"
```

## 正确性与限制

Windows 全套 44 项、Linux 全套 43 项通过。另一次开发中对照覆盖 238,772 个 PE 函数。默认首屏需要翻页的函数从 170,534 个降至 165,835 个，首屏 JSON 总量从 32,992,776 增到 33,249,891 token。能在同一页看到更多操作，首屏总量也有所增加。两版都能在默认首屏放下的 68,238 个函数，正文从 4,163,460 降到 4,030,752 token。

这批上下文数据采自最终调整来源提示前的构建。之后复查 38,802 个相关函数，只有一处函数的三个视图改变，恢复了被两个中间栈位置挤掉的入口参数。该轮没有重新统计全量 token。固定查询顺序的结果不能直接推算单次 CLI 启动或先查调用的耗时。
