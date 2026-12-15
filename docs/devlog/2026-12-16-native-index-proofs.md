# 2026-12-16 · 把分支条件用到字段偏移和函数正文

基线为 [054145a](https://github.com/mxym/Decompiler_for_ai/commit/054145a4e353294f7a7db287f0a8a8945e46562a)。本次只改静态分析。构建和运行均不需要安装 IDA 或 Ghidra。

## 使用中发现的问题

在 Win64 程序里，同一个辅助函数按长度 0 和 1 分开处理末尾的零字节。两处写入在汇编里都是基址加寄存器。旧版会输出两条看起来相同的动态访问。核对比较和跳转后可以知道，写入分别落在对象偏移 16 和 17。另一处函数通过乘法得到固定下标，字段表、短函数表达式和普通正文曾给出三种不同的写法。

## 参考与实现

- 在本机 IDA 9.2 上观察四个自编译函数各阶段的中间结果。固定下标在块内即可算出，栈中转的消除还需要额外证据。另用 DFA 静态阅读一份参考构建，跟踪局部简化、跨块传播和无用计算清理之间的调用。两组观察分开记录。
- 对照 Ghidra 的[分析流程](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/coreaction.cc#L5861-L6142)、[条件常量传播](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/coreaction.cc#L4538-L4818)、[值域求解](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/rangeutil.cc#L2416-L2560)和[移位与掩码规则](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/ruleaction.cc#L4856-L4896)。DFA 自行实现按使用位置回溯的子集，直接使用已有的寄存器、分支和操作数记录。
- [下标求值](../../src/core/native_constant.cpp)限制为一次求值共享 16 步和 32 次前驱查找。核对显式入口总数和顺序进入的路径。相等条件只对相应分支生效，多条路径必须得到同一个值。遇到调用、未证明的寄存器写入、未覆盖的入口或预算耗尽时保留动态下标。结果附在当前指令上，原始操作数保持不变。
- [整数运算](../../src/core/native_integer.hpp)统一处理截断、负数和有效移位次数。短函数、标量 SSA 和普通表达式只在保留位已证明不变时去掉掩码。高半乘积的除法证明与可选的有符号字段名需要单独保留。正文只在确认下标已被读入结果覆盖、标志位无后续用途时省去整段临时计算。
- 连续等宽写入可按顺序列出寄存器和立即数。直接调用的只读文本预览保留地址，每函数至多 8 处、包含引号的内容总计至多 144 字节，较长的短语最多 50 字节。先按未加预览的调用行估算展示成本，避免预览把短函数挤回汇编。使用示例见 [CLI](../CLI.md#结构体访问)。

## 验证结果

在仓库根目录用 Release 构建复测。字段用例自带 4,096 条随机算术链，随机种子为 91871。单独运行 `python tests/test_native_fields.py build-msvc/Release/dfa.exe` 即可验证。完整回归使用 `ctest --test-dir build-msvc -C Release --output-on-failure` 和 `ctest --test-dir build-linux --output-on-failure`。

最小分支用例的机器码为 `48 83 fa 05 75 05 8b 44 91 08 c3 31 c0 c3`。相等时读取 `arg1+0x1c`。去掉第一字节使比较只检查低 32 位后，字段查询应保留 `arg1[rdx*4]+0x8`。

使用 [Win64 字段基准](../../tools/bench_native_win_fields.py)生成 C 源码，覆盖 MSVC、Clang、MinGW GCC 的 19 种编译组合，计 5,472 个函数、9,576 项已标注访问。

| 标注结果 | 基线 | 当前 |
| --- | ---: | ---: |
| 无条件匹配 | 8,160 | 8,472 |
| 需保存参数未被覆盖 | 336 | 432 |
| 未匹配 | 1,080 | 672 |
| 标注之外的固定访问 | 0 | 0 |

新增匹配集中在 MSVC 关闭优化的构建。用 `o200k_base` 统计完整 `explain` 正文，该组 288 个函数由 32,556 降至 29,784 个 token，全部 19 组由 339,447 降至 336,675。另用独立整数计算生成 4,096 条随机运算链，混合 32 位和 64 位写入、移位、乘法、位运算和变址比例。字段表和短函数返回表达式都与预期偏移一致。

抽取 16 个现有 Windows 程序中的 23,885 个函数，每个查询默认正文和字段页。字段输出变化 853 次，其中 822 次来自 Doxygen，多处复用了同一辅助函数。全体字段正文减少 9,569 个 token，函数正文因短语预览和首屏容纳更多行增加 11,553 个 token。没有新增截断。一次查询的变化不能直接算成一项独立的识别改进。

在另一份参考模块的 10,236 个 PE 异常目录范围中，默认页的 `explain` 合计从 934,517 增至 935,115 个 token，`fields` 不变。一个有两个处理循环的函数在完整正文中直接显示四个阶段名，正文从 494 增至 524 个 token，省去了额外读取只读区的步骤。

Windows Release 用 `--session-compact --gpu=off` 轮换新旧程序运行四轮，每个起点先查 `explain` 再查 `fields`，预热后从写入命令量到收到一条回复。表内为全部轮次的 P95，单位为毫秒。

| 样本与每轮起点数 | 正文基线 | 正文当前 | 字段基线 | 字段当前 |
| --- | ---: | ---: | ---: | ---: |
| 16 个程序，9,956 | 0.793 | 0.792 | 0.260 | 0.256 |
| 参考模块，10,236 | 0.597 | 0.608 | 0.210 | 0.212 |

Windows CTest 45/45，Linux CTest 44/44。包括开启 OpenCL 的测试。此处计时只反映 CPU 上的会话查询。

## 留待集中处理

- 参考模块的 10,236 个范围中，2,509 个起点的正文提示部分覆盖。其中 2,113 个仅标中断转移，217 个仅标间接跳转未解，29 个在可继续执行处到达范围末尾。其余有多项原因或额外入口。后续分别检查不可返回调用、片段边界和间接目标，保留真实的不确定性。
- 值域与循环可以增量互相反馈。先从当前读取或间接转移提取依赖，在有限的循环分量内迭代。新目标加入时撤销受影响的合流结论。最先验证的是能否减少漏项，同时不增加错误固定目标。
- 调用前后的栈和对象字段还需要共享按字节范围的写入记录。发生别名时应保留未被覆盖的部分。异常边上的局部变量需要区分正常返回和清理路径。可参考 [Ghidra 的存储影响分析](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/heritage.cc#L1444-L1612)和[变量合并条件](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/merge.cc#L102-L267)。
- 对同一大模块的批量查询，可试验让已有的 GPU 解码结果连同块级寄存器读写摘要驻留，CPU 只取本次证明需要的块。优先量首个答案、回传字节和并发 P95。对于 CPU 热点，只在剖析显示重复的位集合处理占主要耗时时比较向量实现和手写汇编。
