# 指定调用点时显示经过核对的栈地址

比较 e2b8913 与本次 Windows x64 Release。旧版本与 fdb88fa 使用相同的分析代码。全部任务通过离线精简会话查询去符号 PE，GPU 关闭。批量调用和整数形参比较沿用[短路行计分口径](2026-12-20-native-ordered-measurement.md)。

## 为什么要改

从一个目标选中一处调用，回答有时是 `sub_...(rdx,...)`。同一基本块内已有 `lea rdx,[rsp+...]`，但要另查来源才能看到偏移。现在沿完整寄存器复制找回该地址，单点 `explain call:rva:...` 和 `explain call:@1` 都能显示 `rsp+偏移`。它表示调用指令处的物理地址，不推断参数类型。不能排除路径合流、局部写入、栈变化或其他调用时仍保留原表达式。正常通读正文不重复已经显示的地址准备，单点重放须与原行的未展开形式一致。

另修正两次相邻 32 位保存按一整个八字节槽检查的问题。按实际重叠范围检查恢复。第一处外传栈槽还要求被调方排除传入栈读取、恢复到同一寄存器、另有已验证的调用准备，保留重叠和别名写入的反例。

## 任务与结果

用 [measure_call_lookup.py](../../tools/native_call_benchmark/measure_call_lookup.py) 的 `--group strict --route frame --rank 1`。先从目标查引用，再选第一行，按可见的寄存器副本决定是否查询 `origin` 并读续页，最后核对 CALL。请求决策不读调试标签。事后用独立 Capstone 指令检查向前最多 16 条直线指令内的 LEA 和 MOV。统计请求和原始 JSON 回复的 o200k_base token。两个版本以正反顺序各跑一次。

| 任务 | 调用得到验证 | 请求 | token | 直接 / 追问得到 / 缺失的栈地址 |
|---|---:|---:|---:|---:|
| 已用过的 63 份，原版 | 5,005 / 5,008 | 20,098 | 1,254,547 | 421 / 239 / 174 |
| 同样本，本次 | 5,005 / 5,008 | 19,918 | 1,244,660 | 573 / 87 / 174 |
| 新的 8 份，原版 | 352 / 353 | 1,516 | 97,120 | 19 / 9 / 7 |
| 同样本，本次 | 352 / 353 | 1,507 | 96,561 | 25 / 3 / 7 |

前组有 39 份减少追问。取到有严格标签且能独立确认至少一个地址的 718 个任务，2,861 → 2,709 次请求，175,393 → 167,060 token。两组均无偏移冲突。前组 P95 延迟两轮分别为 2.519 → 2.486、2.615 → 2.625 ms，新组为 5.653 → 5.486、5.599 → 5.608 ms，未见稳定提速。

- 对前组所有 78,457 处调用逐条按 PC 查询，均可返回。1,496 行变化，单独计算单点查询多 2,649 token。对变化行可解析的 1,646 处栈地址独立核对均吻合。另有一个带 ABI 标签的函数名超出解析语法，手查 Clang FlatBuffers `+0x1e777` 的 `rsp+336` 一致。
- 前组 27,726 个严格整数调用的整行匹配 18,203 → 18,205，按目标等权 59.361% → 59.364%，从未匹配的目标仍有 1,838 个。另 34,741 个扩展 ABI 调用的分类未变。新组严格整数 1,208 / 2,426、按目标 63.104% 均未变化。新组另查 799 个整数值任务，多 8 token，57 个栈和向量任务成本未变。
- Lua 的三个目标和 GCC Expat 的一个目标在两版都查不到第一条引用。新组 5,957 处直接调用中，GCC Expat 27 处、Clang CharLS 2 处两版都取不到对应正文，另有 GCC Expat 一处参数偏多。列为后续问题。
- CTest 56 / 56 通过，基准工具单测 22 / 22 通过。

## 首次使用的四个项目

先固定两个可执行文件、测量脚本及八份样本，再提取标签。使用 Win64 MinGW GCC 15.2 和 Clang 23.1.8，`-g -gdwarf-5 -shared -Wl,--export-all-symbols`，另存调试数据并去掉分析输入的符号。四个项目的请求分别减少 2、3、2、2 次。按编译器分，Clang 少 186 token，GCC 少 373 token。后续将这批样本归入开发集。

- [google/brotli](https://github.com/google/brotli/tree/717514a67b3f8abf53365d4471a102a60fff8ef5) 用 common、dec、enc，便携模式，-O2。
- [libexpat/libexpat](https://github.com/libexpat/libexpat/tree/ae760097b8f845ad9f169d509c249e4d5cccf176) 用 xmlparse、xmltok、xmlrole、xcs、random_rand_s，开启 GE、DTD、NS，-Os。
- [simdjson/simdjson](https://github.com/simdjson/simdjson/tree/5bef570e755ffa121689147e1edb5b15e3aa95ff) 用 singleheader/simdjson.cpp，C++20，-O3。
- [team-charls/charls](https://github.com/team-charls/charls/tree/9c0a42b0d89432dbc4880b1e574711c9559198d8) 用 src 目录中的 C++ 源，-O2。
