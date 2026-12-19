# Win64 混合标量调用与独立项目对照

[路线 C](../ROADMAP.md) 沿用[栈传值](2026-12-20-native-stack-arguments.md)的调用点口径。补充同一编译器下不同项目的构建，仍不能代表其他工具链和平台。

## 变化

- Win64 的前四位共享位置编号。例如 `sub_1000(6,xmm1.f32)` 会检查第二位的 XMM1、调用处是否确实准备了该宽度、其他前驱以及 RDX 是否也被作为参数准备。尾部最多再跟四个连续栈位置。变量参数、隐藏返回区、未证实的分支或宽度冲突都限制补全。
- 共用向量位段的读写语义。沿寄存器复制、掩码、固定重排、交错和标量比较追踪 32 位分段，仅把原位置匹配的低位标量用于参数。Win64 的 XMM6 至 XMM15 低 128 位可过调用，易失寄存器不可。完整移动本身不足以断言浮点参数。支持核对 MSVC 和 Itanium 名字编码的标量位置。
- 目标缓存沿用 64 位单元，包含寄存器类别、宽度、栈后缀及栈私用证明。发现并修正重复查询时遗漏最后一项的问题。回归用两个调用者正反序查询同一个目标。

## 21 个已有构建

以 `7a6de3c` 为对照，按[基线](2026-12-20-research-baseline.md)导出并评分。浮点组包含只有返回值为浮点的函数，另列参数实际含浮点的子集。位置完整的栈组沿用上篇的 DWARF 过滤。所有组都保留旧匹配和已核实常量。逐项核对新增匹配的前四位 GPR/XMM 类别、XMM 编号和标量宽度，没有发现冲突。

| 组别 | 之前 | 当前 | 按目标等权 |
|---|---:|---:|---:|
| 严格整数 | 5,903 / 8,098 | 5,903 / 8,098 | 63.10% → 63.10% |
| 浮点组 | 49 / 331 | 218 / 331 | 18.83% → 47.55% |
| 其中实际传入浮点 | 0 / 273 | 169 / 273 | |
| 栈组 | 121 / 1,040 | 170 / 1,040 | 15.89% → 21.13% |
| 其中位置完整 | 54 / 405 | 80 / 405 | |

浮点新增分布为 ImGui 148、Box2D 12、benchmark 4、libsndfile 3、Catch2 2。栈新增全部来自 ImGui。两个组中正确显示的可核实前四位常量分别从 8 增至 57、57 增至 96。原始栈组少于源码形参数量的记录从 13 增至 21，多于源码的仍有 7。新增 8 处指向两个优化后的模板实例，源码七位，调用时只确认四个寄存器和第一个栈位置。后续位置缺少完整的 DWARF 实参位置。这些不计成功，位置完整子集没有新增数目冲突。

按调用方、调用地址顺序在 `--session-compact --gpu=off` 中发 `explain call:rva:<hex>`，o200k_base 包括请求与回包。浮点组 58,232 → 59,894 token，栈组 179,931 → 181,927。两组共多 3,658 token，增加 218 处匹配。交替顺序各两遍，单次会话查询 P95 浮点组 1.66–1.81 → 1.68–1.71 ms，栈组 0.99–1.05 → 1.05–1.06 ms。这里已知调用地址，没有计算发现调用的成本。

## 六个新增构建

这里按构建计数。meshoptimizer v0.22 是新增版本，同一项目的 v0.23 已用于[此前的栈传值测试](2026-12-20-native-win64-stack-forwarding.md)。六个构建都已进入回归集，后续评估迁移能力时排除这些项目的其他版本。

先固定实现再评分。以下均为 GCC 15.2 MinGW x86-64，`-O2 -g -gdwarf-5 -shared -Wl,--export-all-symbols`，C 使用 gnu11，C++ 使用 c++17。以 `objcopy --strip-all` 的文件作分析输入，原始文件转 elf64-x86-64 后用 [ground_truth.py](../../tools/native_call_benchmark/ground_truth.py) 取同一构建的编译记录。分析前核对二进制摘要。仅静态读取，未运行被分析库。

| 项目和固定版本 | 编译单元 |
|---|---|
| [Recast Navigation](https://github.com/recastnavigation/recastnavigation/tree/6dc1667f580357e8a2154c28b7867bea7e8ad3a7) | Recast、Detour、DetourCrowd、DetourTileCache 的 Source 下所有 cpp |
| [Chipmunk2D](https://github.com/slembcke/Chipmunk2D/tree/87340c216bf97554dc552371bbdecf283f7c540e) | src 下的 c，排除 cpHastySpace.c |
| [libtess2](https://github.com/memononen/libtess2/tree/882e5e92953d5ea2626a83da7ffbfd119ef80f53) | Source 下的 c |
| [meshoptimizer](https://github.com/zeux/meshoptimizer/tree/4affad044571506a5724c9a6f15424f43e86f731) | src 下的 cpp |
| [tinyobjloader](https://github.com/tinyobjloader/tinyobjloader/tree/2945a967c5303b2c8c14174117c45f3302591150) | 一个 cpp 启用 TINYOBJLOADER_IMPLEMENTATION |
| [miniaudio](https://github.com/mackron/miniaudio/tree/4a5b74bef029b3592c54b6048650ee5f972c1a48) | 一个 c 启用 MINIAUDIO_IMPLEMENTATION，链接 winmm、ole32、uuid |

| 组别 | 起点 `fd20246` | `7a6de3c` | 本次 |
|---|---:|---:|---:|
| 严格整数 | 501 / 1,290 | 512 / 1,290 | 512 / 1,290 |
| 严格整数目标等权 | 37.06% | 37.81% | 37.81% |
| 浮点组 | 37 / 83 | 37 / 83 | 46 / 83 |
| 实际传入浮点 | 0 / 35 | 0 / 35 | 9 / 35 |
| 栈组 | 0 / 363 | 65 / 363 | 78 / 363 |
| 其中位置完整 | 0 / 150 | 56 / 150 | 65 / 150 |

与 `7a6de3c` 对比，浮点新增在 Chipmunk2D 8 处和 miniaudio 1 处，栈新增在 Recast 10 处和 Chipmunk2D 3 处。两组目标等权分别为 19.83% → 37.07%、15.44% → 21.36%。栈组有 3 处原有源码数目不符，都在位置不完整部分。没有新增数目、类别、XMM 宽度冲突。严格整数相对起点多 15 处、丢了 4 处，均在本次之前出现，原因涉及共享预算、前驱扫描与自动汇编视图。将这批项目转为公开回归语料，后续根据这四处定位的改动另记。

MSVC Release 全量 CTest 56/56。MinGW G++ 对修改的四个翻译单元做 C++20 语法检查。
