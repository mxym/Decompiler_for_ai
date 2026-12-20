# 八个独立项目上的首次跨函数参数测量

[路线 B、C](../ROADMAP.md)，基线 `58990b3`。测量从[易失寄存器保存](2026-12-20-native-live-temporaries.md)到[函数末尾与参数](2026-12-20-native-input-extents.md)的累计效果。下表固定为查看新项目结果前的代码版本，后续发现的回归另记。

## 输入

预先固定 8 个新项目和优化级别。MinGW-w64 GCC 15.2.0，Win64 共享库，`-g -gdwarf-5 -shared -Wl,--export-all-symbols`，C 使用 GNU11，C++ 使用 C++17。对同一构建剥除符号，把原调试信息导出到单独文件。[ground_truth.py](../../tools/native_call_benchmark/ground_truth.py) 对齐机器代码和 DWARF，DFA 只读取剥离后的库。表中只计严格整数调用点。

| 源版本 | 选项 | 基线 | 首次测量 | 调用点 |
|---|---|---:|---:|---:|
| [Lua `febad3d25`](https://github.com/lua/lua/tree/febad3d2559631411aaa9916597617ed5a76a185) | `-O2` | 1,223 | 1,255 | 1,957 |
| [LodePNG `95678a980`](https://github.com/lvandeve/lodepng/tree/95678a980e3f3d5633fa4a58a8d3e7b3854d64ee) | `-O3` | 88 | 88 | 109 |
| [ufbx `29903ab59`](https://github.com/ufbx/ufbx/tree/29903ab594e6c569e41ec1bf683aff23a5356116) | `-Os` | 1,141 | 1,151 | 1,727 |
| [Qhull `d1c2fc0ca`](https://github.com/qhull/qhull/tree/d1c2fc0caa5f644f3a0f220290d4a868c68ed4f6) | `-O1` | 398 | 407 | 1,241 |
| [muParser `609c98bfc`](https://github.com/beltoforion/muparser/tree/609c98bfc3d2e4d9547dcbb48403a3f3c9cdbb16) | `-O2` | 42 | 42 | 46 |
| [Clipper2 `4be465569`](https://github.com/AngusJohnson/Clipper2/tree/4be4655694d7e15e76ac6bfe9024fa534eed3428) | `-Os` | 388 | 388 | 543 |
| [Snappy `946606459`](https://github.com/google/snappy/tree/946606459314e55d029c85f9a8c46f8809467f0f) | `-O3` | 10 | 10 | 13 |
| [FreeType `696b5265e`](https://github.com/freetype/freetype/tree/696b5265ec9a5c8015d5def6ad46b6472446b76a) | `-O2` | 726 | 882 | 1,620 |

## 首次结果

严格参数匹配 4,016 → 4,223 / 7,256，无旧答案丢失。1,402 个目标等权 51.381% → 53.518%，完全没有匹配的目标 624 → 594。已知常量匹配 1,634 → 1,684。混合和栈组匹配 260 → 268 / 2,963，常量 127 → 139。只在 4 个项目上有严格集增益，FreeType 占新增调用点的 156 / 207。拆开看，提交 `0f6f90f` 时严格集已到 4,204，之后的边界处理在 Lua 增加 16 处、Qhull 增加 3 处。

CPU 精简会话，按[完整查找任务](../../tools/native_call_benchmark/measure_call_lookup.py)选择第一个引用、第一参数，依次查引用、单行正文、来源、原始指令。轮换先后顺序，各运行三遍，时间列取三次中位数，token 用 o200k_base。按选中引用有匹配的编译记录、且属于指定组筛选。完整列表计参数位置与数目，来源非空不计为正确来源。

| 组别 | 完整列表 | 来源非空 | 总 token | P95 token | 查询 P95 毫秒 |
|---|---:|---:|---:|---:|---:|
| 严格整数，1,153 项 | 617 → 643 | 1,151 | 282,251 → 282,196 | 284 → 284 | 1.844 → 1.976 |
| 栈，271 项 | 58 → 62 | 270 | 68,215 → 67,922 | 298 → 292 | 6.424 → 6.545 |

## 发现与后续修复

非严格整数额外组有 4 处少参标记，都指向 Clipper2 中同一个 `HorzSegSorter::operator()` 的 `.isra.0` 版本。源声明包括隐式对象指针，特化后的函数只读 RCX 和 RDX。另有一处 Lua 旧答案退回裸调用。上述结果已经记录，后续按开发样本处理。


回看 Lua 原始指令，跳表有第二个入口，在另一处也检查了选择值范围。函数末尾在 NOP 处结束，原先的全路径验证直接中止。现在仅在核对末条确为 NOP、间隙未转移控制流、下一独立函数入口有效时允许完成跳表检查。两处选择值、表基址和所有分支仍需通过验证。保留未闭合的函数边界，局部恢复 `luaZ_getaddr(rcx,rdx)`。合成反例见 [test_native_switch_closure.py](../../tests/test_native_switch_closure.py)。

修复后重跑同一批输入。严格整数再增 Qhull 4 处，合计 4,227 / 7,256。非严格整数额外组增 Lua 6 处，包含原先退回的那一处。混合与栈组增 Qhull 1 处。与首次测量相比，三组都没有丢失旧答案，未新增参数冲突标记。
