# DFA 全面实测评估基线（`c1681a7`）

> **日期**：2026-12-29 · **被测版本**：`dfa-win-x64-c1681a7\dfa.exe`（6,365,184 B，Release，`dfa 0.2.0`）  
> **配合文档**：[2026-12-29-full-audit-and-architecture-plan.md](./2026-12-29-full-audit-and-architecture-plan.md)（架构审计与阶段 B 优化蓝图） · **[2026-12-29-deep-evaluation-suite-report.md](./2026-12-29-deep-evaluation-suite-report.md)**（6 专项深度评估总报告 — 对本文的 `REPRO 3` 重叠跳表、DWARF `>4 MiB`、FH4 `--handlers` 分页、`mapped-edges`、`stack all_3_fail`、`xchg_before` ROI、`--gpu=auto` 退化及未提交 `XCHG` 截断细节均有重要补充与修正，**最新优先以此为准**）  
> **定位**：纯只读评估与基线采集。**未修改任何生产代码**，工作区原有的 `src/core/native_stack_calls.cpp` 未提交改动保持原样。所有自建工程、脚本与原始结果存于 `E:\dfa-eval-20261229\`（已清理大体积临时 `.bin` 与 IDA/Ghidra 项目缓存）。  
> **对照工具**：IDA 9.2 Pro（`idat.exe -A`，独立空 `IDAUSR`）· Ghidra 12.1 DEV（`analyzeHeadless.bat`，独立临时项目）· 本地硬件 Core Ultra 9 275HX (24C/24T) · 31.4 GiB RAM · RTX 5060 Ti (36 CU, 16,310 MiB OpenCL 3.0 CUDA) · `D:` NTFS / `E:` exFAT (Samsung T7)。

---

## 一、核心结论速览

本轮实测把阶段 A 中多个 `[推演/潜在]` / `[待验证]` 风险全部转化为**硬数据与可复现证物**，同时**推翻了两个过度悲观的直觉假设**：

1. **`c1681a7` 的 1,141 个 `assembly_only`（5.02%）里，926 个（81.2%）是 1–2 指令极简桩**（如 `ret`），保留汇编对 AI token 最优；真正值得降低的非平凡回退仅 **215 个（0.95%）**（117 个 SIMD/标量浮点 RMW、35 个位掩码 RMW、26 个条件位测、19 个含间接跳转大函数、10 个 throw 块、8 个 64 位魔数除/移位）。
2. **后台 `xref &` 对非 xref 前台查询几乎无阻塞**（`rustc_driver` 172.6 MiB 上并发 `explain entry 12` 的 P50=0.03 ms、P95=0.24 ms、max=0.27 ms），但 **EOF 立即退出会无超时阻塞 7.5 秒**；而 **8 进程并发冷建不同文件 xref 时确实复现了 `CacheLock` 静默丢写（8/8 退出码 0，仅 7/8 `.qix` 落盘）**。
3. **当前 RTX 5060 Ti `--gpu=on` 在全部测试负载（64–172.6 MiB）上都慢于纯 CPU `--gpu=off`（2.15×–6.0×）**，根因是 `thread_local` 冷 OpenCL JIT 约 ~175–220 ms 开销 + 无二进制缓存；CPU `LiteralIndex` 暖查询仅 0.6–1.1 ms。
4. **`exFAT` 移动 SSD（本机 `E:\`）直接复现了 >256 MiB 零缓存退化**：官方未入 CTest 的 `test_native_xref_large_code.py` 在 `E:\` 上失败（返回 0 个 `.qix` 文件）。
5. **三方公平对照（自建 MSVC 19.50 FH3/FH4 + MinGW GCC 15.2 + Rust 1.93.1 + Linux ELF64 GCC 11.4 套件）实锤了 Win64 基准之外的五大真实断层**：
   - **ELF64 计算跳转 VM (`vm_threaded_2level`)**：同源 C++，DFA Win64 恢复 878 tok / 8 个 handler，**ELF64 仅 114 tok 断在 `jmp rdx`（0 个 handler）**；而 IDA 9.2 (4,107 chars) 与 Ghidra 12.1 (5,373 chars) **全部完整恢复**。
   - **ELF64 `SymbolRootsOnly` 与 `.eh_frame` LSDA**：`.init_array` 与函数指针表静态函数 xref 全为 **0**（IDA=1/2/2，Ghidra=3/3）；全部 ELF `handlers` 报 **`handlers requires PE unwind metadata`**。
   - **跨函数 ABI 缺口**：相互递归 (`rec_odd`/`rec_even`)、3 跳转发 (`wrap3_entry`)、零参数 (`call_zero_args`) 上，IDA 与 Ghidra 均完整恢复，DFA 均为裸 `jmp`/`call`。
   - **64 位魔数除法 (`div64_magic`)**：IDA 恢复为 1 行 `a1 / 0x89 + a1 % 0x49`，DFA 仍为 13 行原始 `umulwide`（Ghidra 亦偏原始 `auVar1._8_8_`）。
   - **反超/差异化实证**：`huge_func_over_4096_ops` 上 **IDA 9.2 返回 `decompile_none` 失败**，DFA 成功输出（但暴露了 `explain≠decompile` 的 `LargeBodyPages` 缺陷）；`seh_try_except_finally` 上 IDA 误落入 `LABEL_5: n10=10;` 漏掉 `__except` 与 `AbnormalTermination()`；`cff_with_calls_opaque` 上三家均未消除恒真谓词 `(x*(x+1))&1==0`；`vm_call_threaded`、Rust `panic=unwind`、`setjmp`/`longjmp` 与 C++20 协程上现有工具普遍薄弱。

---

## 二、代码耦合与技术债量化指标

基于 `src/` 全部 169 个文件（112,402 行）的静态依赖与模式扫描：

| 指标 | 实测计数 | 影响文件数 | 架构含义 |
|---|---:|---:|---|
| 头文件 fan-in Top 3 | `native_function.hpp` **45** / `native_decode.hpp` **40** / `native_image.hpp` **27** | — | 牵一发动全身的超级扇入头 |
| 源文件 fan-out Top 4 | `native_query.cpp` **21** / `native_flow.cpp` **19** / `native_function.cpp` **17** / `native_refs.cpp` **16** | — | 高度耦合编排层 |
| `sysv_abi()` 分支 | **247** | **31** | 全局单布尔量渗透全库 |
| `go_code()` 分支 | **103** | **29** | 缺函数级 `AbiDescriptor` |
| `!switches.empty()` / `!code.switches.empty()` bailout | **62** | **20** | 大面积全函数放弃 |
| `read_data()` 双倍解码调用点 | **52** | **18** | 对比仅 9 处 `read_data_selected()` |
| `vectorcall_entry()` 拉黑检查 | **52** | **22** | 未建模为 ABI 变体 |
| `gnu_roots` vs `msvc_roots` | **27** vs **17** | **8** vs **6** | EH 逻辑严重不对称 |
| 硬编码 `budget/fuel/remaining/limit/...` 阈值 | **156** | **49** | 碎片化燃料上限与顺序饥饿 |

---

## 三、`c1681a7` 在 54 份 Win64 主基准上的精确剩余缺口分类

数据来源：`E:\dfa-abi-1228-1013\edges\report\{summary.json,differences.csv}`（2026-12-29 01:55 生成，对应 `c1681a7` 构建）。

### 3.1 总量与三方对齐

| 指标 | 分母 | DFA `c1681a7` (macro) | IDA 9.2 (macro) | Ghidra 12.1 (macro) |
|---|---:|---:|---:|---:|
| `body` / `instruction_size` | 22,744 / 24,980 | **100.00% / 100.00%** | 99.54% / 99.84% | 98.54% / 99.70% |
| `jcc`（入口视图） | 235,301 | 235,178 (99.93%) | **235,294 (100.00%)** | 234,847 (99.78%) |
| `switch` / `switch_edges` | 349 / 3,706 | **349 / 3,706 (100%)** | **349 / 3,706 (100%)** | 333 / 3,614 (93.70%) |
| `calls` / `xref` | 58,819 | **58,818 / 58,818 (99.97%)** | **58,818 / 58,819 (100%)** | 56,734 / 56,852 (97.78%) |
| `strict` | 25,163 | **22,470 (86.44%)** | 22,457 (85.84%) | 20,072 (86.86%) |
| `strict_with_values` | 25,163 | **22,409 (86.25%)** | 22,342 (85.59%) | 18,713 (82.51%) |
| `constant` | 11,429 | 10,237 (87.78%) | **10,900 (91.79%)** | 8,190 (76.82%) |
| `stack` | 5,360 | 4,359 (76.10%) | 4,649 (86.22%) | **4,767 (90.26%)** |
| `float` | 1,323 | 1,101 (70.83%) | 845 (72.03%) | **1,163 (78.59%)** |
| `zero` | 1,039 | 683 (57.03%) | 681 (70.74%) | **911 (95.43%)** |
| `target`（正文可定位） | 58,819 | **57,612 (98.30%)** | 57,067 (96.60%) | 56,481 (97.37%) |

注：唯一剩余缺失的调用/引用是 `gcc-bzip2` 位于 `exit(3)` 后的死代码（`0x45430 -> 0x51248`）；零错误常量、零非法调用/引用、零额外虚假跳表边。

### 3.2 剩余失败状态与交叉归因（指导阶段 B 精准攻克）

| 类别 | DFA 失败总数 | **两参考均对（可确定回收）** | 仅 IDA 对 | 仅 Ghidra 对 | 三家全败 | 独立目标/调用方 | 主要状态构成 |
|---|---:|---:|---:|---:|---:|---:|---|
| `strict` | 2,754 | **1,670** | 586 | 177 | 321 | 1,128 / 1,481 | `snapshot` 1,125 · `raw_transfer` 889 · `no_visible_call` 490 · `physical_evidence` 189 |
| `stack` | 1,001 | **496** | 26 | 29 | **450** | 410 / 539 | `under_arity` 353 · `raw_transfer` 318 · `snapshot` 204 · `no_visible_call` 62 · `physical` 50 · `over_arity` 14 |
| `float` | 222 | **123** | 11 | 40 | 48 | 96 / 133 | `raw_transfer` 148 · `snapshot` 53 · `no_visible_call` 10 |
| `zero` | 356 | **194** | 29 | **92** | 41 | 134 / 212 | **`raw_transfer` 302 (84.8%!)** · `snapshot` 49 · `no_visible_call` 5 |

- **Top 阻塞项目**：`strict` → `gcc-quickjs` (312), `lua` (309), `clang-quickjs` (305), `qhull` (235), `webp` (167)；`stack` → `clang-quickjs` (169), `gcc-quickjs` (98), `imgui` (75), `ufbx` (53), `pugixml` (51), `mimalloc-o3` (50)；`zero` → `imgui` (106, 104 为 `raw_transfer`), `webp` (67, 64 为 `raw_transfer`), `mimalloc-o3` (62, 54 为 `raw_transfer`)。
- **`stack` 中 `all_3_fail = 450`（45%）** 说明近半剩余栈参数差异属于编译期优化消除/结构体拆分/真值口径边界，**不应**通过猜测强行抬分；**真正的高价值净增池是 `both_ref_ok`（`strict` 1,670 / `stack` 496 / `float` 123 / `zero` 194）** 与 **`zero` 的 `raw_transfer` 302 处**。

### 3.3 全部 1,141 个 `assembly_only` 精确构成

| 类别 | 数量 | 占比（占 1,141 / 占 22,744） | 典型样本 |
|---|---:|---:|---|
| `tiny_1_2`（1–2 行桩/空返回） | **926** | 81.2% / 4.07% | `benchmark-o1 0x1430`: `ret` |
| `simd_vec`（>=3 行含 XMM/YMM） | **117** | 10.3% / 0.51% | `benchmark-o1 0x1986`: `mov rax,[rcx+152]; addsd xmm1,[rax+40]; movsd [rax+40],xmm1; ret` |
| `other_alu`（位运算/内存 RMW） | **35** | 3.1% / 0.15% | `box2d 0xb140`: `not edx; and [rcx+8], edx; ret` |
| `branch_cond`（条件测试/SETcc） | **26** | 2.3% / 0.11% | `jsoncpp 0xf190`: `test byte ptr [rcx+8], 3; setz al; ret` |
| `indirect_jmp_thunk`（含 51+ 行大函数） | **19** | 1.7% / 0.08% | `box2d 0x4300`: 348 行 `movaps [rsp], xmm6..` |
| `has_call`（短抛异常/清理块） | **10** | 0.9% / 0.04% | `gcc-charls 0x3fc5e`: 5 行 `call ...; throw_jpegls_error(21)` |
| `shift_rot`（64 位魔数除/移位） | **8** | 0.7% / 0.04% | `benchmark-o1 0x38bc0`: `imul rdx, rax; shr rdx, 47` |

**修正阶段 C 验收指标**：不再要求总 `assembly_only` 降到 `<2%`（926 个极简桩保留汇编最省 token），改为**将非平凡 `>=3` 行回退从 215（0.95%）降至 `< 50`（< 0.22%）**。

---

## 四、自建多编译器/多平台复杂套件与三方公平对照

构建于 `E:\dfa-eval-20261229\suites\`（16 份 stripped/debug 产物，涵盖 **MSVC 19.50 `/EHs` FH4 & FH3**、**MinGW GCC 15.2 Win64**、**Rust 1.93.1 `panic=unwind`**、**WSL Linux ELF64 GCC 11.4**）。原始 JSON 存 `E:\dfa-eval-20261229\{suite_results.json,ida_compare.json,ghidra_*.jsonl}`。

### 4.1 整库冷开耗时对照（ms）

| 二进制 | 体积 | DFA `c1681a7`（全导出 5 类查询） | IDA 9.2 Pro | Ghidra 12.1 DEV |
|---|---:|---:|---:|---:|
| `eh_msvc_fh4.dll` | 15.0 KB | **27.7 ms** | 2,746 ms (99×) | 18,104 ms (653×) |
| `cfg_cff_gcc.dll` | 112.1 KB | **18.5 ms** | 2,147 ms (116×) | — |
| `vm_gcc.dll` | 50.8 KB | **13.2 ms** | 2,067 ms (157×) | — |
| `vm_elf.so` | 14.3 KB | **12.3 ms** | ~2,000 ms | 8,109 ms (659×) |
| `elf_blindspot.so` | 14.3 KB | **13.5 ms** | 1,461 ms (108×) | 7,305 ms (541×) |
| `dftype_gcc.dll` | 68.9 KB | **15.6 ms** | 1,965 ms (126×) | 20,099 ms (1,288×) |

### 4.2 关键复杂能力逐项对照

| 专项场景 | DFA `c1681a7` 实测 | IDA 9.2 Pro 实测 | Ghidra 12.1 DEV 实测 | 结论 |
|---|---|---|---|---|
| **MSVC FH4/FH3** `eh_nested_rethrow` / `eh_ctor_unwind` / `eh_recursive` | `handlers` 精准输出嵌套 `try#1 in #2`、`rethrow`、续行 PC 与析构偏移；但 `explain` 无 `try/catch` | `TRY` / `#wind=2/3` 结构化伪 C | **`try=false`（全部漏出结构）** | DFA 元数据强于 Ghidra；缺结构化入正文 |
| **MSVC SEH** `seh_try_except_finally` | `handlers` 输出 `finally/filter/except`；`explain` 缺 `__try/__except` | 输出 `TRY`，但**错误穿透 `RaiseException` 至 `n10=10;` 漏 `__except` 与 `0x10`** | 输出 `try=true` | 存在超越 IDA 9.2 的语义正确性机会 |
| **Rust `panic=unwind`** `rust_panic_unwind_demo` | **`EH_LINES=0`**（`exception paths not traversed (handler +0x138c0)`） | 未测 | 未测 | Rust unwind 完全空白 |
| **ELF64 LSDA** `eh_elf` / `elf_blindspot` | **全部报 `HD_ERR: handlers requires PE unwind metadata`** | 识别 `TRY` | 识别 `try=true` | ELF 异常处理 100% 盲区 |
| **`setjmp`/`longjmp`** `eh_setjmp_longjmp` | 普通 `if call(__intrinsic_setjmp).eax`；**`scope` 误标 `interrupt transfer`** | 普通调用（未标二次返回） | 普通调用 | 三家均弱（差异化机会） |
| **C++20 协程** `run_coro_driver` | 原始 `call mem64[rbx] [rcx=rbx]` 循环 | 原始循环 | 原始循环 | 三家均弱（差异化机会） |
| **ELF64 静态种子** `elf_blindspot.so` | `.init_array` **0 xref**；`fp_table_a/b` **0 xref**；`unresolved jumps=10` | `1 / 2 / 2` xref | `3 / 3` xref | `SymbolRootsOnly` 实锤漏召回 |
| **ELF64 `libc memset`** `elf_exported_entry` | `rdi=call(+0x1110 -> got:memset).rax`（无参数） | — | — | SysV 缺 `libc` 契约 |
| **不可约循环** `cfg_irreducible` | **157 tok，仅 1 个清晰 `goto`** | 363 chars, `GOTO` | — | DFA 表现优异且更紧凑 |
| **无调用 CFF** `cff_no_calls` | raw `loop` + `[rsp+12]`（425 tok） | raw `n10` + `GOTO`（782 chars） | — | 两家均未反平坦化 |
| **带调用 CFF + 恒真谓词** `cff_with_calls_opaque` | **未消 `((x+1)*x)&1`**；ELF 下 585 tok `GOTO` | **未消 `((a1*(a1+1))&1)`** | — | 真实 `Bottom` + 模 2/奇偶域机会 |
| **可写 `.data` 表** `cfg_writable_table` | `jmp rax ; partial: unresolved`（漏 4 目标） | 直接打印 `switch(a1)`（**未提示可被 `cfg_patch_table` 改写！**） | — | DFA 应输出带 `[mutable@patch]` 标记的候选目标 |
| **超大单函数 >4096 op** `huge_func_over_4096_ops` | **成功输出**，但 **`explain ≠ decompile`**（GCC len 382 vs 441；MSVC 264 vs 365） | **`ERR=decompile_none` (49.5 ms 失败!)** | — | DFA 抗规模更强；必修复 `LargeBodyPages` `explain=false` |
| **Win64 computed-goto VM** `vm_gcc::vm_threaded_2level` | **878 tok，恢复全部 8 个 handler `switch`** | 4,147 chars, `SW` | — | Win64 表现优秀 |
| **ELF64 computed-goto VM** `vm_elf::vm_threaded_2level` | **114 tok，死在 `jmp rdx`（0 个 handler!）** | **4,107 chars, `SW`（全部 8 handler）** | **5,373 chars, `SW`（全部 8 handler）** | **同源 ELF64 断崖式落后！** |
| **Call-threaded VM** `vm_call_threaded` | 未解析 `call mem64[rbx+rax*8]` | 未解析 | 未解析 | 三家均弱（差异化机会） |
| **64 位魔数除** `dftype_gcc::div64_magic` | 13 行原始 `umulwide` | **`return a1 / 0x89 + a1 % 0x49;`** | `auVar1._8_8_` 原始 128 位 | 缺 64 位 `high_divisor`/`Reciprocal` |
| **相互递归 SCC** `rec_odd`/`rec_even` | 原始 `jmp rec_even`（0 实参） | `rec_even(a1-1, a4, a5, a6, a2, a3+2)` | 完整 6 参原型 | 缺 SCC 相互递归不动点 |
| **3 跳转发包装** `wrap3_entry` | 裸 `jmp +0x1580 -> wrap2` | `return wrap2(a1..a6)` | 直接化简出完整算式 | 缺多跳转发矩阵 |
| **零参数调用** `call_zero_args` (Win64 & ELF) | 裸 `call zero_arg_bump; call zero_arg_getter` | `zero_arg_bump(); return zero_arg_getter()+1;` | 完整 `zero_arg_bump(); zero_arg_getter();` | 实锤 38.4 pt 差距成因 |
| **MI + RTTI + STL** `cpp_mi_rtti_stl` | 1,964 tok、`GOTO`、无类/STL 恢复 | 6,293 chars、`GOTO`、识别 `_M_invoke` 签名 | — | 缺 `TypeStore` / OFG / STL 识别 |

---

## 五、性能、并发、GPU 与大文件缓存实测（RTX 5060 Ti + `rustc_driver`）

原始数据存 `E:\dfa-eval-20261229\perf_gpu_results.json`。

### 5.1 GPU（RTX 5060 Ti 16 GiB OpenCL 3.0）vs CPU（24C AVX2）搜索

| 场景 | `--gpu=off` (CPU) | `--gpu=on` (RTX 5060 Ti) | 结论 |
|---|---:|---:|---|
| `rustc_driver` (172.6 MiB) 单关键词冷搜 (k=1) / 多词 (k=2..32) | 193.9 ms (冷盘) / **59.5–64.3 ms** | 309.2 ms / **261.6–285.3 ms** | GPU 慢 **4.3×–4.6×**（冷 JIT ~210 ms） |
| `rustc_driver` 会话首搜 / 后 5 词暖搜 | **44.4 ms** / **0.6–1.1 ms** | 218.9 ms / 0.7–2.2 ms | CPU `LiteralIndex` 已亚毫秒，GPU 冷启纯亏 **+175 ms** |
| 饱和 `BlockMask` 64 MiB (k=1..32) | **37.8–43.3 ms** | 248.8–279.3 ms | GPU 慢 **6.0×**（内存带宽下 k=2..15 退化被前缀过滤掩盖） |
| 64 MiB 2,000 命中/4 MiB (`ov_low`) | **86.6 ms** | 338.9 ms | GPU 慢 **3.9×** |
| 64 MiB 6,000 命中/4 MiB (`ov_high`，触发 4096 溢出丢弃!) | **197.6 ms** | 425.4 ms | CPU 自身随命中翻 2.3×；GPU 叠加冷启慢 **2.15×** |

### 5.2 后台 `xref &`、锁竞争与 `exFAT` 大文件缓存

| 测试项 | 实测结果 | 判定 |
|---|---|---|
| `rustc_driver` (172.6 MiB) 后台 `xref &` 时前台 `explain entry 12` (×30) | **P50=0.03 ms · P95=0.24 ms · max=0.27 ms** | 良好（非 xref 前台不阻塞） |
| `rustc_driver` `xref` 后台总耗时 / 暖重开 / 未解间接边 | **7,636.3 ms** / **45.6 ms** (167×) / **`unresolved calls=51,923; jumps=14,636`** | 真实大 Rust DLL 上间接调用未解量极高 |
| `xref entry 4 &` 后**立即关闭 stdin (EOF)** | **进程退出被阻塞 7,475.8 ms** | **实锤无取消机制** |
| 4 进程并发冷建**同一文件** (`cargo.exe` 28.3 MiB) | 全 `rc=0` (~727 ms)，生成 1 个 2.81 MiB `.qix` | `XrefBuildLock` 正常 |
| 8 进程并发冷建 **8 个不同文件** (`CacheLock`) | 全 `rc=0`，**仅 7 / 8 `.qix` 落盘（1 份静默丢失!）** | **实锤 `LOCKFILE_FAIL_IMMEDIATELY` 丢写** |
| `test_native_xref_large_code.py` 在 `E:\` (**exFAT**) | **失败**：`ValueError: not enough values to unpack (expected 1, got 0)` | **实锤非 USN 卷 >256 MiB 零磁盘缓存** |

---

## 六、已现场复现的具体 Bug 清单（交优化任务直接回归）

| # | 复现项 | 实测现象（`c1681a7`） | 源码定位 |
|---|---|---|---|
| 1 | APX `JMPABS` 接受非法 `#UD` 保留位 | `D5 07 A1 <addr>`（`R=X=B=1`）仍被解码为 `jmpabs 0x180001020` | `src/core/native_apx.cpp:534` |
| 2 | `LargeBodyPages` >4096 op `explain≠decompile` | `cfg_cff_gcc` (382 vs 441 B) / `cfg_cff_msvc` (264 vs 365 B) | `src/core/native_function.cpp:6492` |
| 3 | 十进制 `rva` 回传误开错误函数 | `explain entry 2` 返回 `rva:4847`（`0x12ef`）；随后 `explain 4847 2` **静默打开 `0x4847` (`rva:18464`)** | `src/cli_output.hpp:102,174` |
| 4 | `--session-compact` 删除 `search` 命中 `at` | `search XML` 只返 `{"offset":114947}`；回传报 `ambiguous address`（8 页后更会错解） | `src/cli_output.hpp:174` |
| 5 | `search  XML` 双空格 0 命中 | `search  XML` → `hits:[]`；`search XML` → 12 命中 | `src/cli_output.hpp:265,268` |
| 6 | `xref 1000&` 报错 | `invalid xref address` | `src/cli_output.hpp:524-525` |
| 7 | `ghidra 1000` 会话内不可用 | `unknown session command: ghidra` | `src/cli_output.hpp:277-280` |
| 8 | `--max-depth=5` 静默忽略 | `--max-depth=5 --header --json` 退出码 0、无报错 | `src/main.cpp:143` |
| 9 | 非 xref 模式缺结构化 `coverage` | `--explain=9ee0 --json` 仅含 `lines`/`limited`/`next_skip`/`scope` | `src/cli_output.hpp:183` |
| 10 | `CacheLock` 8 并发不同文件丢写 | 8/8 `rc=0`，仅 7/8 `.qix` 落盘 | `src/core/native_cache.cpp:289` |
| 11 | `exFAT` >256 MiB 零缓存 | `test_native_xref_large_code.py` 在 `E:\` 断言 0 `.qix` 失败 | `src/core/native_cache.cpp:99` |
| 12 | `xref &` EOF 阻塞退出 | 进程退出挂起 **7,475.8 ms** | `src/cli_output.hpp:586` |
| 13 | 未提交 `XCHG r1, r2` 伪造 freshness（源码确认） | 强制 `direct=true, full_result=true`；另 `leaves[32]` 按调用点 PC 索引 | `src/core/native_stack_calls.cpp:940-955,2038` |

*(注：本轮 `REPRO 3` 用手工 `.text` 可写表构造的 1 字节重叠用例因表本身不可信而在重叠前已被标为未解，未触发 `discover()` 回退，故不列为已复现项；该逻辑仍属源码确认 `[已证实]`。此外 `big_dwarf_4m.so` 实际 `.debug_info` 为 640 KB 未超 4 MiB，如需动态触发 4 MiB 上限可由优化任务在阶段 C 扩充至 >4.5 MiB 复测。)*

---

## 七、可复现资产清单（供优化任务直接复用）

- `E:\dfa-eval-20261229\suites\`：`eh_suite.cpp`、`eh_suite_rust.rs`、`cfg_cff_suite.cpp`、`vm_suite.cpp`、`dataflow_type_suite.cpp`、`elf_blindspot_suite.cpp`、`build_msvc.cmd`、`build_elf.sh` 及 `bin/` 下 16+ 份已编译产物。
- `E:\dfa-eval-20261229\`：`run_eval.py`、`run_ref_compare.py`、`ida_eval.py`、`EvalGhidra.java`、`bench_perf_gpu_concurrency.py`。
- 原始结果：`suite_results.json`、`ida_compare.json`、`ghidra_*.jsonl`、`perf_gpu_results.json`。
- 建议优化任务在完成阶段 B 后直接复用同一批套件与 `E:\dfa-abi-1228-1013` 基准口径进行前后对拍（**零调参过拟合**）。
