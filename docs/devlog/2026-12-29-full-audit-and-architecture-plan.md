# DFA 全项目深度研究与系统性优化蓝图

> **日期**：2026-12-29 · **审计基线**：`c1681a7`（另含工作区未提交的 `src/core/native_stack_calls.cpp` 改动，已原样保留并完整纳入审计）  
> **配套实测基线**：[2026-12-29-empirical-evaluation-baseline.md](./2026-12-29-empirical-evaluation-baseline.md)（首轮基线与耦合指标） · **[2026-12-29-deep-evaluation-suite-report.md](./2026-12-29-deep-evaluation-suite-report.md)**（6 专项深度评估总报告 — **最新口径与修正优先以此为准**，含 `mapped-edges` 91.08%、`stack all_3_fail` 87% 死尾参数、Rust `panic=unwind` 根因 `native_exception.cpp:241`、DWARF 单 CU `max_dies=131,072` 修正、`sw_bucketed` 与 `.rdata` 单字节重叠复现、RTX 5060 Ti 2 GiB `--gpu=auto` 负收益、`__vectorcall` 静默截断、未提交 `native_stack_calls.cpp` 复核及 9 任务 AI 评分）  
> **阶段**：阶段 A（全面研究与规划）。本轮未修改任何生产代码。  
> **证据分级标记**：本文对每条关键发现显式标注 **`[已证实]`**（源码/二进制/实测直接确认）、**`[推演/潜在]`**（由已证实逻辑推演出的边界风险或组合失效）与 **`[待验证]`**（需要实验/基准进一步证实的设想）。  
> **复用已有研究**：本文不重复 `docs/devlog/` 既有实验及 `D:\小玩具\玩具开发\DFA-参考构建-*.md` 对 Hex-Rays 与 Ghidra 的局部拆解结论，而是在其上完成全项目系统性审计与统一架构设计。

---

## 执行摘要（先读这一页）

DFA 在 2026-12-15 至 2026-12-28 的 **14 天内产生了 617 次提交**，源码膨胀至 **169 个文件、5,659.5 KB、112,402 行 C++20**（其中前 3 个巨型文件 `native_function.cpp` / `native_call_inputs.cpp` / `native_callsite.cpp` 合计 **21,875 行，占全库 19.5%**；前 10 个文件占 **42%**）。在 54 份 stripped MinGW Win64 DLL 基准上，DFA 已在**冷启动延迟（40 ms vs IDA 2,683 ms vs Ghidra 22,569 ms）**、**同语义函数 token 消耗（比 IDA 少 24.0%、比 Ghidra 少 29.9%）**、**严格整数调用（`c1681a7` 已达 22,470/25,163，按项目等权 86.44%，反超 IDA 85.84%）** 和 **浮点调用（83.22%，总数超过 IDA）** 上建立了明显优势。

但全量源码审计揭示了一个**决定天花板的根本性结构问题**：

> **DFA 当前最大的障碍不是缺少某几条规则，而是缺少统一的底层 IR、CFG、SSA、MemorySSA、值域格与 ABI/类型摘要层。**  
> 全库共存在 **52+ 套相互独立、手写维护、语义不一致、预算各自耗尽的私有数据流/抽象解释/寄存器栈跟踪引擎**（CFG/Switch/EH/Layout 域 **18+ 套**、数据流/SSA/Leaf/Value/Origin 域 **24 套**、ABI/Call/Peer/Return/Callback 域 **10+ 套**，另加 `native_xref_flow` 与 `native_noreturn` 内部验证器）。

这直接导致了当前“发现一个失败样本 → 在某个局部引擎里打补丁 → 引发跨模块不一致或顺序相关回归”的研发循环。仅在近 100 次提交中，`native_callsite.cpp` 就被改动 28 次，`native_flow.cpp` 18 次，`native_call_inputs.cpp` 17 次，`native_query.cpp` 17 次，`native_function.cpp` 16 次。

**五项最关键的已证实发现：**
1. **未提交的 `src/core/native_stack_calls.cpp` 改动存在 1 个确定性健全性 Bug 与 1 个顺序相关 Bug**：`XCHG r1, r2` 无条件将双侧标记为 `direct=true, full_result=true`（凭空伪造 `fresh=64, bits=64` 并清除 `original`）；`leaves` 缓存按**调用点 PC**（而非被调目标 RVA）索引且硬上限为 32，违反自身无序无关契约；`preserved()` 未接入 `confirm_stack_peer` / `all_self_calls` / `bind_registers`。
2. **底层的三个结构性“隐形天花板”**：
   - `fixed_width::Facts::empty()` (`native_value_bits.hpp:19`) **混同了 `BOTTOM`（不可达/矛盾）与 `TOP`（未知）**，从根本上阻止了死边消除与 SCCP。
   - `native_scalar_ssa.cpp` **不是真正的剪枝 SSA**（无 Lengauer-Tarjan `idom`、无 DF/IDF、无 Braun phi；硬限制 `ops in [5,256]`、`max_blocks=63`、无 XMM、无 `AH..BH`、无不可约图、无 switch、无 MemorySSA）。
   - `native_regions`/`native_cold`/`native_rejoin`/`native_schedule`/`native_state_dispatch`/`native_layout` 存在大面积**全函数级 bailout**：即使是一个**完全已证实闭合**的 switch 表，也会让循环精简、共享尾部、冷热分支折叠、额外字段追踪等 Pass 整函数放弃；`discover()` (`native_flow.cpp:417`) 遇单处字节重叠即丢弃**全函数所有已恢复跳表**；`state_dispatch` 禁止函数内出现**任何一条 `CALL`**。
3. **跨平台与复杂程序存在重大盲区（未在 54 份 MinGW Win64 DLL 指标中暴露）**：
   - **异常处理**：无 ELF/Itanium `.eh_frame` LSDA 解析；Win64 LSDA 仅支持 `LPStart==0xff` 与 `uleb128` 编码且 `gnu_type()` 仅支持 `0x9b` 导入 `_ZTI*`；FH3 拒绝旧魔数 `0x19930520/21`；FH4 拒绝 `flags & 128`；**完全缺失** Rust `rust_eh_personality`/panic、C++20 协程帧元数据与 `setjmp`/`longjmp`；主 `FlowSession` CFG 不含任何 EH 边。
   - **ABI 与类型**：`Image::sysv_abi()` 是全局单布尔值 `symbols != nullptr`（无函数级 CC）；SysV AMD64 缺少 `WinStackCalls`/`WinEntryReads`/`CallPeers`/无调试信息浮点传参；Go 仅限 pclntab 与栈检查折叠；`__vectorcall` 被全局拉黑；**无 PDB/DWARF 时完全没有自动结构体/类/联合体/枚举/多继承类型推断求解器**；`native_debug.cpp` 有 `.debug_info <= 4 MiB` 硬上限。
   - **Xref 与大文件**：ELF/Mach-O 使用 `SymbolRootsOnly`（仅以导出函数为根，遗漏 `.init_array`/`.eh_frame`/静态函数/虚表目标）；初始 `trace()` 单线程；后台 `xref &` 期间 `external_entries` 用 `try_to_lock` 静默丢边且 EOF 会无超时阻塞；`CacheLock` 遇锁冲突**静默丢写**；非 USN 卷（如 exFAT）>256 MiB **完全禁用磁盘缓存**；各缓存预算独立叠加，大文件最坏 RSS 可达 600+ MiB；`LargeBodyPages::page` (`native_function.cpp:6492`) 硬编码 `explain=false`。
4. **AI 自主使用与 CLI 一致性摩擦**：`--session-compact` 丢失 `search` 命中的 `at` 且 `lines[].rva` 输出**十进制**（与正文十六进制混合，复制回传会被解析为十六进制）；非 xref 模式缺失结构化 `coverage`；`--ghidra` 缺失于 `--help` 与 `--session`；`--max-depth` 未文档化且静默忽略（已现场复现）；`search  XML` 双空格将前导空格拼入搜索词导致 0 命中（已现场复现）；`xref 1000&` 报错（已现场复现）；缺失 `sections`/`exports`/`imports`/`vtables`/`callgraph`/`batch`/会话内实时重命名与结构体提交。
5. **本机硬件算力严重闲置**：本机具备 **Core Ultra 9 275HX (24C)**、**31.4 GB RAM**、**NVIDIA RTX 5060 Ti (36 CU, 16,310 MiB VRAM, OpenCL 3.0)** 与 **Intel Graphics (64 CU, 16,763 MiB 共享)**，但当前 `gpu_device.cpp` 使用 **`thread_local` 冷 JIT 编译（无二进制缓存）+ 全阻塞 `CL_TRUE` 传输 + 仅用 1/8 VRAM（上限 2 GiB）+ 4096 命中溢出即整块丢弃回退 CPU**。

**核心策略**：不要继续在 52 套局部引擎上叠补丁。用 **6 个有明确依赖关系的集中阶段（Phase 0 → Phase 5）**，首先用小手术修复已证实的健全性/锁/缓存/CLI 缺陷，随后建立**单一按需底层分析底座**（64 位 `BinaryImage` + `X86Transfer` + 真实 `Bottom` 的 `KnownFacts` + Braun 2013 剪枝 SSA + `MemorySSA` + 一等 `EhGraph` + `SCC` 跨函数 ABI/摘要不动点），把分散的 52 套微引擎分批迁移并删除，最终在全项目真实集 + 自建复杂测试家族（EH/CFG/CFF/教学 VM/类型/GB 级规模）+ 独立盲测集 + IDA/Ghidra 公平三方对照上统一验收。

---

## 一、当前 DFA 整体架构及模块关系

### 1.1 规模与演化特征 `[已证实]`

| 指标 | 实测值 |
|---|---|
| 源码文件数 / 体积 / 行数 (`src/`) | 169 个文件 / 5,659.5 KB / 112,402 行 C++20 |
| 2026-12-15 以来提交数 | 617 次（约 44 次/天，典型的测试驱动高频修补） |
| 体积 Top 5 文件 | `native_function.cpp` (7,840 行 / 420 KB)、`native_call_inputs.cpp` (7,019 行 / 382 KB)、`native_callsite.cpp` (7,016 行 / 381 KB)、`native_flow.cpp` (4,787 行 / 240 KB)、`native_local.cpp` (4,728 行 / 255 KB) |
| 近 100 次提交变更最频文件 | `native_callsite.cpp` (28)、`native_flow.cpp` (18)、`native_call_inputs.cpp` (17)、`native_query.cpp` (17)、`native_function.cpp` (16)、`native_function.hpp` (14)、`native_switch.cpp` (11)、`native_local.cpp` (9) |
| 第三方离线依赖 | Zydis（内置静态）+ `dfa_visible` 快速缓存、Zycore-C、miniz、abseil `demangle.cc`、OpenCL 1.2 头文件（可选运行时加载） |
| 测试文件 (`tests/`) | 77 个文件 / 2,945.3 KB（Windows CTest 注册 65 项：7 C++ 单测 + 56 Python 套件 + 2 GPU；另有 `test_native_xref_{large_code,oversize,runs}.py` 3 项未入 CTest） |

### 1.2 实际数据流与分层架构图 `[已证实]`

```mermaid
flowchart TD
    CLI["src/main.cpp + header_cli.cpp + cli_output.hpp"] --> Q["native_query.cpp (Session / FunctionHistory LRU 128MiB)"]
    Q --> IMG["Format Layer: mapped_file / pe_layout / minidump / native_elf / native_macho / native_coff / native_go / native_debug / native_pdb"]
    IMG --> DEC["Decode Layer: native_decode.hpp + dfa_visible (1792 TLS slots) + native_apx.cpp"]
    
    Q --> SRCH["Search Layer: search.cpp + search_avx2 + search_blocks + search_disk_win + session_search + search_literals + gpu_device/analysis.cl"]
    Q --> XREF["Xref Layer: native_refs + native_xref_flow/index/replay/visited/sources + native_string_refs (256MiB quota)"]
    Q --> FS["FlowSession (native_flow.cpp, 128MiB cache)"]
    
    FS --> DISP["8 Dispatch/Switch Engines: native_switch / native_switch_bounds / native_byte_dispatch / native_state_dispatch / native_resume / native_dispatch_targets / conditional_local / group_dispatches"]
    FS --> EH["EH Layer: native_exception.cpp (Win64 SEH / FH3 / FH4 / GNU LSDA only) + native_cold + native_noreturn"]
    
    Q --> FN["native_function.cpp (7840 LOC monolith) + LargeBodyPages (8 windows x 4096 ops)"]
    FN --> WF1["Waterfall 1: native_leaf.cpp (5 engines, <=64 ops, 9 GPR)"]
    FN --> WF2["Waterfall 2: native_scalar_ssa.cpp (ops 5..256, <=63 blocks, no XMM/EH/switch)"]
    FN --> WF3["Waterfall 3: plan_body + native_regions / native_rejoin / native_schedule / native_integer_select / native_flag_branch"]
    
    FN --> CALLS["10+ Call/ABI Engines: native_call_inputs / native_stack_reads / native_call_path / native_stack_calls / native_register_calls / native_call_peers / native_callsite / native_call / native_return / native_pointer_returns"]
    FN --> FLD["9 Field/Layout Sub-Engines: native_layout.cpp (4288 LOC) + native_frame / native_stride / native_callback_writes / native_function_transfers / native_factory"]
    Q --> ORIG["Origin Layer: native_local.cpp (9 engines, history<=128) + native_xmm.cpp + native_constant.cpp (Facts)"]
    Q --> EXT["Optional External: native_decompile.cpp (--ghidra -> rizin+rz_ghidra, Windows only, non-session)"]
```

**关键架构特征（同时也是耦合根源）：**
- **无持久 CFG/IR 对象**：权威控制流仅是扁平指令数组 `FlowListing::ops`；`Graph`（仅存前驱 CSR）按视图临时重建；`FunctionCode::ops`（`std::pmr::map<uint32_t, FunctionOp>`）与 `BodyRow` 文本行数组各自承载语义与显示。同一函数同时存在 3~4 种略有不同的 CFG 视图。
- **`native_layout.cpp` 名不副实**：虽命名为 `layout`，实际是 **4,288 行的对象/字段/指针来源与 ABI 绑定引擎**（内含 9 个独立子引擎）；真正的布局与结构化在 `native_regions.cpp`、`native_cold.cpp`、`native_rejoin.cpp`、`native_schedule.cpp`。
- **52+ 套独立抽象解释器/数据流引擎的来源**：每次遇到新需求（如某类跳表、某类异步状态、某类栈参数、某类字段写入），便新建一个带私有寄存器数组、私有栈槽、私有燃料上限（fuel）、私有指令白名单的局部遍历器，导致同一条 x86-64 语义（例如 `XCHG`、`MULX`、`VZEROUPPER`、32 位零扩展、RBP 坐标、栈对齐、调用破坏）需要在十几处各自维护。

---

## 二、12 个审计方向的完成度与主要缺陷

### 2.1 基础架构、二进制格式与大文件处理

| 子项 | 完成度 | 关键现状与缺陷 | 证据级 |
|---|---|---|---|
| 文件映射与 >RAM | 中 | `mapped_file.cpp:87,100` 无条件将整文件 `MapViewOfFile`/`mmap`；`MappedFile::snapshot()` (`:174`) 对整文件跑 SHA-256 引发全页缺页；`search.cpp:1098,1358` 仅为了检测 minidump 或 POSIX 稀疏性就映射 >=8 MiB 文件。Windows 有 `search_disk_win.hpp` 的 3 槽 `FILE_FLAG_NO_BUFFERING` + `OVERLAPPED` 流式读（`length >= ullTotalPhys`），但 **POSIX 完全无 `O_DIRECT`/`io_uring`/AIO**。 | `[已证实]` |
| 64 位偏移 vs 32 位 RVA | 中 | 文件偏移与 `image_base` 为 `uint64_t`，但 `PeSection::rva/vsize/raw_size`、`Image::entry_rva/image_size`、`DumpModule::size` 全为 `uint32_t`。`native_elf.cpp:1163` 与 `native_macho.cpp:166-168` 直接拒绝跨 >4 GiB 虚拟地址空间的映像；`v8_code_cache.cpp:62` 拒绝 `logical_size > UINT32_MAX`。 | `[已证实]` |
| PE 格式 | 高（仅 x64） | 支持 PE32/PE32+ 头、导出/TLS/LoadConfig/IAT/DelayImport/Reloc、`.pdata`、RSDS。缺口：多条 RSDS 直接拒绝（`pe_layout.cpp:119`）、`debug.size <= 28 KiB`、分析栈仅 x86-64、排除内核驱动（`windows_user_subsystem` 仅接受 2/3）。 | `[已证实]` |
| ELF 格式 | 中 | 支持 LE ELF64 x86-64 `ET_EXEC`/`ET_DYN`、无节区 `PT_DYNAMIC`、`.eh_frame_hdr`、符号版本、冷热 FDE 拆分。缺口：拒绝 ELF32、大端、`ET_REL`、`PN_XNUM` (`e_phnum==0xffff`)、>4 GiB 跨度；`DT_REL` / `R_X86_64_IRELATIVE` / TLS 重定位 / `R_X86_64_64` 未处理；`DT_RELR` 仅用于终端槽冲突校验；无 musl/`libc++` 运行时识别；`.eh_frame` 无索引时限 64 MiB；split FDE 拒绝 `zPLR`/LSDA/CFA 表达式。 | `[已证实]` |
| Mach-O 格式 | 低-中 | 仅支持 thin LE x86-64 `MH_EXECUTE`/`DYLIB`/`BUNDLE`。**无 fat/universal 加载器**（尽管 `preflight.cpp` 会识别 fat64）；无 ARM64/ARM64e、`LC_DYLD_CHAINED_FIXUPS`/`LC_DYLD_INFO`、`LC_DYLD_EXPORTS_TRIE`；忽略 compact unwind 区间；`native_macho.cpp:243` 段重叠检查用 `raw_size` 而非 `vsize`（漏检零填充重叠）。 | `[已证实]` `[推演/潜在]` |
| COFF / Go / Minidump | 低-中 | COFF 仅限 PE64 尾部符号表（非独立 `.obj`）；Go 仅限 1.18/1.20+ PE/ELF（无 Mach-O `__gopclntab`、无 Go 1.16/1.17、仅扫 PE `.data` 前 4 MiB、硬编码 `moduledata` 偏移、`go_name` 拒绝泛型 `[`/`]`）；Minidump 仅流 4/5/9（`minidump.cpp:216` 若 `memory64` 命中哪怕 1 字节就跳过整个 `MemoryListStream`），忽略线程/异常/系统信息流。 | `[已证实]` |
| 缓存与配额 (`native_cache`) | 低-中 | `xref_file_limit = 256 MiB` **同时充当单文件上限与全目录总配额** (`native_cache.cpp:491`)；按**绝对路径**做键（同文件多路径重复存储膨胀）；`save_cache_stream` (`:500`) 用**上限 `file_limit`** 而非实际大小检查容量，导致接近配额时每次小写都全目录 `O(N log N)` 扫描；**FIFO 而非 LRU**；`CacheLock` 用非阻塞锁，**竞争失败静默丢写**；Win32 要求 `USN_RECORD.MajorVersion==2`（ReFS/USN v3+/exFAT/>256 MiB 非 USN 卷缓存失效）；Linux 无 `$XDG_CACHE_HOME` 且可能 `nanosleep` 20 ms；**无全进程统一内存上限**（各子系统独立上限叠加可超 600 MiB）。 | `[已证实]` |
| 稀疏文件 | 中 | `search_extents.hpp:73` 上限 1M extents；Windows `sparse_directory` 先建再关只读映射以刷新 NTFS 元数据；`InstructionStarts::spill` (`native_xref_visited.cpp:69`) 用 32 位 `long` 调 `fseek`（Win64 未来若超 2 GiB 位图会静默回绕）。 | `[已证实]` `[推演/潜在]` |

### 2.2 指令解码与函数识别

- **单架构硬编码** `[已证实]`：`native_decode.hpp:226` 固定 `ZYDIS_MACHINE_MODE_LONG_64` / `ZYDIS_STACK_WIDTH_64`，无 x86-32 / ARM64 / RISC-V / MIPS。
- **`dfa_visible` 快速路径** `[已证实]`：每线程 1,792 个模板槽（1024 legacy + 256 short + 256×2 extended），SSE2 掩码匹配显著降低 Zydis 成本。但存在三个问题：
  1. `IntelDecoder::read_data()` (`:251-256`) 先做 visible 解码再做全量 `ZydisDecoderDecodeFull()` **双倍解码**（`read_data_selected` 才规避了该问题）。
  2. `save_hidden` (`dfa_visible.inc:276`) 拒绝缓存含 `imm`/`disp` 的指令（如 `CALL rel32`、`PUSH imm`、`VCOMISS/D`），导致每次未命中且挤出 extended 热槽。
  3. 契约陷阱：`ZydisDecoderDecodeVisible` 保留完整 `operand_count` 却仅填充 `operand_count_visible` 项，且故意丢弃 `ADC`/`SBB`/`CMOV`/`SETcc` 隐式 `FLAGS` 与 `COMIS*` 的 `MXCSR`；调用方稍不慎即越界或漏读副作用。
- **`native_apx.cpp` 回退解码器** `[已证实]`：无独立缓存；仅在 Zydis 失败后启用；**`JMPABS` (`:534`) 未校验保留位 `R/X/B/R4/X4/B4 == 0`**（可能把 `#UD` 字节误解为合法跳转）；**NDD 内存源形式 (`:347`) 提前返回未填充 `out.address`**；`vector_body` 拒绝 `LOCK`/段前缀及普通寄存器的掩码向量形式；`rex2()` 白名单缺 `XCHG`/`CMPXCHG`/`BT*`/`SHLD`/`SHRD`；且 APX 函数在 `explain`/`decompile` 中**始终退回纯汇编**（`apx_assembly_page`）。
- **函数识别与边界** `[已证实]`：PE 依赖 `.pdata`/导出/TLS/GuardCF/EH/Go；ELF/Mach-O 仅以导出为根（`SymbolRootsOnly`）。**单处字节重叠即在 `discover()` (`native_flow.cpp:417`) 丢弃全函数所有跳表与间接跳转**；尾跳出 `regions` 直接终止块而不连接语义；无跨函数冷热合并的统一图模型（`secondary_graph` 独立于主 CFG 与正文）。

### 2.3 控制流恢复（CFG、switch、间接转移）

- **8 套彼此独立的分派/跳表引擎** `[已证实]`：
  1. `read_switch` / `resolve` (`native_switch.cpp`)：回看 32 条指令，支持相对偏移表、单级 `MOVZX` 字节/字重映射、指针表、分桶移位、XOR 置换掩码、PE `DIR64` 只读前缀。
  2. `relative_roots` (`native_switch.cpp:1240`)：无保护 `MOVSXD` 启发式扫描（仅产出 roots，不入 CFG）。
  3. `adjacent_table` (`native_switch.cpp:1426`)：比例 8 指针表后缀（<=256 槽）。
  4. `switch_bound` / `walk_once<State|ExtendedState>` (`native_switch_bounds.cpp`)：前向抽象解释（<=192 KiB，`points < 65536`，`joins < 64`，`widen()` 在 **4~6 次回边后盲目拓宽至比较提示或 `UINT64_MAX`**，破坏有限状态集合）。
  5. `TransferPaths::threaded_table` (`native_byte_dispatch.cpp`)：仅 Win64 PE、连续、无 EH 处理器、<=256 KiB、`movzx byte`、`scale==8` 指针表、>=2 分派点、<=8 张表；**不支持 SysV/ELF、16/32 位字节码、相对偏移表、计算表、call-threaded 或间接调用表**。
  6. `schedule_detail::state_dispatch` (`native_state_dispatch.cpp`)：小型反平坦化，**禁止函数内有任何 `CALL`** (`:58`)，限制 `ops <= 2048`、`switches <= 1`、`!partial`、`!jumps`、`!separate_cleanup`、`operand_names.empty()`。
  7. `ResumeWalk` (`native_resume.cpp`)：通用字段分派摘要预览（不改 CFG，仅支持 1 层嵌套协写）。
  8. `Graph::group_dispatches` (`native_schedule.cpp:250`) + `dispatch_evidence` (`native_dispatch_targets.cpp`)：前者将比较树显示为 `switch`（遇到真表即禁用）；后者做虚表/RTTI/回调注释（不入 CFG）。
- **明确不支持的复杂控制流** `[已证实]`：带函数调用的 CFF、多级/哈希/MBA 计算型跳转、可写/运行时初始化跳表（`.data`/JIT）、ELF `R_X86_64_RELATIVE` 重定位指针表、`PUSH+RET`、间接调用入 CFG。
- **全函数级结构化 Bailout** `[已证实]`：仅因存在**已完全验证闭合**的 `code.switches` 或 `code.jumps`，以下 Pass 就会**整函数放弃**：`compact_loops` (`native_regions.cpp:365`)、`compact_alternatives` (`native_cold.cpp:173`)、`compact_joins` (`native_rejoin.cpp:1428`)、`group_dispatches` (`native_schedule.cpp:252`)、`find_epilogue` (`native_schedule.cpp:1041`)、`rich_cycle` (`native_rich_cycle.hpp:9`)、`annotate_return_edge` (`native_outline.hpp:12`)、`native_layout.cpp` 的 `untyped_body/track_results/show_values` (`:3186,3229`)。
- **不可约控制流** `[已证实]`：`Graph::organize()` (`native_schedule.cpp:1152`) 使用前向支配集找自然循环，一旦回边前驱闭包撞到另一循环节点（不可约/多入口 SCC 常见形态），**直接返回 `false` 中止整个 `schedule()`**。嵌套深度硬限制（`native_regions.cpp:12` 4 层；`native_schedule.cpp:19` 8 层；`native_rejoin.cpp:687` 5 层）。

### 2.4 异常处理与特殊控制流（专项深度审计）

| 机制 | 实际支持情况 | 关键缺口与连锁影响 | 证据级 |
|---|---|---|---|
| Windows SEH (`__C_specific_handler`, `__GSHandlerCheck_SEH`) | 解析 `SCOPE_TABLE_AMD64`、分类 filter/except/finally、种子入 xref | 无 filter 表达式反编译；不建模 `GetExceptionCode()`/`GetExceptionInformation()`；不生成 `__try/__except/__finally`；无 `__leave`/异常退出调 `__finally` 边；无 x86 `FS:[0]`。 | `[已证实]` |
| MSVC C++ EH FH3 (`__CxxFrameHandler3`) | 魔数 `0x19930522`、UnwindMap/TryBlockMap/IPToStateMap/HandlerMap、简单 RTTI 类名、续行 PC 推理 | **拒绝旧魔数 `0x19930520/21`** (`:1142`)；`_CxxThrowException` 仅匹配 `msvcrt`/`vcruntime140{,d}`（漏静态 CRT 和 `_1`）；忽略 `adjectives`/`dispCatchObj`/`pESTypeList`；`StateMap::work=131072` 静默丢弃。 | `[已证实]` |
| MSVC C++ EH FH4 (`__CxxFrameHandler4`) | 压缩 varint、分离 IP2State、0–2 续行槽、析构对象偏移、嵌套 catch (`depth<4`) | 硬拒绝 `flags & 128` (`:945`)；`last < 65536`；分离片元数据不全时 `msvc_roots=false`；忽略 `adjectives`/`dispCatchObj`；伪代码中无 `try/catch`/析构结构。 | `[已证实]` |
| GCC/Clang Win64 LSDA (`__gxx_personality_seh0`) | 仅 `LPStart==0xff`、仅 `call-site encoding==0x01 (uleb128)`、仅 `0x9b` 导入 `_ZTI*`、落地块轨迹 | 拒绝 Clang/LLVM 常用 `sdata4`/`udata4` 及非 `0xff` `LPStart`；无本地 RTTI 类型名；共享清理块在独立 `FunctionCode cleanup (fragment=true, cap=4096)` 中解码，**不合入主 CFG**。 | `[已证实]` |
| ELF/Itanium `.eh_frame` LSDA | **完全缺失** | `native_elf.cpp` 仅用 `.eh_frame` 做范围/CFA 与 `_Unwind_Resume` 识别，**`lsda()` 从未在 ELF 上运行**。 | `[已证实]` |
| Rust panic / unwind | **完全缺失** | `src/core/` 对 `rust_eh_personality`/`panic`/`__rust_start_panic` 零支持，全部落入 `Language::Other`。 | `[已证实]` |
| `setjmp` / `longjmp` | **完全缺失** | `src/core/` 零匹配；二次返回、非易失/非 `volatile` 局部量破坏、跨帧跳转完全未建模。 | `[已证实]` |
| 协程 / Async 状态机 | 仅通用字节字段分派预览 | `native_resume.cpp` **并非** C++20 coroutine (`__coro_resume`/`__coro_destroy`) / Rust `async` 生成器布局解析器；仅单外层字节字段 + 1 层协写预览（`targets <= 32`，不修改 CFG）。 | `[已证实]` |

**EH 对下游的连锁破坏 `[已证实]`：**
1. **函数范围与 xref**：未识别的 personality 或静态链接 CRT 包装器导致 catch funclet 与续行点**未入种子**；ELF LSDA 落地块完全丢失。
2. **CFG**：主 `FlowSession::function_for()` (`native_flow.cpp:3184`) 传 `cleanups=nullptr`，**主 CFG 不含任何 EH 边**；即使在传入 `paths` 的 GNU 路径里，`discover()` 也只是把 landing pad 直接压入 DFS，**不建模异常入口寄存器覆盖（RAX/RDX/易失寄存器）**。
3. **数据流与帧分析**：`separate_cleanup` (`native_function.cpp:6952`) 仅在 `cleanup_only` 时置真并**禁用** `state_dispatch`/`frame`/`leaf`/`stack_calls`/`callsite`；反之当存在 `try`/`catch`（`cleanup_only==false`）时，数据流照常穿透可能抛异常的调用，**假设续行点寄存器与异常路径无破坏**。
4. **调用列表与正文**：`unwind_call_sites()` (`native_function.cpp:7020`) 与正文末尾 EH 调用附注 (`:7821`) **仅限 `paths.gnu_roots`** — SEH/FH3/FH4 的清理与 catch 调用不会进入 `calls direct` 与 `explain` 正文。

### 2.5 数据流与中间表示

- **无统一 IR / SSA / MemorySSA** `[已证实]`：24 套数据流引擎（`native_scalar_ssa`, `native_leaf` ×5, `native_local` ×9, `native_constant`, `native_frame`, `native_stack_amount`, `native_slot_writes`, `native_stride` ×2, `native_use`, `native_integer_select`, `native_choices`）各自维护寄存器编号、宽度掩码、ABI 表、栈帧验证、条件表、魔数除法与直调叶摘要。
- **核心已证实缺陷**：
  1. `Facts::empty()` (`native_value_bits.hpp:19`) 混同 `BOTTOM` 与 `TOP`；`Bound::Bound` (`:173`) 在位掩码矛盾时静默丢弃旧约束而非标记不可达。
  2. `native_scalar_ssa.cpp`：非剪枝 SSA（`max_blocks=63`、`ops in [5,256]`、`locations=64`）；禁止 `if` 内循环、禁止不可约图/switch/EH/XMM/`AH..BH`/栈取址/heap 别名；`register_callee` (`:1173-1182`) 在无条件 `JMP` 后未重置 `ready` 泄漏到死代码/汇合点；`select()` 失败静默清槽为 `0` (`:1672-1677`)；缺 64 位 `high_divisor`/`Reciprocal` 与 `remainder_class`。
  3. `native_local.cpp`：`history<=128` 静默截断并清除 `reaches_entry`；`stack_origin` 用 `uint64_t` 位图上限 **64 个前驱块**；`OriginCache` 直接映射（64 调用 / 256 指令）碰撞抖动；`ReturnPaths::depth=3`（8 叶）与 `conditional_returns` `paths>4` 上限矛盾；Win64/ELF 非对称门控（`VPINSRD`/`CVTTSS2SI` 仅 ELF；`runtime_write` CRT 契约仅 Win64）。
  4. `native_xmm.cpp:200-203`：EVEX `{k1}{z}` 零掩码误将旧目的寄存器加入读集合。
  5. `native_constant.cpp:131-152`：`Constants::join` 线性回扫仅限 32 步预算，无法越过回边（所有循环头退化为 `TOP`）。
  6. `native_leaf.cpp:1035`：求值期间通过 `resolve_index` 懒修改共享 `FunctionCode`。
  7. `native_frame.cpp:1070`：`visit_fixed_locals` 对每个栈操作数线性扫全部槽位，复杂度 $O(\text{ops} \cdot \text{slots})$。

### 2.6 调用约定与参数恢复（含未提交改动专项审计）

- **ABI 支持矩阵** `[已证实]`：`Image::sysv_abi()` 为全局布尔量；Win64 深度最深（含 16 槽栈参数与同伴补证）；SysV AMD64 无 `WinStackCalls`/`WinEntryReads`/`CallPeers`/无调试信息浮点传参；Go 无 ABI 参数/返回值恢复；`__vectorcall` 被拉黑；`varargs` 显式拒绝；`sret` 无调试信息时仅阻止误判而不恢复原型；x86-32 / ARM64 / `ms_abi`+`sysv_abi` 混用 / LTO 内部自定义 CC / 相互递归 SCC 不动点均**完全缺失**。
- **10+ 套调用恢复引擎与顺序依赖 Bug** `[已证实]`：
  - `Image::InputSummaries::cells` (16384 原子字、4 探针无 LRU、溢出 `trials[2048]` / `reads[1024]` **1 槽直接映射**)。
  - `NestedInputs` (2048 直接映射，以 `entry.cost < remaining` 决定命中 → **查询顺序改变结果**)。
  - `Image::CallPeerCache` (`details[512]` / `remote[256]` 直接映射)。
  - `WinStackCalls::Index` 按**调用点显示顺序**消耗预算：`leaves<=32`、`registers<=48`、`paths<=48`、`peers<=12`、`sites<=256`、`entry_uses<=16`（大函数靠后的调用被饿死）。
  - 转发跳数硬限 1 跳（`call_inputs` `forward`/`stack_tail`、`win64_forwarded_reads` `edges<=6`）；尾追深度 `<2`；直接自递归之外无 SCC 递归收敛。
- **未提交 `src/core/native_stack_calls.cpp` 改动审查** `[已证实]`：
  - **【健全性 Bug】`XCHG r1, r2` (`:940-955`)**：无条件调用 `define_gpr(op, dst.size, false, ids[i], true, pointers[i], values[i], true)`。当源寄存器是未新鲜定义的传入 `original`、条件/部分写（`bits<32` 或 `fresh==0`）或跨调用残留值时，交换后的目的寄存器被**伪造为 `bits=64, fresh=64, written=dst.size` 且清除 `original`**！正确做法是对 `reg-reg XCHG` 同时交换双方完整抽象状态 `{bits, fresh, written, original, integer_live, ptr, literal}`（并处理 32 位零扩展）；对 `mem-reg XCHG` 则需将 `[mem]` 标记 `used=true` 且检查 `saved_input`；此外 `dst.reg.value != src.reg.value` 会跳过 ModRM 编码的 `87 C0` (`xchg eax, eax`，实际会清零 `RAX[63:32]`)。**横向检查结果**：`native_call_inputs.cpp:3152-3192` 与 `native_callsite.cpp:1970-1978` 的 `XCHG` 实现**没有**此伪造 Bug；`native_call_peers.cpp:456` 遇 `XCHG` 直接停止。
  - **【缓存键与顺序相关 Bug】`leaves` (`:2038-2061`)**：按调用点 `s.prior.pc` 而非被调目标 RVA 缓存，且硬上限 32（同一叶函数被调 32 次即耗尽！），违反 `native_stack_calls.hpp:58-59` 的无序无关契约。横向对比：`native_callsite.cpp:1763` 的 `leaf_masks` 正确按 `*op.direct` 索引，但与 `native_stack_calls.cpp` **重复实现**了 `direct_leaf_untouched` 缓存。
  - **【接线遗漏】**：`preserved()` 仅传入 `WinStackCalls::bind` (`:2320`)，**未传入** `confirm_stack_peer` (`:2183`)、`all_self_calls` (`:2131`) 与 `bind_registers` (`:2240+`)。
  - **【一致性缺口】**：`direct_leaf_untouched` (`native_local.cpp:3697`) 漏检 `!image.go_code(body->start)`（同文件的 `direct_selector_untouched` 与 `preserved_on_returns` 均有检查）。
  - **已确认健全的部分**：`product` (`:970-977`) 对 `CDQ`/`CQO`/单操作数 `DIV`/`IDIV`/`MUL`/`IMUL` 及 `MULX` 的完整目的定义正确（`width>=32` 排除 16 位）；`PriorSetup` (`:75-88, 302-312, 795`) 在合流、调用破坏、`VZEROALL`、`s.assigned` 检查与字面量清理上逻辑正确。

### 2.7 类型与结构恢复

- **有调试信息时** `[已证实]`：DWARF (`native_debug.cpp`) 与 PDB (`native_pdb.cpp`) 支持基础类型、指针、引用、一维/二维数组、联合体（仅候选展示）、偏移 0 单非虚基类、`_vptr`/`LF_VFUNCTAB`（仅校验保留）、`sret`、简单成员运算符。**关键缺口**：`native_debug.cpp` **硬限制 `.debug_info <= 4 MiB`**（真实 C++/Rust 调试构建极易超出而静默失效！）、`max_dies=131072`；**拒绝多重继承与虚继承**（`native_debug.cpp:1301`, `native_pdb.cpp:867`）；位域仅保留占位从不命名；`LF_MFUNCTION` 仅支持 `cc==0`；模板解析限 1 个简单参数。
- **无调试信息时** `[已证实]`：**完全不存在跨函数类型推断/统一求解器**。无自动 struct/class/union/array/enum 布局合成、无符号性/指针与整数统一、无冲突格管理、无通用 STL 容器模式库（`std::vector`/`std::string` SSO/`std::map`）。`native_dispatch_targets.cpp` 虽能解析 MSVC 与 Itanium RTTI 继承层级与虚表槽，`native_callback_writes.cpp` 与 `native_function_transfers.cpp` 虽能追踪局部回调写入与 `std::function` 四字记录，但全部**仅作条件注释展示**，不回流至类型系统或调用图。

### 2.8 复杂程序与混淆形式下的静态分析

- `[已证实]` 当前架构**无法系统性处理**：带 `CALL` 的控制流平坦化（CFF）、多层嵌套状态机、不透明谓词（`Facts` 无 `BOTTOM`）、MBA 混合布尔算术表达式、栈式/寄存器式/混合式字节码 VM（`threaded_table` 过于狭窄，`native_switch_bounds` 过早拓宽）、间接调用驱动的调度器、以及以上结构的组合。
- **可证明边界准则**：对真正依赖运行时解密/外部数据的目标（如动态生成跳转表、运行期注册回调、未知堆对象虚表），静态分析必须显式输出**边界状态与条件集合**（`unknown_dynamic` / `candidate_set` / `proved_complete`），绝不编造确定结论。

### 2.9 Xref、搜索与全局知识

- **Xref** `[已证实]`：
  - PE 种子涵盖入口、`.pdata`、EH、Go、导出、TLS、GuardCF，但**漏扫 `.CRT$XCU`、虚表、COM 与数据段指针数组**；`relocated_immediates` 仅检查已访问指令的立即数。
  - **ELF/Mach-O 使用 `SymbolRootsOnly`**：仅以导出函数为根，遗漏 `.init_array`/`.fini_array`/`.eh_frame` FDE 起点、静态未导出函数与虚表目标。
  - **初始 `trace()` 单线程**；仅 RunEncoder/resolve_batch/TransferFlow::spill/RegionPublisher 局部并行。
  - **锁问题**：`ReferenceIndex::access` 粗锁包裹整个查询；后台 `xref &` 期间 `external_entries` 用 `try_to_lock` **静默丢失分离入口**，且前台 `xref`/`caller:`/`callback_bindings` 全程阻塞；EOF 时 `std::future` 析构器无取消/进度静默挂起。
  - **v9 `source_set_flag` 块依赖原始映像字节**（无法离线独立查询）；`DFAXDIR2` 超 256 MiB 配额回退重放，遇第 2 次区域未命中即整库重扫入 RAM。
  - **字符串引用 (`native_string_refs.cpp`)**：`RelocatedPointers` **仅扫描 PE 只读数据节的 `DIR64` (type 10)**，漏掉 `HIGHLOW`、RVA 偏移表、可写表及全部 ELF/Mach-O 指针表。
- **搜索 (`search.cpp`, `session_search.cpp`)** `[已证实]`：
  - 仅支持 ASCII/UTF-8 与 UTF-16LE；**大小写折叠仅 ASCII `A-Z`**（非 ASCII 静默漏检）；无 UTF-16BE/UTF-32/GBK/Shift-JIS/cp1252。
  - **3–15 模式盲区**：`search.cpp:354` 要求 `terms.size() >= 16` 才走 `ManyPatterns`（Wu-Manber），导致 2–7 个关键词（3–15 个模式）退化为**最多 14 次独立全块扫描**。
  - 模式 `>256B` 无重复前缀退回标量 Horspool；并行上限 8 线程（本机 24 核仅用 1/3！）；`LiteralIndex` 仅会话内存态（不持久化、单次 CLI 不可用）；`BlockIndex` 构造器在 `length==0` 时 `(length-1)/step` 下溢 `[推演/潜在]`。

### 2.10 反编译与输出生成

- **`native_function.cpp` 单体膨胀（7,840 行）** `[已证实]`：在一个匿名命名空间内混合了 12 个子系统（CFG 发现、标志活跃性、指令提升、比较成型、token 代价估算、微折叠、标签精简、布局调度、分支渲染、偏好汇编、大函数分页、EH 附注）。
- **1,141 / 22,744 (5.0%) 仅汇编回退原因** `[已证实]`：`prefer_assembly` 估算器（受英文注释与冗长 cast 干扰）、叶表达式代价门限、<=2 指令无内存叶函数、无有效提升行、APX/DWARF 冲突硬回退、`can_lift()` 不支持变长 `CL` 移位/带活跃标志 ALU/多数 SIMD。
- **`LargeBodyPages::page` 重大特性回归** `[已证实]`：`native_function.cpp:6492` 硬编码 `plan_body(..., false, ...)`，导致 >4,096 指令大函数静默丢失 `EntryStackPrefix`、紧凑分支成型与跨窗 `fold_transfers`；跨窗口 `offsets` 不落盘，冷进程高 `skip` 需从窗口 0 逐窗重规划。
- **`source-map` 限制** `[已证实]`：`SourceLink` 上限 `65535`、`RowSources` 上限 `512` 节点/`depth=16`，溢出**静默截断且无标记**；汇编/EH 补充行/状态总览缺失 `src`；会话内切换触发重算。
- **Token 效率与语义损失** `[已证实]`：虽然总量已领先 IDA/Ghidra，但非精简模式重复冗长英文 `scope`、内嵌英文限定语（`"(if saved args intact)"` 等）、默认 12 行造成过多往返、以及 `PageCalls`/`via prev` 省略使单行脱离上下文时丢失指代对象。

### 2.11 AI 实际使用体验（含现场复现）

针对零先验 AI 独立完成未知程序分析、函数定位、字段/结构恢复、值来源追踪、复杂分支/EH、状态机/解释器、增量扩面、降级回查与长会话上下文控制 9 类任务，已证实以下摩擦点：

| 问题 | 现场实测/源码证据 |
|---|---|
| `--max-depth=5` 静默忽略 | `dfa tinyxml2.dll --max-depth=5 --header --json` 直接返回 header JSON、退出码 0（`main.cpp:143` 漏检） `[已证实]` |
| `search  XML` 双空格 0 命中 | 现场复现：`search  XML` → `{"hits":[],"limited":false}`；`search XML` → 12 条命中 `[已证实]` |
| `xref 1000&` 报错 | 现场复现：返回 `invalid xref address`（仅认空格/Tab 加 `&`） `[已证实]` |
| `ghidra 1000` 会话内不可用 | 现场复现：`unknown session command: ghidra`；且 `--help` 漏列 `--ghidra`、`calls direct:`、`xref call:`、多种地址前缀与 `[*]` 选择器 `[已证实]` |
| 十进制 `rva` 与十六进制正文混淆 | 现场复现：`explain entry 2` 返回 `"rva":4847`（即 `0x12ef`）；`--session-compact` 删去 `search` 命中的 `"at"`，仅剩 `"offset":114947`，回传会被按十六进制解析 `[已证实]` |
| 非 xref 缺失结构化 `coverage` | 现场复现：`--explain=9ee0 --json` 仅返回 `lines`/`limited`/`next_skip`/`scope`，无 `coverage` 字段；`scope` 为自由文本 `[已证实]` |
| 4 套不兼容分页协议 | `search-next` / `next_address` / `next_rva` / `next_skip` + `resume_from` `[已证实]` |
| 会话错误无结构化 schema | CLI `--json-errors` 走 stderr 结构化 JSON；会话错误输出 stdout 扁平 `{"error":"..."}` `[已证实]` |
| 跨查询状态污染 | `reader_entries` 在会话中随先前 `xref` 累积（影响后续查询）；`direct_call_owner` 被任意无关行清空；`explain @1` 接在 `search` 后走 `off:` 不对齐指令边界（`asm @1` 走 `str:` 会对齐） `[已证实]` |
| 缺失 AI 关键原语 | 无 `sections`/`exports`/`imports`/`symbols`/`vtables`/`callgraph`/`batch`/会话内实时重命名与结构体提交/线性候选引用扫描/大函数 `outline` 或 `grep-fn`/后台 xref `cancel`+`status` `[已证实]` |

### 2.12 性能、资源利用与 GPU 管线

- **CPU/RAM 优势与隐忧** `[已证实]`：已知地址冷开 40 ms、会话 P50 0.183 ms 是压倒性优势。但 `search_parallel.hpp` 硬限 8 线程（本机 24 核未满载）；`native_refs.cpp` 初始 `trace()` 单线程；`native_cache.cpp` 接近配额触发全目录 `O(N log N)`；`native_frame.cpp:1070` $O(\text{ops}\cdot\text{slots})$；`native_stride.cpp:462` 最坏 $O(B\cdot 224)$；`native_scalar_ssa.cpp` `plan_locals` 等 $O(N^2)$。
- **GPU (RTX 5060 Ti 16 GiB, OpenCL 3.0) 管线严重次优** `[已证实]`：
  - `thread_local LocalDevice` (`gpu_device.cpp:173`) 导致每线程独立建 context + 从源码冷 JIT `-cl-std=CL1.2`，**无程序二进制缓存**；`~LocalDevice` 析构等待初始化 future。
  - **全阻塞传输** (`CL_TRUE`，`gpu_device.cpp:223,230`)，无 pinned/zero-copy（尽管已查 `CL_DEVICE_HOST_UNIFIED_MEMORY`）、无双缓冲/事件流水线。
  - `resident_budget = min(mem/8, 2 GiB)`，在 16 GiB 显卡上仅用 2 GiB 且**只增不淘汰**（满后全部退回 `scratch`）。
  - `search_tile` (`analysis.cl:26`) 每线程 stride-16 `vload16` 导致非合并访存、逐命中全局 `atomic_add`；`search_many` (`:79`) 每字节最多 6 跳随机全局访存；**`count > 4096` 溢出即丢弃整块 GPU 结果并退回 CPU 全块重扫**。
  - `decode_pages` (`analysis.cl:256`) 仅支持无前缀 legacy 单 `REX`/0F 操作码（无 `66/67/F2/F3/0F38/0F3A/VEX/EVEX/APX`），且每线程 1 函数导致严重 SIMT 发散。
  - `search.cpp` 单关键词路径 (`:824`) 仅分给 GPU 256 KiB 而 CPU 扫 3.75 MiB，且无持久驻留窗缓存。
- **未验证设想** `[待验证]`：AVX-512 / 手写汇编 vs 现有 AVX2 在本机 Core Ultra 9 275HX（Arrow Lake，无 AVX-512，支持 AVX2/VNNI）上的真实吞吐差；GPU OpenCL 流水化 + 本地内存规约在多 GiB 真实搜索与批量线性解码上的端到端加速比。

---

## 三、与 IDA 9.2、Ghidra 12.1 等成熟工具的真实差距

### 3.1 量化基线对照（50 项目 / 54 份 stripped MinGW Win64 DLL）

> 注：下表并列 `db136c8` 三方同清单基准（`docs/benchmarks/win64-20261220/summary.json`）与 `c1681a7` 最新 DFA 复测（`docs/devlog/2026-12-28-win64-call-flow.md` + `2026-12-28-dispatch-call-edges.md`，复用同批 IDA/Ghidra 采集）。括注为按项目等权比例（macro）。

| 指标 | 分母 | DFA `db136c8` | DFA `c1681a7` | IDA 9.2 | Ghidra 12.1 | 真实差距判定 |
|---|---:|---:|---:|---:|---:|---|
| 新进程至首个正文 P50 / P95 | 54 | **40 / 63 ms** | ~47 ms P95 | 2,682.5 / 4,575 ms | 22,568.5 / 51,556 ms | **DFA 领先 57×–480×** |
| 会话正文 P50 / P95 | 22,231 | **0.183 / 1.11 ms** | ~2.48 ms P95 (3248) | 6.05 / 95.63 ms | 3.92 / 45.01 ms | **DFA 领先 18×–38×，0 次 ≥1s** |
| 共同正文总 token (`o200k_base`) | 22,285 | **17.79M** | **17.77M** | 22.60M | 27.89M | **DFA 省 21.4% / 36.3%** |
| 三方匹配函数 token | 2,235 | **1.81M** | — | 2.38M | 2.58M | **DFA 省 24.0% / 29.9%** |
| 非空正文 / 指令长度 | 22,744 / 24,980 | **100% / 100%** | **100% / 100%** | 99.46% / 99.85% | 98.49% / 99.72% | DFA 略优（但含 1,141 纯汇编） |
| 条件跳转边（入口视图） | 235,301 | 235,178 | 235,178* | **235,294** | 234,847 | *点查补齐后 123/123 可达 |
| 跳表匹配 / 目标边 | 349 / 3,706 | 348 / 3,701 | **349 / 3,706** | **349 / 3,706** | 333 / 3,614 | **持平 IDA、领先 Ghidra** |
| 正向调用 / 反向引用 | 58,819 | 58,402 / 58,804 | **58,812** / 58,812† | **58,818 / 58,819** | 56,734 / 56,852 | †余 7 处（6 间接分派 + 1 死代码） |
| **严格整数调用** | 25,163 | 16,886 (69.02%) | **22,470 (86.44%)** | 22,457 (85.84%) | 20,072 (86.86%) | 基本持平（项目等权仍略低于 Ghidra） |
| **严格含已知值** | 25,163 | 16,825 (68.85%) | **22,409** | 22,342 | 18,713 | **DFA 略超 IDA、明显超 Ghidra** |
| **栈参数调用 (>4 标量)** | 5,360 | 1,534 (30.79%) | 4,359 (**76.10%**) | 4,649 (86.22%) | **4,767 (90.26%)** | **核心落后：等权差 10–14 pt** |
| **浮点/混合调用** | 1,323 | 624 (42.38%) | 1,101 (**70.83%**) | 845 (72.03%) | **1,163 (78.59%)** | **落后 Ghidra 约 8 pt** |
| **零参数调用** | 1,039 | 224 (3.93%) | 683 (**57.03%**) | 681 (70.74%) | **911 (95.43%)** | **严重落后 Ghidra 38.4 pt** |
| **已知整数常量** | 11,429 | 7,474 (66.54%) | 10,237 (**87.78%**) | **10,900 (91.79%)** | 8,190 (76.82%) | **领先 Ghidra、差 IDA 4 pt** |
| 构造字段 (`fields` 导出 288 函数) | 1,008 | **1,008** | — | 960 | 960 | DFA 单次回复领先（跨调用 `exchange`） |
| 2 GiB 未映射尾部新开/重开 | TinyXML-2 | **43 / 25 ms** | — | 15,927 / 796 ms | 49,034 / 6,022 ms | **DFA 领先 370×–1140×** |

*(注：启用 `--source-map` 复核归属的内部数字如严格 22,903 / 常量 10,626 仅用于分离归属误差，不与上表跨工具混淆。)*

### 3.2 基准数字**没有**揭示的更深层真实差距

54 份基准全部是 **24 KB–1.05 MB 的 stripped MinGW GCC/Clang Win64 DLL**。在以下高价值场景中，DFA 与 IDA/Ghidra 的真实差距远大于上表：
1. **MSVC 大型 C++ 程序（FH3/FH4 EH、多继承、RTTI、虚表、STL）** `[已证实差距]`：Hex-Rays 原生将 FH3/FH4 恢复为结构化 `try/catch`/析构并结合 RTTI/虚表做类型传播；DFA 目前无 `try/catch` 结构、无多继承、无自动类/结构体推断。
2. **Linux ELF / SysV AMD64 与 macOS Mach-O** `[已证实差距]`：无同等规模三方基准；DFA 缺 ELF LSDA、缺 `SymbolRootsOnly` 外的种子、缺 SysV 栈参数/浮点无符号恢复、缺 fat Mach-O 与 `DYLD_CHAINED_FIXUPS`。
3. **无调试信息自动类型/结构/数组/联合体/枚举/sret/变参恢复** `[已证实差距]`：Ghidra `TypeFactory`+`Heritage`+`SplitDatatype`、IDA 局部类型传播均可跨函数构建结构体并识别 `sret`/变参；DFA 缺失统一 `TypeStore`。
4. **复杂混淆（CFF、MBA、VM、间接控制流）与大型函数结构化** `[已证实差距]`：DFA 对 `CALL`、不可约循环、>2048/16384 指令、>4–6 次回边拓宽与存在 switch 的场景会触发大面积 bailout；IDA/Hex-Rays (含 gooMBA) 与 Ghidra 均具备完整的每函数 SSA + 迭代规则管线（尽管 Ghidra 对极端 CFF/VM 同样乏力，见 §14 差异化机会）。
5. **跨函数递归 / 相互递归 / 多跳包装函数 ABI 传播** `[已证实差距]`：Ghidra 与 rev.ng 有全调用图/SCC 迭代机制；DFA 限于 1 跳转发与直接自递归。
6. **多 GiB 稠密代码、>RAM 输入、非 USN 卷复用** `[推演/潜在]`：此前仅测了“追加 2 GiB 未映射零字节”，尚未测 2 GiB 真实 `.text` / 数十万函数 / 数千万 xref 场景。

---

## 四、每类缺陷的根本原因与影响范围（横向关联矩阵）

| 根本原因 ID | 根因本质 | 并发影响的模块与症状 | 严重度 |
|---|---|---|---|
| **RC-1** | **无统一持久 CFG + 微 IR + SSA/MemorySSA**（52+ 套私有引擎） | `native_flow`, `native_local`, `native_scalar_ssa`, `native_leaf`, `native_constant`, `native_switch_bounds`, `native_layout`, `native_call_inputs`, `native_callsite`, `native_stack_calls`, `native_return`, `native_resume` — 每修一个 x86 语义（如 `XCHG`、`VZEROUPPER`、`MULX`、`32b ZExt`）必须改十几处；跨视图（`explain`/`origin`/`fields`/`guards`/`switch`/`calls`）结论不一致；维护与回归成本呈指数增长。 | **P0 根因** |
| **RC-2** | **缺乏真正的 `Bottom` 状态与稀疏迭代求解（SCCP / 区间+已知位+常量集）** | `native_value_bits.hpp` (`empty()` 混同 Top/Bottom)、`native_constant.cpp`（无法跨循环）、`native_switch_bounds.cpp`（过早 widen）、`native_scalar_ssa.cpp`（无 dead-edge 消除）— 不透明谓词、状态机有限集、循环不变量与死分支全部失效。 | **P0 根因** |
| **RC-3** | **无跨函数 SCC 不动点摘要与统一 `AbiDescriptor`** | `native_call_inputs`, `native_stack_reads`, `native_stack_calls`, `native_register_calls`, `native_call_peers`, `native_callsite`, `native_return`, `native_noreturn` — 栈参数/零参数/浮点/死参数/sret/多跳转发/相互递归长期落后 Ghidra；SysV/Go/vectorcall/LTO CC 无法复用 Win64 能力；出现 `leaves[32]`/`NestedInputs` 顺序依赖。 | **P0 根因** |
| **RC-4** | **EH/特殊控制流非一等公民**（未入主 CFG 与数据流破坏模型） | `native_exception`, `native_refs`, `native_flow`, `native_function`, `native_stack_calls`, `native_callsite` — ELF LSDA/Rust/`setjmp`/协程缺失；主 CFG 无异常边；FH3/FH4/SEH 调用不入 `calls`/`explain`；`try/catch` 内数据流错误穿透抛异常调用。 | **P1** |
| **RC-5** | **全函数级硬 Bailout 与单处重叠弃全表** | `native_flow:417`, `native_regions:365`, `native_cold:173`, `native_rejoin:1428`, `native_schedule:252,1041,1152`, `native_state_dispatch:58`, `native_layout:3186`, `native_function:6492` — 真实复杂函数、switch+循环、不可约 CFG、大函数（>4096 op）与 CFF/VM 集体退化。 | **P1** |
| **RC-6** | **无独立于调试信息的 `TypeStore` 约束求解器** | `native_debug` (4 MiB 上限), `native_pdb`, `native_dispatch_targets`, `native_callback_writes`, `native_function_transfers`, `native_layout`, `native_project` — 剥离后无结构体/类/多继承/联合体/枚举/回调/虚表联合推断，导致 `fields` 停留在零散偏移且无法反哺 ABI 与间接调用。 | **P1** |
| **RC-7** | **单布尔 ABI + `uint32_t` RVA + 全文件映射 + `SymbolRootsOnly` 架构限制** | `mapped_file`, `native_image.hpp`, `native_elf`, `native_macho`, `native_refs`, `native_string_refs` — 无法支撑 >4 GiB VA、ELF/Mach-O 静态全覆盖、多架构（x86-32/ARM64）与无虚存压力的大文件探测。 | **P1** |
| **RC-8** | **缓存/锁/并发/GPU 设计粗糙** | `native_cache` (256 MiB 混用+非阻塞丢写+FIFO+绝对路径键+USNv2), `native_refs` (单线程 trace+粗锁+`try_to_lock`), `gpu_device` (TLS 冷 JIT+阻塞+4096 溢出重扫), `search` (3–15 模式退化+8 线程上限+非持久化 `LiteralIndex`), 无统一进程内存预算。 | **P1** |
| **RC-9** | **CLI/JSON/显示层多源漂移与十进制/十六进制混用** | `main.cpp`, `cli_output.hpp`, `native_query.cpp`, `docs/CLI.md`, `native_function.cpp` (7840 行单体) — AI 需猜语法、易踩十进制地址与双空格搜索陷阱、无法单次获取 `coverage`/`sections`/`vtables`/`callgraph`/批量混合查询/实时标注。 | **P2（极高投入产出比）** |

**横向同类模式核查（以未提交 `native_stack_calls.cpp` 为例）：**
发现“跨调用保留参数”问题后，横向核查确认：`native_callsite.cpp:1763` (`leaf_masks`) 与 `:5941`、`native_stack_calls.cpp:2038` (`leaves`)、`native_local.cpp:3697` (`direct_leaf_untouched`) 与 `:1188` (`call_effect`)、`native_scalar_ssa.cpp:1128` (`register_callee`)、`native_byte_dispatch.cpp` (`Preservation`)、`native_stride.cpp:41` (`Helpers::preserves`)、`native_use.cpp:64`、`native_frame.cpp:117` 共 **8 处以上各自实现了一遍“子调用保留了哪些寄存器”**！这正是必须把 `may_clobber` / `preserved` 下沉到唯一 SCC 摘要层的铁证。

---

## 五、已研究过的成熟实现、开源框架与近期论文

> 下表聚焦**具体算法、数据结构与可复用机制**；对 `D:\小玩具\玩具开发\DFA-参考构建-*.md` 已拆解的 Hex-Rays 细节不重复展开。

### 5.1 成熟反编译器与开源框架

| 系统 | 核心机制与数据结构 | 解决的根本问题 / DFA 差距 / 不足 / 适配方式 |
|---|---|---|
| **Ghidra 12.1 反编译核** (`Heritage`, `StackSolver`, `SplitDatatype`, `Merge`, `TypeFactory`, `fspec`, `coreaction`, `jumptable`, `rangeutil`, `blockaction`) | 统一低级 P-code → 迭代 `Heritage`（将栈/全局内存分阶段提升为 SSA `Varnode`）→ `SplitDatatype` 拆分复合变量 → 基于规则库 `ActionDatabase` 不动点化简 → `Merge` 合并拷贝 → `BlockGraph` 规约。 | **差距根因**：DFA 缺失统一的 `Varnode`+`Heritage`+规则不动点，导致多引擎割裂。**不足**：全函数重计算、冷开 22s+、无原生 FH3/FH4/Rust EH、大函数易超时、输出偏冗长。**适配**：借用其 *分阶段 `Heritage` 思想* 与 *`fspec` 候选输入/实际使用/约定分配/最终表达分离模型*，但改为**按需/增量、无 Java、低延迟 C++20 实现**。 |
| **Binary Ninja (BNIL)** | 三层 IR 栈：`LLIL`（硬件寄存器/标志、含 LLIL-SSA）→ `MLIL`（架构无关树、栈槽变抽象变量、含 MLIL-SSA）→ `HLIL`（AST 结构化）；支持 `PossibleValueSet` 与 UIDF（用户注入数据流约束）。 | **启发**：MLIL-SSA + UIDF 极契合 AI 交互——AI 发现某寄存器/字段约束后注入即可局部重算并传播，无需重启 `--project`。**适配**：将 DFA 的 `--project` 升级为会话内实时 UIDF 约束层。 |
| **rev.ng (`DetectABI` + `Clift`)** | LLVM 提升后运行 `DetectABI` 跨函数不动点（原型改变仅重访受影响调用者/被调者）；`Clift` 为自定义 MLIR 方言承载高级 AST 变换与局部变量。 | **启发**：`DetectABI` 的增量受影响工作表（caller/callee worklist）直接解决 DFA 无 SCC 迭代与 1 跳转发问题。**不足**：全程序 LLVM 提升太重，不适合 DFA 的 40 ms 按需定位。 |
| **angr (`AIL` / `Phoenix` / `DREAM` / `SAILR`)** | AIL 块级 IR + 独立 `RegionSimplifier` + `switch_cluster_simplifier`；SAILR 针对 GCC 优化精确逆转产生 `goto` 的变换（如跳线/循环复制）。 | **启发**：借鉴 SAILR 的**编译器感知局部逆变换**，避免盲目全图消除 `goto` 破坏语义或制造冗长条件拷贝；仅用作离线结构化参考，不引入 Python/angr 运行依赖。 |
| **RetDec / Rizin / `rz-ghidra` / `r2dec`** | RetDec 借 LLVM IR（慢且易“过度优化”误删语义）；`rz-ghidra` 把 Ghidra C++ 核嵌入 Rizin（存在两侧类型/变量双向同步裂脑）；`r2dec` 轻量但规则脆弱。 | **警示**：不要直接桥接外部 Ghidra/LLVM 做默认核心（违背独立、低延迟、无双引擎同步裂脑原则）；`native_decompile.cpp` 仅留作可选外部对比/兜底。 |
| **LLVM (`MemorySSA`, `WinEH`, `TableGen` 思路)** | `MemorySSA`（`MemoryDef`/`MemoryUse`/`MemoryPhi`）稀疏建模内存依赖与 `clobber` 回溯；`WinEH` 文档化 FH3/FH4/SEH `funclet`/续行语义。 | **直接复用算法**：`MemorySSA` 是解决 DFA 栈/别名/跨调用覆盖最轻量、最适合按需查询的结构；FH4 压缩格式（varint + `EHstate+1` + delta `IPtoStateMap4` + `UnwindMap4` 反向相对偏移 + `SepIPtoStateMap4`）可直接规范化补全。 |

### 5.2 关键算法与 2024–2026 近期论文（回答 7 问摘要）

| 论文 / 算法 | 解决的根本问题 & 方法 | DFA 为何未达标 / 如何融入 & 形成更好方案 |
|---|---|---|
| **Braun et al. (CC 2013)** 按需剪枝 SSA | 直接在任意 CFG（含不可约循环）上通过 `readVariable`/`sealBlock` + 消除平凡 `Phi` 构造剪枝 SSA，无需预计算完整 DF/IDF。 | 完美契合 DFA 的**低延迟按需查询**！替代 `native_scalar_ssa` 的 63 块结构化树遍历与 `origin_query` 的 128 步回放。 |
| **Diatom (OOPSLA 2026)** | 多体并行提升：以轻量数据流摘要 + 类型感知 IR 链接解耦全局依赖，避免巨型模块串行瓶颈。 | 直接指导 DFA 的 `SCC` 跨函数摘要设计，且天然适合用本机 **24 核 CPU 并行计算各独立 SCC 摘要**。 |
| **Falcon (PLDI 2024)** | 融合路径敏感稀疏数据依赖分析，给依赖边附加轻量路径条件。 | 解决 DFA `origin` / `callsite` 遇条件分支即“二选一丢弃”或指数展开路径的问题，仅在影响答案时保留守卫谓词。 |
| **Analyzing Bytes (PLDI 2026)** | 解耦“先反汇编还是先静态分析”的鸡生蛋难题，在提交反汇编前从原始字节做逆向属性分析。 | 仅用于**局部边界歧义/重叠冲突窗口**（避免全文件预解码拖慢首查），直接修复 `discover()` 遇单处重叠弃全表的脆弱性。 |
| **SAILR (USENIX Sec 2024)** | 编译器感知结构化，衡量结构保真度而非单纯追求 0 `goto`。 | 与 DFA“不强求严格 C、重语义准确与低 token”定位天然吻合：优先恢复清晰控制结构，不可约部分坦诚保留简洁 `goto`/状态标签。 |
| **CF-GKAT (POPL 2025)** | 近线性时间验证含 `goto`/`break`/`return` 控制流变换的迹等价性。 | 作为**阶段 C 离线验收验证器**：自动验证 DFA 反编译控制流改写（反平坦化、循环重组、共享尾部）与原 CFG 迹等价。 |
| **TRex (USENIX Sec 2025)** | 演绎式类型重建：从操作约束推导捕捉真实行为的结构与基础类型（不强猜丢失源码名）。 | 与 DFA 的无猜测原则一致，直接作为 `TypeStore` 约束规则来源（偏移、位宽、符号性、解引用、运算组合）。 |
| **BinDSA (ISSTA 2025)** | 高效精确二进制指针分析 + 上下文敏感堆重建（统一法 + 跨调用对象映射）。 | 解决 DFA 回调绑定/虚表/别名中“同偏移不同对象”的误合并问题；可先限定在目标对象可达子图按需运行。 |
| **CLASScanner (ISSTA 2026)** | 基于对象流图（OFG）恢复多态与非多态 C++ 类属性、构造/析构与继承。 | 仅借鉴其 **OFG 静态子图构建**（不引入在线 LLM 依赖），让 AI 直接读取紧凑 OFG 摘要即可快速命名类与继承关系。 |
| **Deflate-D (SURE 2026)** | 面向 LLM 的反编译输出分层压缩。 | DFA 已通过无冗余伪代码领先 IDA/Ghidra；进一步收益在**语义标记结构化（剥离长英文散文到短枚举字段）**和**按需分层展开**，而非损失地址/宽度。 |
| **Abstract-Interpretation CFF (2025/26) & Chisel (2024)** | 以 *k-switch 上下文敏感*抽象解释健全还原平坦化分派器（不依赖句法特征）；Chisel 用组合式合成拆分大问题。 | 直接替代 `native_state_dispatch` 的脆弱句法检查与禁 `CALL` 限制：在统一 IR 上做**有限状态集合域 + 调用摘要 + 有界上下文敏感抽象解释**。 |
| **Pushan (2026) & VMPredator (2026)** | *Pushan*：无 trace、路径可扩展的静态 VM 去虚拟化；*VMPredator*：定位核心结构（dispatcher/handler/vPC）提取语义单元。 | 面向教学/商业级解释器与 VM：把 **vPC / vSP / vRegs / Dispatch-Table / Handler-Edges** 作为可查询的一等分析摘要（不承诺强加密/运行时解密 VM 的完全静态还原）。 |
| **E-graphs / SiMBA / MSiMBA / SaMBA (2024–26)** | 线性/半线性 MBA 表达式通过位真值求值（SiMBA）与等式饱和（e-graph）化简。 | 可作为一个**轻量、带超时预算、经 Z3 离线验证健全性的按需表达式化简器**（仅对复杂度超阈值的混合位/算术节点触发，不影响普通函数延迟）。 |
| **REBench / ExeBench-FHD / ICALL-BENCH (2026)** | 字节级栈真值、不可恢复信息边界、跨函数间接调用基准设计方法论。 | 指导 §11 测试体系：严格区分“静态可证但工具漏答”与“信息已擦除静态不可证”。 |

*(注：XTRIDE/ByteTR 等需预训练权重封闭词表的神经网络类型推断暂不作为 DFA 离线核心依赖，见 §13。)*

---

## 六、可复用、改进与重设计矩阵

| 能力 | 策略 | 具体方案（保持 100% 离线独立，零外部反编译器依赖） |
|---|---|---|
| Zydis 解码器 + `dfa_visible` | **保留并改进** | 保留内置 Zydis；迁移 `read_data()` 至 `read_data_selected()`；扩充 `save_hidden` 覆盖 `imm`/`disp`；修复 `native_apx` `JMPABS` 与 NDD `address` 并补齐缓存。 |
| `ReverseDominators` (`native_dominance.hpp`) | **直接复用** | 已是迭代式 Lengauer-Tarjan $O(E \alpha(V))$，直接作为新 CFG 前/后支配树基础设施。 |
| `native_quotient.hpp` | **直接复用并统一** | 统一接入新 IR 化简（补齐 `scalar_flow` 缺失的 64 位 `high_divisor`/`Reciprocal` 与 `remainder_class`）。 |
| `fixed_width::Facts` (`native_value_bits.hpp`) | **核心改进** | 补入显式 `Bottom` 态 + 有符号区间 + 2 的幂跨度 + 小有限常量集（<=16 元素，供 CFF 状态机免过早 widen）。 |
| `native_choices.hpp` / `native_guard_range.hpp` | **保留并接入 IR** | 作为统一边谓词与分支折叠组件，取消 `native_schedule` 遇真表即禁用的限制。 |
| `native_xref_index` 五编码压缩 + `DFAXDIR2` | **保留并加固** | 修复 `CacheLock`、`has_room`、目录配额与 USN v3+；把初始 `trace()` 并行化并支持不可变快照无锁读。 |
| **52+ 套私有数据流/调用/字段引擎** | **逐步重设计替代** | 由 §7 的统一底座（`UnifiedIR` + Braun SSA + `MemorySSA` + `SCC` ABI/摘要 + `TypeStore`）统一接管并分批删减。 |
| `native_exception` FH3/FH4/SEH/LSDA | **扩展重设计** | 补齐 ELF `.eh_frame` LSDA、非 `0xff` `LPStart`、非 `uleb128` 编码、FH3 旧魔数、FH4 `flags&128` 核查、Rust `rust_eh_personality`、`setjmp`/`longjmp`、协程识别；提升为一等 `EhGraph` 并接入主 CFG/数据流/调用列表。 |
| `gpu_device` + `analysis.cl` | **重设计引擎** | 进程级共享 context + OpenCL 二进制缓存 + 双缓冲异步流水 + 本地内存规约 + LRU 驻留池 + 溢出分页 + Aho-Corasick/位并行内核。 |
| `cli_output` + `main.cpp` | **增量升级 (JSON v2)** | 单一命令注册表生成 `--help`/CLI/Session/`docs/CLI.md`；保留 v1 兼容开关，默认/可选输出 v2 结构化十六进制坐标、`coverage`、统一游标与新 AI 原语。 |

---

## 七、建议统一建设的底层分析能力（阶段 B 目标架构）

设计原则：**单一权威真相、完全按需懒计算（不破坏 40 ms 冷开优势）、不可变快照共享、零顺序依赖、显式未知/边界表达**。

```mermaid
flowchart TB
    L0["L0: BinaryImage (64-bit offsets/RVAs) + Format Adapters (PE/ELF/Mach-O/COFF/Go/Minidump) + Streaming IO"]
    L1["L1: UnifiedX86Decoder (Zydis + dfa_visible + APX cache) & Single X86Transfer Table (GPR0..31, XMM/YMM/ZMM, Flags, Effects)"]
    L2["L2: FunctionCfg (BasicBlocks, Typed Edges incl. EhThrow/Catch/Cleanup/Switch/Indirect/LongJmp, Dominators, Tarjan SCC) + EhGraph"]
    L3["L3: Demand-Driven Braun SSA + MemorySSA (AliasClass: Stack/StaticRO/StaticRW/Heap/Unknown, DynamicEpoch) + KnownFacts (Bottom/KnownBits/Signed+Unsigned Interval/SmallSet/Stride/Reciprocal)"]
    L4["L4: Interprocedural SCC Summary Engine (AbiDescriptor + may_read/must_read/may_clobber/forward_matrix/ret_summary/side_effects/noreturn) + Incremental Worklist"]
    L5["L5: Unified Dispatch & Structural Recovery (TableMemoryProvider + IndexSlicer + Context-Sensitive CFF/VM Unflattener + Region Structurer w/ Switch & EH & Irreducible Fallback)"]
    L6["L6: TypeStore & Object Flow Graph (Unification Constraints + RTTI/Vtable/Callback Integration + Streaming DWARF/PDB Seeding + Live UIDF Overrides)"]
    L7["L7: Parallel Snapshot Xref & Multi-Tier Search (RCU IndexSnapshot + Persistent LiteralIndex + OpenCL Async GPU Pipeline + Unified Memory Budget)"]
    L8["L8: Multi-View Renderer (Semantic IR -> Pseudo/Asm/Summary/Fields/SourceMap) + CommandRegistry & AI-Native JSON v2"]

    L0 --> L1 --> L2 --> L3
    L2 --> L4
    L3 --> L4
    L3 --> L5
    L4 --> L5
    L3 --> L6
    L4 --> L6
    L5 --> L6
    L0 --> L7
    L2 --> L7
    L5 --> L7
    L4 --> L8
    L5 --> L8
    L6 --> L8
    L7 --> L8
```

### 各层核心数据结构契约（精简规格）

1. **`BinaryImage` (L0)**：将 `rva`/`vsize`/`raw_size`/`entry_rva`/`image_size` 统一升为 `uint64_t`（热路径紧凑索引可在段内存相对 `uint32_t` 偏移以免膨胀一倍！）；抽象 `RelocationView`（PE `HIGHLOW`/`DIR64`、ELF `RELATIVE`/`GLOB_DAT`/`JUMP_SLOT`/`RELR`、Mach-O `CHAINED_FIXUPS`/`DYLD_INFO`）、`SymbolView`、`UnwindView`、`EhView` 与流式分块读接口（不强迫全文件 `mmap`）。
2. **`X86Transfer` (L1)**：全库**唯一**的 x86-64/APX/AVX/FP 语义转移表（操作数角色、隐式读写寄存器与标志、部分写零扩展/保留规则、内存读写字节掩码、`XCHG` 同步交换语义、`DIV/MUL/MULX/CDQ/CQO`、`REP*`、`VZEROUPPER/ALL`、`EVEX {k}{z}` 零掩码 vs 合并掩码），彻底终结 52 套引擎各自硬编码指令行为。
3. **`FunctionCfg` + `EhGraph` (L2)**：不可变基本块 CSR 图（前驱 + 后继双向），边类型枚举 `{Fall, CondTrue, CondFalse, SwitchCase, Indirect, TailCall, EhThrow, EhCatch, EhCleanup, EhFilter, EhResume, LongJmp}`；内建迭代 `Lengauer-Tarjan` 正/反向支配树与 `Tarjan SCC`（**支持任意多入口与不可约循环，无 63/64 块上限**）。重叠冲突**按局部基本块/推测边隔离**，绝不丢弃整函数跳表。
4. **`BraunSsa` + `MemorySSA` + `KnownFacts` (L3)**：
   - 对单函数按需物化寄存器（GPR0..31、XMM/YMM/ZMM 分量、5 标志位独立 1-bit `ValueId`）与非逃逸栈槽 `Phi`（消除 `128` 步回放截断与 `64` 块限制）。
   - `MemorySSA` 为每次内存读写挂接 `MemoryUse`/`MemoryDef`/`MemoryPhi`，配合 `AliasClass` + `StackEpoch`（建模 `alloca`/`__chkstk`/对齐）+ 插件式运行时契约（Win64 CRT **与** SysV `libc.so.6` / `musl` / Rust core）。
   - `KnownFacts` 显式区分 `Bottom` / `Top` / `KnownBits` / `UnsignedRange` / `SignedRange` / `SmallConstSet(<=16)` / `Power2Stride` / `ReciprocalTag`，单点统一驱动常量折叠、SCCP 死边消除、分支守卫、跳表上界与 `origin`。
5. **`AbiDescriptor` + `SccSummary` (L4)**：
   - 将 `Image::sysv_abi()` 单布尔替换为**函数级 `AbiId`**（`Win64`, `SysV64`, `Vectorcall`, `GoRegAbi`, `Custom{...}`，支持未来扩展 x86-32/ARM64）。
   - `SccSummary` 按 `(target_rva, abi_id)` LRU 缓存（彻底消除按调用点 PC 索引与 32 上限顺序依赖），字段含：`may_read` / `must_read`（寄存器+栈字节掩码）、`may_clobber`（直接统一取代 `direct_leaf_untouched`/`PriorSetup`/`leaf_masks`）、`forward_matrix`（任意跳数透传矩阵 `callee_slot -> caller_slot`）、`ret_summary`（GPR/XMM/sret 别名/可能值域）、`eh_behavior`（`nothrow`/`may_throw`/`noreturn`）、`mem_effects`（纯/只读/写参数/写全局/未知）。
   - 对直接/相互递归 SCC 在单调格上迭代至不动点（有界燃料内未收敛则显式保留 `Unproved`）；`CallPeers` 退为**独立标记的启发式补证层**（按排序 RVA 确定性选样，绝不污染 sound 结论）。
6. **`DispatchSolver` + `StructuralRegion` (L5)**：
   - 统一跳表与间接分派：`TableMemoryProvider`（只读、PE `DIR64`、ELF `RELATIVE`、可显式标记的初始值假设）+ `IndexSlicer`（基于 `BraunSsa`+`KnownFacts` 提取任意重映射/掩码/加减/分桶表达）+ 有界上下文敏感抽象解释器（允许经 `SccSummary` 建模 `CALL` 副作用，同时覆盖 **CFF 反平坦化与字节码 VM `vPC`/`vSP`/Handler 恢复**）。
   - 区域结构化以 `Switch`、`Loop`、`Try/Catch/Finally`、`IrreducibleScc` 为一等节点，彻底删除 `!switches.empty() || !jumps.empty()` 全函数 bailout；`LargeBodyPages` 与小函数共享同一规划逻辑并持久化窗口索引。
7. **`TypeStore` + `ObjectFlowGraph` (L6)**：
   - 独立于 PDB/DWARF 的类型约束求解器（位宽、有/无符号、`Ptr(T)`、`Array(T, stride)`、`Struct{offset -> Field}`、`Union`、`CodePtr(AbiSig)`、`Conflict`/`Top`）。
   - 将 RTTI（MSVC + Itanium）、虚表、多重继承 `(base_offset, BaseType)`、回调写入点、`std::function`/常见 STL（`vector`/`string` SSO/`map`）布局特征与流式 DWARF（解除 4 MiB 上限）/PDB 作为约束种子，通过 `CallGraph` 双向传播并与 AI 会话内实时 UIDF 覆盖打通。
8. **`IndexSnapshot` + `UnifiedBudget` + `CommandRegistry` (L7–L8)**：
   - 不可变 `std::shared_ptr<const IndexSnapshot>` RCU 读写分离，后台 xref 支持取消/进度/多工作线程分片遍历；`CacheLock` 改有界重试，目录配额与单文件上限解耦、内容哈希去重、真实 LRU、支持 USN v3+ 与大文件分块指纹。
   - **单一进程内存预算管理器**（按权重动态分配 `FunctionHistory`、`FlowSession`、`Xref`、`LiteralIndex`、`GPU` 驻留池）。
   - **单一命令注册表**驱动 `--help`、CLI 解析、Session 解析、`docs/CLI.md`；升级 JSON v2（规范十六进制 `addr`、全模式 `coverage`、统一 `next` 游标、统一错误码、每行可开关 `source-map`），新增 AI 关键原语：`sections`/`exports`/`imports`/`symbols`/`vtables`/`callgraph`/`struct-survey`/`batch`/`xref-candidates`/`outline`/`grep-fn`/会话内 `rename`+`sig`+`field`+`save-project`+`ghidra`+`cancel`。

---

## 八、完整优化路线及各项依赖关系（阶段 B 集中开发蓝图）

```mermaid
flowchart LR
    P0["Phase 0: 紧急健全性与卫生修复\n(4-8h)"] --> P1["Phase 1: 统一 L1/L2/L3 底座\n(X86Transfer + FunctionCfg/EhGraph + BraunSSA/MemorySSA/KnownFacts)\n(20-30h)"]
    P0 --> P4["Phase 4: 基础设施/缓存/并发/GPU/搜索\n(可与 P1-P3 并行推进)\n(14-20h)"]
    P0 --> P5["Phase 5: CommandRegistry & JSON v2 & AI 原语\n(CLI/Session 一致性 + 大函数分页修复)\n(8-12h)"]
    P1 --> P2["Phase 2: L4 SCC ABI/调用摘要 + L5 Dispatch/CFF/VM/结构化\n(迁移并删除 30+ 重复引擎)\n(24-36h)"]
    P1 --> P3["Phase 3: L6 TypeStore / OFG / RTTI / 多继承 / 完整 EH\n(18-26h)"]
    P2 --> P3
    P2 --> P6["Phase 6: 统一渲染器 + 拆分 native_function.cpp + 阶段 C 全面验收\n(12-18h)"]
    P3 --> P6
    P4 --> P6
    P5 --> P6
```

### 各阶段精确交付清单（含涉及文件与回归不变量）

#### Phase 0 · 紧急健全性与工程卫生修复（4–8 h，低风险独立交付）
1. 修复未提交 `src/core/native_stack_calls.cpp`：
   - `XCHG r1, r2` 改为同步交换双方完整抽象状态（含 32 位零扩展、`87 C0` 自交换、`mem-reg` 标 `used=true`）；
   - `leaves` 键由 `s.prior.pc` 改为被调目标 RVA 并解除 32 硬上限；
   - `direct_leaf_untouched` 补 `!image.go_code(body->start)`；
   - 将 `preserved()` 接入 `confirm_stack_peer` / `all_self_calls` / `bind_registers`。
2. 修复已证实的低成本硬 Bug：`native_value_bits.hpp` 增加 `Bottom` 态（先保现有调用语义不变）；`native_scalar_ssa.cpp:1173` `JMP` 后清 `ready`；`native_local.cpp:3753` 对齐 `paths>4` 与 `depth=3`；`native_xmm.cpp:201` 修正 `{k1}{z}`；`native_apx.cpp:534,347` 修 `JMPABS` 保留位与 NDD `out.address`；`native_function.cpp:6492` 修复 `LargeBodyPages::page` 的 `explain=false`；`native_frame.cpp:1070` 槽位二分查找；`native_macho.cpp:243` 段重叠用 `vsize`；`minidump.cpp:216` 不因部分 `memory64` 丢弃 `MemoryListStream`；`search_blocks.hpp:169` 防 `length==0` 下溢；`native_query.cpp` / `main.cpp:143` 校验 `--max-depth`；`cli_output.hpp:265,524` 修 `search  foo` 与 `xref 1000&`。
3. 消除 `native_decode.hpp` `read_data()` 可迁移处的双倍解码，修正 `dfa_visible.inc:276` 热槽驱逐。

#### Phase 1 · 统一底层底座 L1 + L2 + L3（20–30 h，核心地基）
1. 新增紧凑模块：`x86_transfer.{hpp,cpp}`、`ir_cfg.{hpp,cpp}`（复用 `native_dominance.hpp` + Tarjan SCC + 局部重叠隔离 + 一等 `EhEdge`）、`ir_ssa.{hpp,cpp}`（Braun 2013 按需剪枝 SSA + 显式位宽/部分写/1-bit flags）、`ir_memory_ssa.{hpp,cpp}`（`AliasClass` + `StackEpoch` + 双 ABI CRT/libc 契约）、`ir_facts.{hpp,cpp}`（`KnownFacts` 含 `Bottom`/有符号无符号区间/已知位/小集合/stride/reciprocal + 稀疏条件传播 SCCP）。
2. **第一批迁移**：将 `origin_query` / `stack_origin` / `XmmTrace` / `BranchFlags` / `Constants` 接入 L3（立即消除 128 步截断、64 块限制、直接映射缓存抖动、循环无法合流与 ELF/Win64 非对称门控）。
3. **验证门槛**：保留现有全部 `test_native_origin_*` / `test_native_predicates` / `test_native_scalar_ssa` / `test_native_apx` 语义一致，新增 500 变量/5000 块压力验证与 Z3 转移表验证。

#### Phase 2 · 跨函数 SCC ABI 摘要 (L4) + 统一分派/CFF/VM/结构化 (L5)（24–36 h，最大正确性杠杆）
1. 建立 `abi_desc.{hpp,cpp}`（函数级 `AbiId`：Win64、SysV64、vectorcall、GoRegAbi、Custom）与 `scc_summary.{hpp,cpp}`（LRU 按 `(target_rva, abi_id)`、`may_read`/`must_read`/`may_clobber`/`forward_matrix`/`ret_summary`/`eh_behavior`、SCC 不动点）。
2. **统一调用恢复**：把 `native_call_inputs` + `native_stack_reads` + `native_call_path` + `native_stack_calls` + `native_register_calls` + `native_call_peers`（降级为显式标记启发式）+ `native_callsite` + `native_return` 迁移至 L4，解决 **Win64 栈参数 76%→90%+、零参数 57%→92%+、浮点 71%→85%+、常量 88%→93%+**，同时一次性赋予 **SysV AMD64** 同等栈参数/浮点/零参数恢复能力，并打通多跳包装、sret 推断、递归与相互递归！
3. **统一分派与反平坦化/VM**：用 L3+L4 的 `TableMemoryProvider`（含 ELF `R_X86_64_RELATIVE` + 可选可写假设）+ `IndexSlicer` + 上下文敏感抽象解释（允许 `CALL` 经 `SccSummary` 建模、有限状态集不提前 widen）替换 8 套分散跳表引擎；支持 16/32 位字节码、相对表、call-threaded 分派与 `vPC`/`vSP`/Handler 摘要输出。
4. **移除全函数结构化 bailout**：让 `native_regions`/`native_cold`/`native_rejoin`/`native_schedule` 以 `Switch`、`EhRegion`、`IrreducibleScc` 为一等区域，按 SCC 局部结构化，并在离线验收接入 CF-GKAT 等价验证。

#### Phase 3 · 完整 EH (L2) + `TypeStore` / OFG / 虚表 / RTTI / 调试信息 (L6)（18–26 h）
1. **EH 全面补齐**：ELF/Itanium `.eh_frame` LSDA（支持任意 `LPStart`/call-site 编码/本地 `_ZTI*`）；Win64 LSDA 非 `0xff`/非 `uleb128`；FH3 旧魔数 + 静态 CRT `_CxxThrowException`；FH4 完整标头检查 + 分离片续行；Rust `rust_eh_personality`；`setjmp`/`longjmp` 异常边/非易失破坏屏障；C++20/Rust 协程状态机帧识别；将 EH 调用与 `try/catch/finally`/析构清理统一接入 `calls` 与 `explain`/`decompile`（解除 `gnu_roots` 特例）。
2. **`TypeStore` + `ObjectFlowGraph`**：基于 TRex/BinDSA 思想在 L3/L4 上建立约束求解器（基础位宽+符号、指针、数组 stride、嵌套 struct、union 候选、函数指针、sret），合并 MSVC/Itanium RTTI + 虚表 + 多重继承 `(base_offset, BaseType)` + 回调写入点 + 常见 STL 容器（`std::vector`、`std::string` SSO、`std::map`、`std::function`），解除 `native_debug.cpp` `.debug_info <= 4 MiB` 硬限制，支持会话内实时 UIDF 注入覆盖。

#### Phase 4 · 大文件、并发 xref、缓存与 RTX 5060 Ti GPU 重构（14–20 h，可与 P1–P3 并行）
1. **L0 64 位与流式 IO**：解除 `search.cpp` 不必要全文件 `mmap`、流式 SHA-256、POSIX `O_DIRECT`/异步块读、Mach-O fat 加载器 + `LC_DYLD_CHAINED_FIXUPS` + Go `__gopclntab`、ELF `ET_REL`/`PN_XNUM`/`DT_RELR` 槽发现。
2. **缓存与锁**：解耦 `per_file_limit` 与总配额（默认可配如 4 GiB）、写入实测字节检查、真实 LRU、内容哈希去重、`CacheLock` 有界重试、USN v3+ 与 `$XDG_CACHE_HOME`、>256 MiB 非 USN 分块指纹；实施全进程 `UnifiedBudget`。
3. **并行与无锁 xref**：`IndexSnapshot` RCU 快照分离（消除 `try_to_lock` 漏边与前台阻塞）、后台 `cancel`/`status` 与非阻塞 EOF；按段/根分片并行化初始 `trace()`；补 `.CRT$XCU`/`.init_array`/`.eh_frame`/虚表种子与可选 `xref-candidates` 线性扫；扩展 `native_string_refs.cpp` 覆盖 `HIGHLOW`/RVA 表/ELF/Mach-O。
4. **搜索与 OpenCL GPU**：Lower `ManyPatterns` 阈值 16→3；解除 256B AVX2 与 8 线程上限；持久化 `LiteralIndex` 侧车；支持 Unicode 简单大小写折叠与按需编码（UTF-16BE/UTF-32/GBK/Shift-JIS）；GPU 改共享 context + 二进制缓存 + 双缓冲异步事件流水 + 本地内存规约 + 溢出分页 + 放开 VRAM 驻留预算并加 LRU + 可选 GPU 批量解码支持前缀/VEX/EVEX。

#### Phase 5 · `CommandRegistry`、JSON v2、AI 原语（8–12 h，可与 P1–P4 并行）
1. 单一命令注册表自动生成 `--help`、CLI 解析、Session 解析与文档校验。
2. **JSON v2**：统一 `addr` 十六进制、全模式 `coverage` 对象（含 `unresolved` 列表）、统一 `next` 游标、统一错误码、`source-map` 逐行可开关且无静默截断、剥离散文限定语至紧凑枚举 `flags`；修复会话 `reader_entries` 污染与 `direct_call_owner` 误清。
3. **新增 AI 原语**：`sections`, `exports`, `imports`, `symbols`, `vtables`/`vtable ADDR`, `callgraph ADDR DEPTH`, `struct-survey`, 异构 `batch`, `outline`/`grep-fn`, `xref-candidates`, 会话内 `ghidra`/`cancel`/`status` 及实时 `rename`/`sig`/`field`/`comment`/`save-project`。

#### Phase 6 · 拆分 `native_function.cpp` + 统一渲染器 + 阶段 C 全项目验收（12–18 h）
1. 将 7,840 行 `native_function.cpp` 拆为 `cfg_discover` / `ir_lift` / `ir_simplify` / `ir_structure` / `render_text` / `render_cost` / `large_pages`，持久化窗口 `offsets`。
2. 重新校准 `prefer_assembly` 代价模型（不受散文标签干扰），扩充常见 SIMD/标志保留指令提升，删除已迁移完毕的旧冗余引擎代码（预计净删减 **25,000–40,000 行**重复实现）。
3. 执行 §11–§12 完整验收矩阵与独立盲测集。

---

## 九、优化优先级、预计收益、风险与依据

| 优先级 | 任务 | 使用频率 | 严重度 | 通用性/辐射面 | 预计收益 | 风险与缓解 |
|---|---|---|---|---|---|---|
| **P0** | Phase 0 紧急 Bug（`XCHG`、`leaves[32]`、`Bottom`、`LargeBodyPages`、`CLI` 陷阱） | 极高 | 高（含健全性） | 跨模块 | 立即止血、消除已知错答/顺序依赖/大函数退化 | 极低；逐项最小回归验证 |
| **P0** | Phase 1 统一 `X86Transfer` + `FunctionCfg` + Braun SSA + `MemorySSA` + `KnownFacts` | 极高 | 极高 | 全库核心 | 消灭 52 套重复维护，消除 128 步/63 块/循环盲区，为 P2/P3/P6 提速 | 中-高；用新旧双跑对拍（differential check）逐模块切换 |
| **P0** | Phase 2 L4 SCC ABI 摘要 + 调用恢复 | 极高 | 高 | Win64+SysV+递归+多跳 | 追平/超越 Ghidra：栈 76%→90%+、零参 57%→92%+、浮点 71%→85%+、SysV 对等 | 中；严格保留 `0` 错误常量与零凭空造参 |
| **P1** | Phase 2 L5 统一 Dispatch/CFF/VM + 取消全函数 Bailout | 高 | 高 | 大函数/解释器/混淆 | 解除 switch/不可约/CALL 对结构化的全面封锁；支持 CFF 与教学/实战 VM | 中；离线 CF-GKAT 等价验证 + 有界燃料防卡死 |
| **P1** | Phase 3 完整 EH (`EhGraph` + ELF LSDA + FH3/4 + Rust + `setjmp`) | 高 | 高 | 全 C++/Rust/Win/Linux | 修复 ELF/Rust/MSVC EH 盲区与异常路径数据流穿透误导 | 中；需用 §11 专门 EH 真值工程验证 |
| **P1** | Phase 3 `TypeStore` / OFG / RTTI / 虚表 / 多继承 / DWARF >4 MiB | 高 | 中-高 | C++/OOP/无符号程序 | 实现无符号跨函数结构与类恢复，反哺虚调用与 ABI | 中-高；严格区分“证明类型”与“候选类型”防错误传播 |
| **P1** | Phase 4 缓存/锁/RCU xref/并行 `trace()`/`SymbolRootsOnly` 修复 | 高 | 高 | 中大型/ELF/并发任务 | 消除丢边/丢写/阻塞；rustc 等冷建 xref 再提速 3–6×；ELF 召回大幅提升 | 低-中；保持单机离线磁盘一致性与幂等 |
| **P2** | Phase 5 `CommandRegistry` + JSON v2 + AI 原语 + 实时 UIDF | 极高 | 中 | 全 AI 工作流 | 显著降低 AI 轮数、误解析率与总任务 token（预期再省 20%–40%） | 低；保留 v1 兼容避免破坏现有脚本 |
| **P2** | Phase 4 RTX 5060 Ti OpenCL 流水 + 多模式搜索 + 流式 IO | 中-高 | 中 | GB 级/多关键词/频繁换词 | 多关键词与重复搜 GB 级文件提速数倍至数十倍；解除 >RAM/4GiB 限制 | 中；保留完整无 GPU CPU 路径与逐命中精确校验 |
| **P2** | Phase 6 `native_function.cpp` 拆分 + `prefer_assembly` 校准 + 删除旧引擎 | 高 | 中 | 可维护性/输出质量 | 降低纯汇编回退率；删减 2.5–4 万行重复债 | 低（前阶段稳定后收口） |

---

## 十、全项目测试矩阵及当前缺失的测试

### 10.1 现有测试盘点 `[已证实]`
- **Windows CTest 65 项**：
  - 7 个 C++ 单测：`xref_unit`、`decode_unit`、`rich_cycle_unit`、`gpu_decode_unit`、`search_blocks_unit`、`search_disk_unit`、`current_image_unit`。
  - 56 个 Python `test_*.py` 套件 + `analysis_gpu_off`/`analysis_gpu_on`（7 + 56 + 2 = 65，与 `2026-12-28-win64-call-flow.md` 实测 `CTest 65/65` 一致）。
- **未注册进 CTest 的 3 个大文件测试**：`test_native_xref_large_code.py`、`test_native_xref_oversize.py`、`test_native_xref_runs.py`。
- **真实程序语料**：50 项目 / 54 份主要 Win64 DLL + 148 份扩展构建（全部为 **MinGW GCC/Clang stripped Win64 DLL**，24 KB–1.05 MB；**注意已长期用于调优，不再算独立盲测集**）。
- **专项脚本**：`tools/bench_native_*.py`、`tools/native_call_benchmark/`（含 48+ 项评分器单测）。

### 10.2 全模块覆盖缺口矩阵

| 能力方向 | 现有测试覆盖 | **关键缺失（盲区）** |
|---|---|---|
| 格式与加载 | 基础 PE/ELF/Mach-O/COFF/Go/Minidump | **fat/universal Mach-O、`DYLD_CHAINED_FIXUPS`、ELF `ET_REL`/`PN_XNUM`/`DT_RELR`/大端拒绝、PE 多 RSDS、Go Mach-O 与泛型、Minidump 混合流 5+9、>4 GiB RVA 拒绝/支持** |
| 解码与 APX | `decode_unit`, `test_native_apx.py` (LLVM 对照) | **APX `JMPABS` 保留位负例、NDD 内存源 `address`、隐藏操作数缓存驱逐、`XCHG` 全状态（含 `87 C0` 与非新鲜源）、AVX-512 `{k1}{z}` 零掩码** |
| CFG / 跳表 / 结构化 | `switch_forms/matrix/closure`, `rejoin`, `paths`, `state_dispatch` | **含 `CALL` 的 CFF、多层不可约 CFG、可写/重定位（ELF `RELATIVE`）表、哈希/计算分派、switch+loop+cleanup 组合、单字节重叠抗破坏、>4096 指令 `LargeBodyPages` 等价性** |
| 异常处理与特殊控制流 | `test_native_seh.py`, `test_native_throw_flow.py`, `test_native_resume.py` | **MSVC FH3 旧魔数/静态 CRT、FH4 压缩复杂嵌套、ELF `.eh_frame` LSDA、Rust panic/unwind、`setjmp`/`longjmp`、C++20 协程真实编译器帧、共享清理块+循环+间接调用组合、抛异常后数据流失效验证** |
| 数据流 / SSA / 别名 | `scalar_ssa`, `origin_joins/slots`, `spills`, `slots`, `predicates` | **500+ 变量超大函数、>64 前驱 `stack_origin`、>128 步 `origin` 链路、`Bottom`/`Top` 矛盾分支消除、复杂指针别名+堆读写、`alloca` 动态栈与循环组合、64 位魔数除法** |
| ABI 与调用恢复 | Win64 54+148 DLL、`call_inputs/site/stack_calls/register_calls` | **Linux ELF SysV AMD64 同规模三方对照、macOS Mach-O、MSVC `/O1 /O2 /LTCG` 内部 CC、相互递归 SCC、变参/sret 语义真值、多跳包装转发、不同编译器同源码交叉对照、非零顺序依赖置换测试（乱序查询稳定性）** |
| 类型与结构恢复 | `fields`, `large_fields`, `pdb`, `debug` | **无符号自动结构/类/嵌套/联合体/位域/枚举真值、多继承/虚继承、虚表+RTTI+回调组合、STL 容器（`vector`/`string`/`map`/`shared_ptr`/`function`）、>4 MiB `.debug_info` DWARF** |
| 复杂混淆与 VM | 极小无调用 `state_dispatch` + 简单 Rust async | **全套 CFF + 多级状态机 + 栈式/寄存器式/混合式教学 VM + VM+EH + VM+CFF（详见 §11）** |
| Xref / 搜索 / 并发 | 3 个未入 CTest 的大文件测试 + `search_ranges` | **>32 GiB（超本机 31.4 GiB 物理内存）真实磁盘流式搜索、3–15 模式性能、Unicode 大小写/UTF-16BE/UTF-32、并发后台 `xref &` + 前台查询零丢边测试、EOF 取消、缓存锁竞争多进程并发、非 USN 卷 >256 MiB 缓存、ELF 静态函数/虚表/`.init_array` 召回** |
| 规模与性能 | 2 GiB 未映射零尾部 + rustc 172 MiB xref | **GB 级稠密 `.text`（数百万指令/数十万函数/数千万 xref）、超大单函数（100K+ 指令）、海量字符串与重复模式、大资源段+小代码、长时千轮会话 RSS 曲线、RTX 5060 Ti 真实 GPU 吞吐与溢出测试** |
| CLI / AI 自主体验 | `evidence_views`, `native_query`, `standalone` | **`--help`/CLI/Session/`CLI.md` 自动一致性测试、JSON v2 schema 校验、未知选项/多余参数拒绝、双空格 `search`、`xref&`、独立零先验 AI 端到端任务成功率基准** |

---

## 十一、复杂测试程序与基准体系构造计划

**总原则**：所有复杂测试采用**参数化、种子可复现的工程生成器**置于 D/E 盘（不污染 C 盘与主仓库二进制），**保留完整源码与可执行参考输出作为黄金真值（Golden Oracle）**，且**跨编译器（MSVC `/Od /O1 /O2 /LTCG`、Clang `-O0/-O2/-O3/-Os`、MinGW GCC、Linux GCC/Clang、rustc）**批量生成。同时冻结至少 **15–20 个此前从未参与 DFA 调优的独立项目家族**（涵盖数据库如 SQLite/DuckDB/LMDB、解释器如 CPython/LuaJIT/Wasm3、编译器/工具链、音视频 FFmpeg/dav1d、图形库、大型 C++ 桌面/网络程序、Rust 与 Go 工具）作为**独立盲测验证集**，防止过拟合。

### 11.1 六大自建参数化复杂测试家族

1. **异常处理专项家族 (`eh_suite`)**（MSVC FH3/FH4/SEH + Clang/GCC Win64 LSDA + Linux ELF LSDA + Rust）：
   - 多层嵌套 `try/catch`（类型过滤 + `catch(...)`）与 rethrow；
   - 多对象构造中途抛异常的逆序 RAII 析构；
   - 普通返回与异常返回共享同一清理块（验证不会误合流寄存器状态）；
   - EH 与循环、递归、间接调用、switch 组合；
   - Windows SEH `__try/__except(filter)/__finally` + `__leave` + `GetExceptionCode()`；
   - `setjmp`/`longjmp` 跨层跳转与局部量破坏；
   - C++20 `co_await`/`co_yield` 与 Rust `async` 协程真实状态机。
   - **真值检查**：保护区间、异常边可达集合、析构/catch 调用完整度、正常/异常寄存器隔离不误报、抛异常后不可假设未破坏。

2. **复杂控制流专项家族 (`cfg_suite`)**：
   - 5–8 层嵌套循环 + 多重提前 `break`/`continue`/多出口；
   - 构造不可约双入口/多入口 SCC（含循环内再嵌不可约子图）；
   - 2–3 级嵌套 switch（密集表 + 稀疏二分 + 哈希/桶移位 + 重定位指针表 + 相邻表）；
   - 多入口/多出口/冷热分离/共享尾部/尾调用链；
   - 50–500 个回调与函数指针分派网络（含静态表、运行期注册表两类对照）。
   - **真值检查**：边集合完整度、无虚假确定边、Offline **CF-GKAT 迹等价验证** + 随机输入执行对拍。

3. **控制流平坦化专项家族 (`cff_suite`)**：
   - 取排序、CRC/哈希、状态协议解析、树遍历、矩阵运算等有明确输出真值的普通算法，参数化生成：
     - 单层 switch 平坦化 / 双层嵌套平坦化 / 平坦化内含真实循环与 `CALL`；
     - 状态变量变换形式：常量直赋、XOR/加减扰动、条件 `CMOV`/`SETcc`/位运算选择、栈槽持久化状态；
     - 叠加不透明谓词（Z3 可证恒真/恒假）+ 虚假死分支 + 异常清理路径。
   - **真值检查**：真实业务边恢复率、死分支剔除率、数据依赖保留率、相对于未平坦化源码的 token 膨胀比与 AI 语义问答正确率。

4. **复杂虚拟机与解释器专项家族 (`vm_suite`)**：
   - 自行构造 3 套语义清晰、可双执行核对的教学型 VM，并覆盖 **排序、字符串匹配/编码、数学计算（FFT/大整数/素数筛）、容器操作（动态数组/哈希表）、表达式求值/AST 解释** 5 类工作负载：
     - **栈式 VM**：operand stack + `vPC` + 局部变量帧 + 嵌套虚拟函数调用；
     - **寄存器式 VM**：32/64 虚拟寄存器 + 变长指令编码 + 条件跳转与循环；
     - **混合式解释器**：两级指令分派（前缀/子表）+ 寄存器+栈混合 + 宿主函数回调交互 + **VM+EH**（虚拟异常抛出/捕获）+ **VM+CFF**（状态机套解释器）。
   - 分别以 switch 分派、computed goto（direct threading）、函数指针表（call threading）、相对偏移表编译。
   - **真值检查**：识别 dispatcher / `vPC` / `vSP` / `vRegs` 状态变量与全部 handler 边界及字节码表结构；**能区分静态可证的解释器语义与依赖运行时字节码输入的执行路径**，零虚假确定结论。

5. **数据流与类型专项家族 (`dataflow_type_suite`)**：
   - 100 / 300 / 600 个活跃变量的超大函数（寄存器溢出 + 栈槽生命周期复用）；
   - 多路径值合并（>64 前驱）、循环诱导变量、复杂指针别名（同类型/联合体/`restrict` vs 非 `restrict`）；
   - 深层嵌套结构体、联合体、位域、定长/变长数组、枚举、struct 按值传参/返回（`sret`）；
   - 整数/浮点/SIMD 混合传参、参数消除与死空位、寄存器复用、多层包装转发、直接与相互递归；
   - C++ 单继承、多重继承（含 `this` 偏移调整 thunk）、虚继承、虚表/RTTI、STL（`vector`, `string` SSO, `unordered_map`, `shared_ptr`, `function`）；
   - 相同源码 × 3 编译器 × 4 优化等级交叉构建，另配 >4 MiB `.debug_info` 验证调试解析无截断。

6. **规模与并发专项家族 (`scale_suite`)**：
   - GB 级真实稠密可执行文件（合成/真实大型工具链组合：数百万指令、10 万–50 万函数、数千万 xref）；
   - 超大单函数（10K / 50K / 100K 指令）；
   - 巨量字符串 + 高重复模式（测试 GPU 4096 溢出分页与本地内存规约）；
   - 超大资源段 + 极少代码；
   - **>32 GiB 输入（超过本机 31.4 GB RAM）**，放于 E 盘（260 GiB 可用，测试后及时清理）；
   - 长时间千轮交互会话（监控 RSS 稳定性）与前台查询 + 后台 `xref &` + 多进程缓存锁竞争并发压测。

### 11.2 公平三方对照协议（IDA 9.2 vs Ghidra 12.1 vs DFA）
- **输入公平**：三方均接收同一份 stripped 二进制，各自启用正常可用的标准配置（如 Win64/SysV 对应规范；无人工手工改签名）。同时记录**有源码/执行真值**时的客观准确率——**以实际真值为唯一权威（IDA/Ghidra 也可能错）**。
- **平台扩展**：除 Win64 PE 外，补建 **Linux ELF64 SysV AMD64（30+ 真实库）** 与 **MSVC `/O2 /LTCG`（含 FH3/FH4/RTTI/STL）** 对照集。
- **完整维度**：函数识别、CFG 完整性、EH 路径、间接目标、参数/返回值/sret/零参、类型与结构、数据流与常量、xref 与搜索、复杂程序（CFF/VM）语义理解、**错答/遗漏/错误确认率**、冷开与后续 P50/P95/P99、完整端到端任务耗时、**总 token 与查询轮数（AI 独立完成任务测试）**。

---

## 十二、阶段 C 完整统一验收标准

所有阶段 B 改造合流后，**一次性**跑全量验收；任一指标未达标时须先归因根因与同类机制，集中修复后整轮复验（严禁退化回逐样本补丁循环）：

1. **健全性与零回归底线（一票否决）**：
   - 全量 CTest（含补入的 3 个大文件测试、GPU on/off、全部新专项测试）**100% 通过**；
   - 错常量 = `0`，非法调用/非法 xref/额外虚假跳表边 = `0`，错误确认（将运行时未知宣称为确定）= `0`；
   - 乱序查询与冷/热缓存一致性：随机打乱会话查询顺序与预热状态，确定性语义结果 **100% 一致**；
   - 无 GPU（`--gpu=off`）与 GPU（`--gpu=on`）搜索/解码结果 **100% 一致**。
2. **核心能力目标（对照 `c1681a7` 与 IDA/Ghidra）**：
   - Win64 54 份主基准（回归护栏）：严格调用 ≥ **90%**（宏观）、栈参数 ≥ **88%**（追平/超 IDA 86.2%）、零参数 ≥ **85%**（大幅缩小与 Ghidra 差距）、浮点 ≥ **80%**、常量 ≥ **92%**，且不丢失既有正确项；
   - **独立盲测集（15–20 个新项目家族）**与 **ELF SysV 对照集** 上，核心指标趋势与主集一致（无过拟合落差 >5 pt）；
   - **EH / CFG / CFF / VM / Type 专项家族**：ELF LSDA/FH3/FH4/SEH/Rust/`setjmp` 识别与隔离通过率按预期达标；CF-GKAT 离线等价验证 **0 反例**；CFF（含 `CALL`）与教学 VM 核心结构/数据流恢复达标且不误报运行时未知；
   - `assembly_only` 回退率从 5.0% 降至 **<2.0%**（排除真正的纯 APX/不可提升指令）；`LargeBodyPages` >4096 指令与小函数行为完全一致。
3. **性能、规模与资源底线**：
   - 已知地址新进程冷开 P50 **≤ 45 ms**、P95 **≤ 75 ms**（守住 50×–400× 领先优势）；
   - 会话常规查询 P95 相比 `c1681a7` **不明显退化**（目标持平或下降）；
   - `rustc_driver` (172 MiB) 首次冷建 xref 借助并行遍历较 10.86 s 再降 **≥ 2.5×**；
   - 后台 `xref &` 并发下前台 `explain`/`calls` P95 **< 2 ms**，**0 静默丢边**，EOF 支持快速取消；
   - 全进程 RSS 严格受控于 `UnifiedBudget`（长会话千轮无泄漏）；>RAM 流式搜索与 GB 级稠密 `.text` 无崩溃、无 32 位截断；
   - RTX 5060 Ti 异步 GPU 在 GB 级多关键词/重复换词上相比纯 CPU 有显著实测端到端加速且 4096 溢出零丢弃重扫。
4. **AI 独立使用体验**：
   - `--help` / CLI / Session / `docs/CLI.md` 自动化一致性检查 **0 漂移**；
   - JSON v2 全部字段校验通过（十六进制统一、全模式 `coverage`、统一游标、结构化错误）；
   - 盲测 AI Agent（仅可见 `--help`/工具输出）完成 9 类端到端任务成功率显著提升，总 token 与查询轮数在同任务上较 `c1681a7` 再降 **≥ 20%**（相对于 IDA/Ghidra 省 **40%+**）。

---

## 十三、暂时不值得投入精力的方向

> 注：以下为当前研发阶段的资源分配判断，**不应作为永久限制硬编码进产品**。

1. **微秒/单次几毫秒级局部 micro-opt**：例如在非批量热路径上逐条手写汇编替代 Zydis、或把单次 0.18 ms 查询优化到 0.15 ms（除非在批量任务中累积成数秒/数十秒差距）。
2. **引入外部重型依赖（LLVM/Java/Ghidra/Python/angr/在线 LLM）作为 DFA 默认运行时**：会直接摧毁 40 ms 冷开、离线单可执行文件与确定性优势。
3. **封闭词表深度学习类型/变量名猜测（如 XTRIDE 类）**：易编造错误语义名、增大模型体积与延迟、违背 DFA“零猜测、重证据”定位；若未来引入，仅作离线可选候选排序。
4. **全面重写 Zydis**：Zydis + 改进后的 `dfa_visible` + 带缓存 `native_apx` 已足够快且可靠；只需针对实测热点优化双倍解码与模板槽。
5. **非 x86-64 架构（ARM64/RISC-V/x86-32）的实际语义实现**：现阶段先把 `BinaryImage` 与 `AbiDescriptor` 接口留好（避免架构锁死），等 x86-64 全线统一底座稳固后再按需接入新架构前端。
6. **传统 GUI、图形化 CFG 浏览器或无关逆向脚本框架功能**：偏离“面向 AI 的高性能反编译器”核心定位。
7. **强加密/加壳/运行时动态解密 VM 的“完全静态一键还原”承诺**：对静态不可证部分保持诚实边界比盲目启发式更有价值。
8. **单纯压缩 JSON 键名（如改 `[rva,text]` 仅省 6.57%）**：优先级远低于减少查询轮数、消除无效中间页、结构化语义标记与提高一次命中准确率。

---

## 十四、有可能形成 DFA 独特竞争优势的技术路线

IDA 与 Ghidra 是为“**人类在 GUI 中一次性全量分析几十 MB 文件并等待数十秒至数分钟**”而设计的架构；这恰恰留给了 DFA 五个对方在结构上极难追赶的护城河：

1. **亚 50 ms 按需冷开 + 剪枝 Braun SSA/MemorySSA 精确切片**：传统工具必须全程序建库；DFA 在 40 ms 内即可对任意未知 GB 级二进制的指定地址运行**带真实 `Bottom` 的已知位+区间+MemorySSA 精确数据流切片**，这是 Agent 并行快速探索海量二进制时的绝对杀手锏。
2. **AI 原生“可验证、零散文、分层”语义协议（JSON v2 + `source-map` + 实时 UIDF）**：不同于给人类看的伪 C 文本，DFA 可输出**机器精确的紧凑 IR/摘要 + 指令级 `source-map` + 显式证据/置信度标记 + 会话内实时注入约束（UIDF）并增量重算**——让 AI 自己形成“查询 → 假设 → 注入验证 → 反哺传播 → 落盘项目”的闭环分析流，彻底超越传统静态输出。
3. **跨平台统一 EH + CFF + VM 结构化语义摘要**：IDA/Hex-Rays 虽强于 MSVC EH 伪 C，但在 ELF/Rust 异常、混合平坦化与字节码 VM 解释器上仍让分析者陷入大量人工追踪。DFA 若能用**上下文敏感有限状态集抽象解释 + 一等 `EhGraph` + `vPC/vSP/Handler` 摘要**直出紧凑状态转移表，将形成跨场景的降维优势。
4. **“真值 + 边界诚实 + CF-GKAT 等价验证”的可信反编译**：AI 最怕反编译器**自信地胡说**（编造参数、漏掉异常破坏、误合流别名）。DFA 只要坚持“可证则给精确简化、不可证则给条件/原始证据与明确 `coverage` 边界”，并用离线 Z3 + CF-GKAT 持续验证转换健全性，即可在 AI 自动漏洞挖掘/审计任务中建立远高于传统工具的**端到端任务成功率**。
5. **现代异构硬件原生协同（24 核 Diatom 式 SCC 并行 + RTX 5060 Ti 持久化 OpenCL）**：IDA/Ghidra 历史包袱极重，难以利用现代 24 核 CPU 与 16 GiB 显存做 GB 级并发搜索、批量模式匹配、全代码段平行解码与 SCC 并行摘要。DFA 若落实异步双缓冲 OpenCL + 持久化 `LiteralIndex` + RCU 快照 xref，将在大规模软件供应链审计、固件/多二进制批量分诊和超大程序分析上建立数量级速度优势。

---

## 附录：关键文件与参考索引

- **工作区既有未提交修改**（保留未动）：`src/core/native_stack_calls.cpp`（+108 / -10 行，缺陷详见 §2.6）。
- **核心基准与历史数据**：`docs/benchmarks/win64-20261220/{manifest.json,summary.json,per_image.csv,supplement.json}`、`docs/benchmarks/win64-20261221/call-inputs.csv`、`docs/devlog/2026-12-20-native-module-comparison.md`、`docs/devlog/2026-12-20-roadmap-results.md`、`docs/devlog/2026-12-28-win64-call-flow.md`、`docs/devlog/2026-12-28-dispatch-call-edges.md`、`docs/devlog/2026-12-28-split-branches.md`、`docs/devlog/2026-12-28-nested-states.md`、`docs/devlog/2026-12-28-statement-sources.md`、`docs/devlog/2026-12-28-xref-first-query.md`。
- **外部既有研究笔记**（未重复展开）：`D:\小玩具\玩具开发\DFA-Research-fd20246\`、`DFA-参考构建与Ghidra分析-20261216.md`、`DFA-参考构建-{分支与边界,优化调度,变量与类型,实参与传播,比较链与共享尾部}-20261216.md`、`dfa-experience-report.md`、`DFA-PR审查-20261218.md`。
- **本地验证环境快照**：Intel Core Ultra 9 275HX (24C/24T) · 31.4 GiB RAM · Intel Graphics (64 CU, 16,763 MiB OpenCL 3.0 NEO) · NVIDIA GeForce RTX 5060 Ti (36 CU, 16,310 MiB OpenCL 3.0 CUDA) · 磁盘余量 D: 75.3 GiB / E: 260.1 GiB（C: 仅 19.7 GiB，避免占用）· Python 3.12 已装 `capstone`, `pefile`, `elftools`, `tiktoken`, `z3`, `lief`, `angr`。
