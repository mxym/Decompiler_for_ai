# DFA 专项深度实测评估报告（`c1681a7`）

> **日期**：2026-12-29 · **被测版本**：`dfa-win-x64-c1681a7\dfa.exe`（6,365,184 B，Release，`dfa 0.2.0`）  
> **配合文档**：[2026-12-29-full-audit-and-architecture-plan.md](./2026-12-29-full-audit-and-architecture-plan.md)（架构审计与阶段 B 蓝图） · [2026-12-29-empirical-evaluation-baseline.md](./2026-12-29-empirical-evaluation-baseline.md)（首轮基线与耦合指标）  
> **执行方式**：6 个独立评估子代理并行执行，**全程对仓库严格只读**，未修改 `src/`、`tests/`、`CMakeLists.txt`，原工作区 `src/core/native_stack_calls.cpp` 未提交改动保持原样。  
> **实验环境**：Intel Core Ultra 9 275HX (24C/24T) · 31.4 GiB RAM · NVIDIA GeForce RTX 5060 Ti (16,311 MiB VRAM, OpenCL 3.0 CUDA, 驱动 595.95) · `D:` NTFS / `E:` exFAT (Samsung T7) · 工具链 MSVC 19.50 (`14.50.35717`, BuildTools `vcvars64.bat`)、MinGW GCC 15.2、Rust 1.93.1、WSL Ubuntu-22.04 GCC 11.4 & Clang 14.0 · 对照工具 IDA 9.2 Pro、Ghidra 12.1 DEV。  
> **证据标记**：文中结论均来自本轮实测或直接核对源码；`[已证实]` 表示已复现或量化测得，`[源码确认]` 表示已在源码定位但未在真实样本端到端触发，`[不建议投入]` 表示实测 ROI 极低或受静态可证明边界限制。

---

## 一、关键认知修正（推翻/更新首轮假设）

| 先前假设 / 关注点 | 本轮专项实测硬证据 | 修正后结论 |
|---|---|---|
| 54 DLL `strict` 89.30% 微观，存在大量 `no_visible_call` (490) | 启用 `--source-map`（`mapped-edges`）后 `strict` 升至 **91.08%**（`no_visible_call` **490→11，−97.8%**），`stack`/`float`/`zero` 降至 0 | **评估口径必须开启 `--source-map`**；`strict` 剩余 `both_ref_ok` 由 1,670 降至 1,400 |
| `stack` `all_3_fail` 450（含 `under_arity` 353）可能藏有真漏参 | 扫描全部 353 条：`dead_param_neither_passed_nor_read` = **307 (87.0%)**，`both_read_and_write_all_slots_real_miss` = **0 (0.0%)** | 属于编译期消除死尾 DWARF 参数；**不得**靠猜测补参数抬分 |
| DWARF5 多 CU `.debug_info > 4 MiB` 会丢调试信息 | GCC **5.062 MiB**（76 CU）与无 `.debug_aranges` 的 Clang **4.034 MiB**（76 CU）均经 `index_roots()` **正常恢复** | **真正首个静默丢弃悬崖是单 CU `max_dies = 131,072`**（`native_debug.cpp:18,301`），在 **2.11 MiB** 即静默丢光全部 DWARF |
| 未提交 `native_stack_calls.cpp` 针对 `XCHG`/`MULX`/leaf 暂存提分 | 2,148 条 `both_ref_ok` 中 `xchg_before` = **0 (0.0%)**、`muldiv_before` = **8 (0.37%)**；`EXPORT_preleaf_arg` 在 `c1681a7` **已通过**；未提交 diff 反而引入 `XCHG reg, mem` 健全性缺陷与 `leaves[32]` 乱序依赖 | **拒绝原样合入**；优先修复 `zero` 调用、调用方跨分支/调用保留与 `noreturn` 错误路径 |
| 真实 Win64 DLL 上 `--handlers` 召回率仅 69%–80% | 初测未翻页；按 `continue --native-skip=` / `--native-limit=4096` 完整翻页后，4 份 DLL 140 个函数 **854/854 (100.0%)** LP 命中、0 多余 | `--handlers` 默认 12 行分页易被低估，真正缺口在 Rust FH3、`MT` 静态 CRT、GCC `-O2` 冷热 `--calls` 摘要与 ELF64 LSDA |
| RTX 5060 Ti 在大文件或多关键词下会出现 GPU 加速拐点 | 64 MiB–2 GiB × 1–32 词范围内 **无盈亏平衡点**（`--gpu=on` 全慢 1.62×–7.08×）；**`--gpu=auto` 在 256 MiB 反而慢 2.17×–2.29×** | `auto` 在独显上存在严重负收益（拉起并取消 OpenCL 初始化，0 次 GPU 调用） |
| `origin` 128 指令链会静默截断 | 第 128 条存在 **off-by-one**（仍保留 `mov rax, rcx` 却清零 `reaches_entry`），但**有**输出 `; earlier source unresolved` | 非完全静默，需修复边界判断 |
| `.rdata` 单字节重叠削掉跳表（首轮未复现） | 本轮以合法只读 `.rdata` 12-case 跳表复现（运行校验和 `00002F87` 相同）：DFA **12/12→0/12**，Ghidra 12.1 报警但仍 **12/12** | `[已证实]`：`native_flow.cpp:419` 触发全函数放弃跳表 |

---

## 二、六大专项实测结果汇总

### 2.1 异常处理与特殊控制流（`E:\dfa-eval-20261229\deep\eh\`）

| 测试套件 | 配置 / 矩阵 | 真值 | DFA `c1681a7` 结果 | 判定 |
|---|---|---:|---:|---|
| MSVC FH4 `/MD` | `{EHs,EHa} × {O1,O2} × MD`（4 DLL） | 19 catch，8/15 cleanup | **19/19** catch，**8/8** / **15/15** cleanup，`calls` 100% | PASS |
| MSVC FH3 `/MD` & `/MT` | `{EHs,EHa} × {O1,O2} × {MD,MT}`（8 DLL） | 19 catch，8/15 cleanup | **19/19** catch，**8/8** / **15/15** cleanup（`/MT` 标 `(layout only)`） | PASS |
| MSVC FH4 `/MT` (`EHs`) | `{O1,O2} × MT`（2 DLL） | 19 catch，8 cleanup | **18/19** catch，**6/8** cleanup；`eh_shared_cleanup`、`eh_eha_async_fault` 未解；静态 `_CxxThrowException` 未标 `noreturn` | **BUG (P0)** |
| MSVC FH4 `/MT` (`EHa`) | `{O1,O2} × MT`（2 DLL） | 19 catch，15 cleanup | **19/19** catch，**13/15** cleanup；`eh_shared_cleanup` 未解 | **BUG (P0)** |
| MSVC SEH `/MD` | `{O1,O2} × MD`（2 DLL） | 8 scopes | **8/8** scopes、filter 与 except funclet 全部反汇编关联 | PASS |
| MSVC SEH `/MT` | `{O1,O2} × MT`（2 DLL） | 8 scopes | **6/8** scopes；单常量过滤 `seh_except_const`、`seh_origin_soundness` 未解 | **BUG (P0)** |
| **Rust 1.93.1 `panic=unwind`** | `opt-level={2,s}`（2 DLL，FH3） | `o2`: 12 catch/7 unwind；`os`: 13/6 | **0/12、0/13** catch；**1/7、1/6** unwind | **BUG (P0)** |
| Rust 1.93.1 `panic=abort` | `opt-level=2` | 0 EH | **0/0**（正确报无语言处理器） | PASS |
| MinGW Win64 LSDA | `O2` dyn/static、`Os`、`noinl` | `lp=0xff, ttype=0x9b, cs=0x1` | **100%** LP 召回；`-O2` 冷热分离时 `--calls` 漏 EH 摘要 | PARTIAL |
| 真实 Win64 4 DLL | `yaml-cpp`/`msdf`/`benchmark-o1`/`clipper2`（140 函数完整翻页） | 854 LP | **854/854 (100.0%)**，0 多余，1 例退出扫描预算耗尽（`benchmark-o1 0x9344`）；`--calls` EH 页脚：`clipper2` **30/30**、`benchmark-o1` **36/38**、`yaml-cpp` **15/39**、`msdf` **12/33** | PARTIAL |
| **ELF64 `.eh_frame` LSDA** | GCC 11.4 & Clang 14.0（7 二进制，181 LSDA） | `lsda=0x1b, LPStart=0xff, ttype=0xff/0x9b, cs=0x1` | `--handlers` 报错；`--calls`/`--explain` 零 EH 信息 | **GAP (P1)** |
| `setjmp` / `longjmp` | MSVC、MinGW、ELF GCC/Clang | 二次返回 + `noreturn` | 源码零 `setjmp`/`longjmp` 符号；非 MSVC `longjmp` 报 `extent ends at fall-through` | GAP (P2) |
| C++20 协程 | MSVC、MinGW、ELF GCC/Clang | ramp / resume / destroy | MSVC ramp & `$_ResumeCoro$1` FH4 PASS（resume 标 `interrupt transfer`）；`$_DestroyCoro$2` 无 unwind；ELF 无 LSDA | PARTIAL |
| 异常/SJLJ 跨路径数据流 | `--origin`/`--guards`（FH4/SEH/LSDA/SJLJ） | 不得跨异常传播伪常量 | **0 错误常量**；均保守返回异常入口说明或 `stack value unresolved` | PASS |

**核心已证实根因**：
- **Rust MSVC `panic=unwind` 全军覆没**：Rust 在 `TypeDescriptor+16` 写入 `"rust_panic\0"`（**无前导 `'.'`**），[native_exception.cpp:241](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/native_exception.cpp#L241) 的 `require(bytes.size()>17 && bytes[16]=='.');` 抛 `InvalidMetadata{}` 并丢弃整个 FH3 表（连同兄弟 `catch (...)` 与 unwind cleanup）。
- **MSVC `/MT` 静态 CRT 缺对等佐证**：[native_exception.cpp:714](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/native_exception.cpp#L714)（SEH `require(named || filtered || n>1);`）、[:952](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/native_exception.cpp#L952)（FH4 `require(named || (tb && ipmap && !(flags&2)));`）与 [:1044](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/native_exception.cpp#L1044) 未像 GNU `same_gnu_layout()`（[:1882](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/native_exception.cpp#L1882)）那样借同 handler RVA 的已验证兄弟函数做佐证。此外静态 `_CxxThrowException`（`RaiseException` `dwExceptionFlags=1` / `0xE06D7363`）未被标 `noreturn`，导致 `eh_throw_direct` 退化为 `goto ... int3; partial: interrupt transfer` 并丢失 `"direct_boom"`。

---

### 2.2 ABI 与调用恢复（`E:\dfa-eval-20261229\deep\abi\`）

#### A. 54 DLL `edges` → `mapped-edges`（`--source-map`）与 `both_ref_ok` 归因

| 指标 | n | `edges` 正确 | `mapped-edges` 正确 | `nvc` 变化 | `both_ref_ok`（修后仍败） | `caller_mixed`（调用方侧） | `callee_always`（被调侧） | `mixed_non_ok` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `strict` | 25,163 | 22,470 (89.30%) | **22,918 (91.08%)** | 490→**11** | 1,670 → **1,400** | **567 (40.5%)** | 607 (43.4%) | 226 (16.1%) |
| `stack` | 5,360 | 4,359 (81.32%) | **4,418 (82.43%)** | 62→**0** | 496 → **441** | **163 (37.0%)** | 204 (46.3%) | 74 (16.8%) |
| `float` | 1,323 | 1,101 (83.22%) | **1,111 (83.98%)** | 10→**0** | 123 → **114** | 27 (23.7%) | 38 (33.3%) | 49 (43.0%) |
| `zero` | 1,039 | 683 (65.74%) | **684 (65.83%)** | 5→**0** | 194 → **193** | 49 (25.4%) | **123 (63.7%)** | 21 (10.9%) |

- 全量 `mapped-edges` 失败中调用方侧占比：`strict` 892/2,245 (**39.7%**)、`stack` 220/942 (23.4%)、`float` 72/212 (34.0%)、`zero` 102/355 (28.7%)。
- 典型高频根因：
  - **紧邻调用方参数丢失**：`clang-quickjs::JS_IteratorNext`（37 次，刚设完 `rcx`/`r9` 即在闭合调用中丢弃）；`gcc-quickjs::JS_ToStringInternal`（24 次，跨守卫 `jbe` 丢 `rdx`）。
  - **`noreturn`/错误慢路径未闭合**：`qhull::qh_errexit2`（32 次 snapshot）、`lua::loadByte` (15) + `loadVarint` (15)（均因调用错误路径 `0x29700` 退化为 `raw_transfer`）。
  - **极简纯叶子 & 仅 IAT 的 `zero` 函数失败**：41 个 ≤6 指令纯叶子失败——`gcc-openjpeg::opj_has_thread_support`（`mov eax, 1; ret`）退化为裸 `call +0x52ab0`，`gcc-jansson::json_true`（`lea rax,[rip+...]; ret`）退化为 snapshot；`zero` `both_ref_ok` (193) 中 91 个含真间接调用（47.2%）、**32 个纯叶子 (16.6%)**、**21 个仅含 IAT 调用 (10.9%)**、36 个仅直调。
  - **重复压栈源降级**：`sndfile-o1::set_ag_params`（12 次，7 参全识别但降为 `physical_evidence`）。
- **`stack` `all_3_fail` (`under_arity`, n=353)**：死尾参数（调用/被调均不读写）**307 (87.0%)**、尾跳转发 25 (7.1%)、被调 >8 KB 17 (4.8%)、调用传参被调未用 4 (1.1%)、**双方均读写的真漏判 0 (0.0%)**。

#### B. SysV AMD64 地面真值三方基准（ELF64 stripped，4 构建 / 194 调用点）

| 工具 | 严格匹配（闭合且槽位一致） | `gcc-O2` (50) | `gcc-Os` (46) | `clang-O2` (49) | `clang-Os` (49) |
|---|---:|---:|---:|---:|---:|
| **DFA `c1681a7`** | **41/194 (21.1%)** | 9 (18.0%) | 10 (21.7%) | 11 (22.4%) | 11 (22.4%) |
| **IDA 9.2 Pro** | **91/194 (46.9%)** | 23 (46.0%) | 18 (39.1%) | 25 (51.0%) | 25 (51.0%) |
| **Ghidra 12.1 DEV** | **94/194 (48.5%)** | 21 (42.0%) | 15 (32.6%) | 29 (59.2%) | 29 (59.2%) |

- **显著优势**：`int_reg` (1..6) 上 DFA **23/24 (95.8%)**，远超 IDA 5/24 (20.8%) 与 Ghidra 4/24 (16.7%)（GCC 将 `rdi..r9` 跨调用外提时两参考工具误归属）。
- **主要断层**：`libc` PLT/GOT（`memset`/`memcpy`/`strlen`）**0/20**（IDA/Ghidra 均 20/20）、`int_stack` **0/16**、`flt_reg`/`flt_stack`/`mixed`/`mixed_stack` **0/56**、`zero` **0/10**、`sret` **0/8**、`varargs` **0/4**、`scc` 相互递归 **0/12**（Ghidra 12/12）、`tailcall` **4/8**。

#### C. 自定义调用约定、未提交 Diff 复核与查询顺序确定性

- **`__vectorcall` 静默截断漏洞（`msvc_o1/o2.dll :: vc_6xmm`）`[已证实]`**：被调函数实际读取 `xmm0..xmm5`（6 参），DFA 却静默闭合为 4 参数 `sub_1370(xmm0.f32,xmm1.f32,xmm2.f32,xmm3.f32)`（丢 `xmm4`/`xmm5`）。`vc_hva`、`vc_mixed`、`ltcg_custom_flt` 与 PE 内 `sysv_abi` 均退化为裸 `call`。
- **未提交 `src/core/native_stack_calls.cpp` (+108/−10) 复核 `[已证实]`**：
  - `XCHG reg, mem`（[:940-955](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/native_stack_calls.cpp#L940-L955)）：提前返回跳过 `stack_access`/`locals.touch`/`escaped`，遗留过期栈槽字面量/新鲜度元数据并漏判栈逃逸；`XCHG r1, r2` 无条件传 `direct=true, full_result=true`（[:572-580](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/native_stack_calls.cpp#L572-L580) 清空 `original` 并伪造 `bits=fresh=64, written=width`；但 32 位字面量截断本身由 `:554` `truncate(*literal, width)` 保证安全）。
  - `leaves` 缓存（[:2038-2061](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/native_stack_calls.cpp#L2038-L2061)）：按调用点 PC 索引且 `if (leaves.size()>=32) return 0;` 硬截断（无淘汰、不计燃料），破坏查询顺序确定性。
  - `c1681a7` 基准在 `clang-quickjs`/`imgui`/`lua` 上执行 **5 顺序 × 4,190 多模式查询 + 2,030 全量正反扫**，**语义差异 = 0 / 6,220**（得益于 `NestedInputs`/`ReadCache` 命中仍扣原成本）。

---

### 2.3 CFG、跳表、结构化、CFF 与教学型 VM（`E:\dfa-eval-20261229\deep\cfg_vm\`）

全部 4 套套件在 5 条工具链（MSVC `/O1` & `/O2`、MinGW GCC 15.2、ELF GCC 11.4、ELF Clang 14.0）均通过 **100% 黄金执行校验**；4 个不透明谓词经 Z3 4.13.0 验证对全部 32 位输入 `Not(P) == unsat`。

| 维度 | 关键实测数据 | 与 IDA 9.2 / Ghidra 12.1 对照及结论 |
|---|---|---|
| **VM switch 变体**（栈/寄存器/混合/CFF 包装） | `msvc_O2`/`gcc_win64`/`elf_gcc`/`elf_clang` 均 **100%** 闭合并 `unr=0`；`--fields` 精准列出 `vPC`/`vSP`/`code`/`len`/`halted`/`steps`/`max_steps`/`stack[]`；运行时字节码无虚假确定路径 | 与 IDA/Ghidra 持平；`--fields` 信息密度高 |
| **ELF PIE `computed-goto` & Clang `rel32` VM 表** | `elf_gcc` & `elf_clang` `vm_hybrid_computed_goto` **0/39（丢 ~84%–85% handler）**；`elf_clang` `vm_hybrid_rel32_table` **0/39（丢 ~80%）**；`gcc_win64` 可恢复部分（15+14） | IDA 9.2 亦为 0/0，**Ghidra 12.1 在同一份 Clang 二进制恢复 36/39 & 37/39** → 证明完全可静态恢复 |
| **VM/CFF + C++ EH 冷 throw 降级** | `vm_eh`、`cff_eh` 在 `msvc_O2`/`elf_gcc` 将 25-case 闭表降级为 `possible targets` + `unr=1`；`elf_gcc` `vm_eh` `--fields` 从 5/6 崩至 **2/6**；`elf_clang` Token 翻 **2.09×**（3,040→6,363） | IDA 9.2 在 `msvc_O2` 保持闭表 1/25 |
| **CFF 反平坦化 `1-CALL` 悬崖** | GCC `-O0`：`sd_reg_0call` 408t (`goto=0, loop=1`) → 加 1 条空调用后 `decompile` 爆至 **660t (+61.8%, `goto=13, loop=0`)**；栈状态 415t → **636t (+53.3%, `goto=12, loop=0`)** | 定位 [native_state_dispatch.cpp:58](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/native_state_dispatch.cpp#L58) `private_slots()` 拒绝任意 `ZYDIS_CATEGORY_CALL` |
| **不透明谓词（4 类）** | **0/4** 消除（死块 `0xBEEF`/`0xCAFE` 全留，`cff_opaque_arith` 膨胀最高 **3.15×**） | IDA 9.2 同样 **0/4**（需轻量化 SMT/奇偶域） |
| **`.rdata` 单字节冷重叠杀跳表 `[已证实]`** | `overlap_base` 12/12 闭表 → 补丁 `0x1755` 后 `overlap_true` **0/12（100% 抹除）**，`partial: unresolved indirect jump, overlapping instruction streams` | [native_flow.cpp:419](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/native_flow.cpp#L419)；**Ghidra 12.1 报警但保留 12/12**；IDA 未建出函数 |
| **全局 `!switches.empty()` 退化量化** | 同源加 1 个无关冷 switch：`loop`/`diamond`/`tail`/`stride`/`ssa` Token 暴涨 **1.65×–6.10×**（+260–387 tok，`goto` 增 8–14，`pair_loop_sw` `loop` 2→0） | IDA 9.2 `msvc_O2` 保持 `goto=0, loop=1`（仅 2.01×）；涉及 `native_scalar_ssa.cpp:3250` 等 9+ 文件 |
| **多入口不可约循环** | `irred_2entry`/`3entry` 在全部 5 工具链均 **`loop=0`**（3–9 `goto`） | IDA 与 Ghidra 均恢复 1–4 个循环（1–2 `goto`） |
| **ELF `.data.rel.ro` `R_X86_64_RELATIVE` 尾调表** | `adj_switch_fnptr` 报 `unresolved indirect jump`（`unr=1`） | Ghidra 12.1 在 `msvc_O2` 恢复 2/14 |
| **`sw_bucketed` MSVC `/O2` `[已证实新 Bug]`** | `imul eax,ecx,0x9E3779B1; shr eax,0x1C; mov eax,[r8+rax*4+0x1CF0]; add rax,r8; jmp rax`：**0/16**（`shr 28` 数学证明 `[0,15]`！） | Ghidra 亦失败；**IDA 9.2 恢复 16/16 (`goto=0`)** |
| **`LargeBodyPages` 翻页不一致** | 延迟稳定 ~25–31 ms（达 20k 指令）；`--from=ADDR` 一致，但 **`--native-skip=N` 严重漂移**（`large_8k_msvc_O2` skip=5000 时 `explain` 空 vs `decompile` 257 行；20k 时相差 2,588 B） | 需统一行坐标或引导 `--from=RVA` |
| **`rustc_driver` 3 处邻表切分（仍未修）** | `0x31643b4` (59 槽, tail 1/8 对齐 vs `base2` **8/8**)、`0x35b676d` (22 槽, 0/7 vs **7/7**)、`0x35b8a5d` (22 槽, 0/7 vs **7/7**) | 21/22 尾项在主表基址下不对齐指令起点，22/22 在同函数另一 `LEA` 的 `base2` 下对齐 |

---

### 2.4 数据流、SSA、类型/OOP/STL 与调试信息悬崖（`E:\dfa-eval-20261229\deep\dataflow_types\`）

- **规模与 Token 线性爆炸**：直线 50→2,000 指令与菱形 32→500 块延迟稳在 **21.8–30.5 ms**，但无摘要导致 Token 线性暴涨（直线 295→11,995t，GCC `sf_sl` 500 达 17,255t）；**520 活跃变量 (`live_vars_520`) 耗时仅 ~28 ms，单函数 Token 爆炸至 35,924–48,483t**。`scalar_flow` 对 `sl_ops` 30–2,000 与 `sf_sl` 10–500 均未激活（`ssa=False`）；`loop-in-if` 因守卫剥离为早退成功进入 `scalar_flow`（纯循环保持裸寄存器）。
- **`origin` 128 指令悬崖 off-by-one**：长度 127 时 `reaches_entry=true`；**长度 128 时保留 `mov rax, rcx` 却置 `reaches_entry=false`**（附 `; earlier source unresolved`）；129+ 截断丢弃 `mov rax, rcx`（`native_local.cpp:3881`）。
- **`stack_origin` 前驱预算悬崖**：GCC `-O0` switch 60/62/64/65/100 case 全部提前耗尽 `StackWork::primary=768 / edges=256`；极简 SEH 跳表在 58 前驱即停在单行 `mov rax, [rsp+0x10]`。
- **`Bottom` 矛盾未消除**：Win64 与 ELF64 均保留 `i32(arg1) < 5 && i32(arg1) >= 10` 及 `(arg1 & 3) == 0 && (u32(arg1) & 1) != 0` 分支，且 `--guards` 不标不可行。
- **魔数除/取模 32 题三方对照**：
  - GCC Win64：DFA **30/32**（仅漏 `sdiv64_neg7`/`smod64_neg7`；**在 `umod64_3` 胜 IDA 31/32，总分胜 Ghidra 25/32**）；
  - **MSVC `/O2`**：u64 **14/14**，但 **32 位 `umulwide(eax,ecx)`/`smulwide(eax,ecx)` 0/10 全漏**（s64 0/2）。
- **跨视图不一致性（代表项）**：
  1. `evex_zero_mask`：Win64 `--origin ret,rax` 可穿透 `vmovd`，ELF64 停在 `vmovd eax, xmm0`。
  2. `xmm_vpinsrd_cvttss2si`：ELF64 解析出 `entry edi`，Win64 报 `vector inputs unresolved`。
  3. `partial_reg_al_ax`：`decompile` 走 SSA 折叠，`explain` 回退原始汇编，`origin` 停在 `(partial register write)`；`ah/bh/ch/dh` 全视图退出 SSA。
  4. 魔数除 `udiv64_7`：`explain`/`decompile` 显 `/ 7`，`origin` 泄漏原始 `mul rcx (high product)`。
  5. `pdb_mi_dispatch --fields`：**无 PDB 时露出 `BaseB +0x10` vptr 偏移，加载 PDB 后反而静默丢失该行**。
  6. `explain=ADDR[*]` 在全部被测多态/回调点返回 `rc=3, no conditional mappings at this transfer`。
- **类型 / OOP / STL 恢复**：
  - 3 层嵌套结构与 `sret` 在有 PDB/DWARF5 时恢复字段名；多继承 thunk（`_ZThn16_` / `_ZTv0_n32_`）反编译清晰；PDB 下 `callback_via_ctor`/`setter` 追踪精准。
  - **位域 0% 恢复**：[native_pdb.cpp:746](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/native_pdb.cpp#L746) 解析 `LF_BITFIELD` 后于 `:965` 丢弃 `bit_size`/`bit_offset`；DWARF5 同样丢弃位域与枚举名。无自动 `.?AV`/`_ZTI`/`_ZTV` 类名注解。
  - **STL 无语义摘要**（`unordered_map` 2.5K–2.7K tok，`vector` 0.9K–1.8K tok）；仅 ELF GCC `std::function` 在 `--calls` 恢复双 lambda 目标。
- **调试信息悬崖**：
  - 多 CU `.debug_info > 4 MiB`（GCC **5.062 MiB**、无 `.debug_aranges` 的 Clang **4.034 MiB**）均正常恢复；
  - **单 CU `max_dies = 131,072`**（[native_debug.cpp:18](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/native_debug.cpp#L18), `:301`）在 `scu_30.so`（**2.111 MiB**, 203,355 DIE）、`single_cu_small.so` (2.939 MiB)、`single_cu_big.so` (4.870 MiB) **全部静默丢光 DWARF**；
  - `eh_rust_msvc.pdb`（1.14 MiB）有无 PDB 输出 **逐字节完全相同**（静默未生效）。

---

### 2.5 规模、Xref、并发、RTX 5060 Ti GPU、搜索与格式健壮性（`E:\dfa-eval-20261229\deep\scale_gpu\`）

- **RTX 5060 Ti GPU 盈亏平衡曲线**（CLI 冷搜，ms / RSS MiB，非周期混合熵）：

| 文件体积 | 词数 | CPU `--gpu=off` | GPU `--gpu=on` | `--gpu=auto` | `on / off` |
|---:|---:|---:|---:|---:|---:|
| 64 MiB | 1 / 4 / 16 / 32 | 38.8–42.1 / 10–14M | 259.6–281.0 / 196M | 37.4–43.2 / 10–14M | **6.17×–7.08× 慢** |
| 256 MiB | 1 / 4 / 16 / 32 | 74.3–82.5 / 11–12M | 298.1–311.5 / 194M | **161.6–170.6 / 89M** | 3.78×–4.08× 慢（`auto` **2.2× 慢**） |
| 1024 MiB | 1 / 4 / 16 / 32 | 216.6–233.1 / 11–12M | 437.5–481.8 / 194M | 254.9–299.1 / 185–192M | 1.93×–2.10× 慢 |
| 2048 MiB | 1 / 4 / 16 / 32 | 419.5–483.9 / 11–12M | 701.2–796.9 / 194M | 479.7–521.8 / 194M | 1.62×–1.68× 慢 |

  - OpenCL 纯冷初始化/JIT **232–262 ms**，**+183 MiB RSS / +115 MiB VRAM / +336.5 MiB peak pagefile**；即使去掉冷启，1 GiB→2 GiB 边际吞吐仍为 **CPU 4.0–5.2 GiB/s vs GPU 2.8–4.1 GiB/s**（每 2 MiB 切片仅同步上传 256 KiB 或 1.25 MiB，且 CPU 线程被上限锁在 8）。`LiteralIndex` 暖会话 q1..q5 均 <3 ms；GPU 4096 溢出回退 CPU 结果正确（5,000/5,000 与 6,000/6,000）。
- **密集 PE64（64/128 MiB）与 NTFS vs exFAT**：
  - 128 MiB（104,857 函数 / 38.8M 指令 / 5.66M refs）：冷 xref **483.7 ms** (NTFS) / 552.1 ms (exFAT)；热 xref **24.2 ms / 8.0 MiB** (NTFS) vs **128.9 ms / 136.8 MiB (5.3× 慢、17× RSS)** (exFAT，每次全文件 SHA-256)。
  - **3 项未注册测试**：NTFS 上 **3/3 全通过**（`large_code` 10.77 s、`oversize` 2.83 s / 96M refs 复用 0.209 ms、`runs` 57.16 s / 12 道门禁全过）；exFAT 上因 >256 MiB 禁用 `.qix`（含 `--search-index` 也不落盘），前两项均失败。
- **真实 Rust 工具链 & 并发/内存**：
  - `rustc_driver` (172.6 MiB)：冷 xref **7,454.5 ms** / 热 **25.2 ms**，**未解 calls=51,923 / jumps=14,636**；`cargo.exe`：17,262 / 2,852；`rustdoc.exe`：1,353 / 895；`std-*.dll`：513 / 98。
  - 后台 `xref &` 时前台 `explain` 3.26 ms，而 `explain caller:` 6.80 s、`xref` 7.88 s（阻塞于 `access` 锁）；`external_entries` `try_to_lock` 静默返回空已在源码确认（`native_refs.cpp:1113`）。
  - **1,000 次循环查询 RSS**（`rustc_driver`）：q=100 195.97 MiB → q=1000 204.13 MiB（**+8.16 MiB RSS / +5.12 MiB Private**，无失控泄漏）。
- **搜索与格式健壮性**：
  - 对抗性 64 MiB `'a'` 串 + 尾 `'a'`：Horspool **255B 195.3 ms → 257B 371.8 ms（1.90× 悬崖）**；随机 256 MiB 无悬崖。
  - **编码缺陷**：UTF-16BE 中文 0 命中、ASCII 在 `+1B` 伪命中为 `utf16le`；UTF-32LE/GBK/Shift-JIS 0 命中；**非 ASCII `--search-ignore-case` 100% 漏判**。
  - `xref str:` 仅 PE64 `.rdata` `DIR64` 命中；可写 `.data` `DIR64`、`.rdata` RVA32、ELF64 `.rodata` 指针表均为空，PE32 `HIGHLOW` 报 `rc=3`。
  - **畸形/边界格式**：**Minidump 1B `Memory64List` + 完整 `MemoryList`** → [minidump.cpp:211-212](file:///D:/小玩具/玩具开发/Decompiler_for_ai/src/core/minidump.cpp#L211-L212) 屏蔽完整 `MemoryList`（仅截得 1B）；**PE 双 `RSDS`** → `pe_layout.cpp:119` 静默丢弃全部 PDB 路径；fat Mach-O、重叠 `vsize` Mach-O、ELF `ET_REL`/BE/ARM64 均优雅 `rc=3`（原始 `--search` 仍可用）；**>4 GiB `raw_offset` PE64** 全部 `rc=0` PASS。

---

### 2.6 AI 使用体验、CLI/JSON 契约与 `source-map`（`E:\dfa-eval-20261229\deep\ai_ux\`）

- **165 项 CLI 用例与 15 种输出模式漂移**：`--ghidra`（`--help` 漏、会话拒）、`--max-depth`（`--help`/`CLI.md` 均漏）、`--calls=direct:`（`--help` 漏）、`--native-limit=all`（会话拒）、`--source-map`（仅启动可设，会话不可切换）；PE `machine:"x64"` vs ELF `"x86-64"`；`--header-first --json` 输出双段未包裹 NDJSON；**`--json-errors` 在 `--session`/`--session-compact`/`--asm=-`/`--xref=-` 全部被忽略（`rc=0` 走 stdout）**；`--report-lang=zh` 仅覆盖 `--header`/`--search` 文本；`search  MARKER` 双空格静默 0 命中、`search   ` 反匹配大量 `"  "`；`xref 0x2090&` / `xref @1 6&` 报错；`>65536 B` 会话行报错后下一行干净恢复；`--search`/`search-in` 在 standalone/session/compact 三套 schema 互相丢字段（compact 丢 `at`/`rva`/`va`/`section`/`context`）。
- **`source-map`（8 二进制 / 145 函数 / 435 渲染 / 34,525 子行）**：`len_mismatch=0`、`unsorted_or_dup=0`；**14,670/14,670 (100.00%) RVA 对齐 Capstone 指令边界**；完整函数 CALL/Jcc/store 覆盖率 **100.0%**；空 `src[i]` 占 11.13%（`explain`）/ 13.00%（`decompile`），主要为多行注释尾行。硬上限 `65535` / `512` / `depth>=16` **无截断标记**（实测最大 11 RVA/子行）。`o200k_base` Token 额外开销：**`explain` +39.17%（compact +40.12%），`decompile` +31.91%，`call:` +19.64%**。
- **会话状态泄漏（4 项已现场复现 + 1 项源码确认）**：
  1. `reader_entries` 单调累积（`cli_output.hpp:336` 未清理，`[源码确认]`，未在样本触发）。
  2. `direct_call_owner` / `direct_ref_target` 静默丢失：`explain @50`（`0xdece`）加 LIMIT 变 `0xcf32`，中间插空行/异步 `xref &` 变 `0x100a4`。
  3. `search → explain @1` vs `asm @1` 错位（`lua.dll` `0xc85c`：`asm` 对齐 `0xc85a`，`explain` 跳回函数入口 `0xc750`）。
  4. `prior_scope` 跨异步 `xref &` / 同步 `xref` / `wait` 串扰。
  5. **8 页十进制 RVA 歧义环淘汰**：`clang-quickjs` `explain 0x2e60 1` 返回十进制 `11872`；插 0/1/4/7 次查询拦截，**插 8/9 次后静默误解为 `0x11872` → 打开错误函数 `0x11170`**（非 compact 仅 1 次即失守）。
- **1,000 查询 compact 对比（`o200k_base`）**：106,376 → 92,080 (**−13.44%**)，其中 `xref` −51.66%、`search` −48.59%，但 **`function-asm` 倒退 −0.32%**（`"scope_ref":"prev"` 5 tok > `"scope":"assembly"` 4 tok）。
- **9 任务零先验 AI 端到端评估**：**82 轮 / 9,751 线损 Token / 8 次出错轮**。最大摩擦：缺 `functions`/`exports`/`symbols`/`switches` 发现命令（T1/T2/T4/T6）、T8 重复 90 字符修饰符号占 22% Token、`handlers` 不自动对齐函数内 RVA（T9）且缺 ELF 支持（T6）、compact 丢字段与十进制 RVA 回传错（T1/T2/T3）。

---

## 三、整合后的优化与修复优先级（交独立优化任务执行）

### P0 — 正确性 / 崩溃性盲区 / 高杠杆通用收益

1. **Rust MSVC `panic=unwind` 解除 `'.'` 硬断言**：放宽 `native_exception.cpp:241` 的 `type_name()`，允许非 `.` 前缀可打印 ASCII（如 `"rust_panic"`），未知描述符降级为 `"type +0x..."` 而非抛 `InvalidMetadata` 废掉整张 FH3 表。`[已证实]`
2. **MSVC `/MT` 静态 CRT FH4/SEH 对等佐证 + 静态 `_CxxThrowException` `noreturn`**：镜像 `same_gnu_layout()` 校验同 handler 兄弟记录（解 `native_exception.cpp:714,952,1044`）；识别非可续 `RaiseException(flags&1 / 0xE06D7363)` 为 `noreturn`。`[已证实]`
3. **修复 `zero` 调用闭合（Win64 + SysV）与 `noreturn` 错误慢路径**：纯叶子（`mov eax,1; ret`）+ 仅 IAT 辅助函数（覆盖 193 条 `zero` `both_ref_ok` 中 ~73+ 条，及 SysV `0/10`）+ `qh_errexit2`/`loadByte`/`loadVarint` 错误路径闭合（单两 DLL 即 60+ 条 `strict`）。`[已证实]`
4. **修复 `__vectorcall` 静默截断 (`vc_6xmm`)**：被调函数读 `xmm4`/`xmm5` 时严禁静默闭合为 4 参数 Win64 调用。`[已证实]`
5. **修复 `native_debug.cpp` 单 CU `max_dies=131,072` 静默丢弃与位域丢失**：扩容/流式化或显式诊断（同步排查 `eh_rust_msvc.pdb` 静默未生效）；打通 `native_pdb.cpp:746→965` 的 `LF_BITFIELD` 与 DWARF5 位域输出。`[已证实]`
6. **修复会话十进制 RVA 错解与状态泄漏**：JSON v2 统一 `"at":"0x..."` 十六进制主地址并淘汰裸十进制输入；用显式句柄（`@call:N`/`@ref:N`/`@sym:N`）替换 `direct_call_owner`/`direct_ref_target`/`prior_scope`/`reader_entries`；`search → explain @1` 对齐指令起点；`handlers` 对齐函数内 RVA。`[已证实]`
7. **拒绝原样合入未提交 `native_stack_calls.cpp` diff**：修复 `XCHG reg, mem` 绕过 `stack_access`/`locals.touch`/`escaped` 与 `XCHG r1, r2` 伪造 freshness；移除破坏确定性的 `leaves[32]` 硬上限（改为计费缓存且按 callee RVA 索引）。`[已证实]`

### P1 — 架构级杠杆与跨平台追平

8. **调用方跨分支/调用状态保留（占 `strict` 全部失败 39.7%、`both_ref_ok` 40.5%）**：攻克 `JS_IteratorNext`/`JS_ToStringInternal`/重复压栈 `physical_evidence` 等调用方状态丢失。`[已证实]`
9. **局部化 `native_flow.cpp:419` 重叠回退与 `!switches.empty()` 全局放弃（62 处/20 文件）**：保护已闭合 `.rdata` 跳表免被单字节冷重叠清零；将 `native_scalar_ssa`/`frame`/`return`/`rejoin`/`stride` 从全函数放弃改为区域级闭环（消 1.65×–6.10× Token 膨胀与丢循环）。`[已证实]`
10. **跳表与 ELF64 核心补齐**：
    - MSVC `sw_bucketed`（`shr eax, k` 上界传播进 `ImageBase+idx*4+disp` matching）；
    - `rustc_driver` 邻表切分（遇同函数另一 `LEA` 基址或对齐骤降即停，修 21/22 尾项错位）；
    - C++ EH 冷 throw 路径勿把闭表降级为 `possible targets`（修 `vm_eh`/`cff_eh`）；
    - **ELF64 `.eh_frame` LSDA 解析**（接入 `handlers`/`calls`/`explain`）；
    - **ELF64 `computed-goto` / Clang `rel32` / `.data.rel.ro` `R_X86_64_RELATIVE` 跳表**（补 0/39 断崖）；
    - **SysV AMD64 对等**（先补 PLT/GOT `libc` 签名 0/20→20/20，再补栈参/XMM 独立计数/SCC 相互递归/尾调）。`[已证实]`
11. **单一 `CommandRegistry` + JSON v2 错误信封 + `functions`/`exports`/`symbols`/`switches` 发现命令**：消除全部 CLI/`--help`/`docs/CLI.md`/Session 漂移，统一 `--json-errors`，解决零先验 AI 首轮探索痛点。`[已证实]`
12. **修 `--gpu=auto` 独显负收益与 `exFAT` 缓存退化**：在 <2 GiB 或冷 JIT 成本未回收时禁用 `auto` 拉起 OpenCL（消除 256 MiB 2.2× 退化与 +180 MiB RSS）；改善非 USN 卷缓存策略（消除 3.2–5.3×/9–17× 退化及 >256 MiB 零缓存）；修 `CacheLock` 丢写与 `xref &` EOF 阻塞退出。`[已证实]`
13. **魔数除 MSVC 32 位与 s64、跨视图一致性与 `Bottom` 矛盾消除**：补 32 位 `umulwide`/`smulwide` 与 `sdiv64/smod64_neg7`；对齐 ELF/Win64 `evex_zero_mask`、`vpinsrd`、`partial_reg_al/ax`、`origin` 128 off-by-one 与 PDB `BaseB +0x10` 回归；消除 `Facts::empty()` / 已知位矛盾分支。`[已证实]`

### P2 — 体验、结构化与规模打磨

14. **不可约多入口循环节点切分**、`private_slots()` 放行不逃逸 `CALL`（消 `1-CALL` +53%–62% 悬崖）、`setjmp`/`longjmp` 标注与 `noreturn`、`HandlerExits` 预算扩容、`--calls` 覆盖 GCC `-O2` 冷热分离 EH。
15. **畸形格式与搜索细节**：Minidump 合并 `Memory64List` + `MemoryList`（`minidump.cpp:211-212`）；PE 多 `RSDS` 容错（`pe_layout.cpp:119`）；修复 UTF-16BE→UTF-16LE +1B 伪命中、非 ASCII 忽略大小写、>256B Horspool 1.90× 悬崖；`xref str:` 拓展到可写表/RVA32/ELF64 指针表。
16. **Token 压缩与 `source-map` delta 编码**：大函数/`live_vars_520`/STL 容器（`vector`/`string`/`shared_ptr`/RB-tree/hash）语义摘要；`source-map` 紧凑编码 + `src_truncated` 标记 + 会话按查询开关；修复 `function-asm` `"scope_ref":"prev"` −0.32% 倒退与 `LargeBodyPages` `--native-skip` 坐标漂移。
17. **APX `JMPABS` 非法保留位检查**（`native_apx.cpp:534`）与 **`external_entries` `try_to_lock` 显式状态回报**（`native_refs.cpp:1113`）。

### 暂不建议优先投入 `[不建议投入]`

- `XCHG`/`MULX` 类边角前传启发式（真实 `both_ref_ok` 占比 0.0% / 0.37%）。
- 仅针对 926 个 1–2 行极简桩强转伪代码（保留汇编 Token 最优）。
- 通用不透明谓词 / MBA 的无界启发式规则（无轻量化 SMT 难以通用；保持保守优于误删）。
- 对 <2 GiB 单次搜索继续微调现有同步 OpenCL kernel（先解决异步双缓冲大块上传与 CPU 线程解锁 8 上限问题，或将 GPU 留给真正可批量并行的分析任务）。

---

## 四、给阶段 C 统一验收的基准口径

1. **Win64 调用基准**：统一以 `mapped-edges`（`--source-map`）为主口径，并单独列示 307 条死尾 DWARF 参数；不得靠放松匹配或猜测补参提分。
2. **回退率**：改用非平凡 `>=3` 行 `assembly_only`（基线 **215 / 22,744 = 0.95%**，目标 `< 50` / `< 0.22%`）。
3. **EH 校验**：`--handlers` 必须完整翻页至 EOF，单独统计 `/MD` vs `/MT`、Rust `panic=unwind`、GCC `-O2` 冷热 `--calls` 摘要与 ELF64 LSDA。
4. **跨平台/复杂套件**：直接复用 `E:\dfa-eval-20261229\deep\{eh,abi,cfg_vm,dataflow_types,scale_gpu,ai_ux}\` 中的生成脚本与黄金校验程序做前后对拍，同时在 `D:` (NTFS) 与 `E:` (exFAT) 跑通 3 项未注册 xref 测试。
5. **确定性与契约**：保持 5 顺序多模式乱序 **0 语义差异**；补齐 `CommandRegistry` 一致性、`--json-errors` 全模式与零先验 AI 端到端轮次/Token 回归。

---

## 五、资产与清理核验

| 目录 | 保留内容 | 体积 |
|---|---|---:|
| `E:\dfa-eval-20261229\deep\eh\` | MSVC FH3/FH4/SEH、Rust、MinGW/ELF LSDA、SJLJ、协程脚本与 JSON | 13.72 MiB |
| `E:\dfa-eval-20261229\deep\cfg_vm\` | 5 工具链 VM/CFF/CFG/重叠/大函数套件、黄金校验与三方 JSON | 7.62 MiB |
| `E:\dfa-eval-20261229\deep\ai_ux\` | 165 CLI 用例、`source-map`、会话泄漏、9 任务 AI 评分与 `REPORT.md` | 5.46 MiB |
| `E:\dfa-eval-20261229\deep\abi\` | `both_ref_ok` 归因、SysV 三方基准、CC 探针与确定性 JSON | 3.74 MiB |
| `E:\dfa-eval-20261229\deep\dataflow_types\` | SSA 悬崖、32 题魔数除、OOP/STL、DWARF/PDB 悬崖脚本与 JSON | 1.09 MiB |
| `E:\dfa-eval-20261229\deep\scale_gpu\` | GPU 曲线、NTFS/exFAT、未注册测试、RSS、编码与畸形格式 JSON | 0.19 MiB |

- `D:\dfa-eval-tmp-scale\` 已删除；`E:\dfa-eval-20261229\` 内 **0 个 >20 MiB 文件**；磁盘剩余 `D:` **75.36 GiB**、`E:` **259.96 GiB**、`C:` 19.50 GiB。
- 仓库 `git status --short` 仅含原有未提交的 `M src/core/native_stack_calls.cpp`（未改动）及 `docs/devlog/` 下的 3 份只读研究报告。
