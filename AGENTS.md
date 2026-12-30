# DFA 开发约定

DFA 面向 AI，优先保证结论有证据、首答快、输出短。默认路径须独立运行。

## 开工前

- 新增分析前，先用一句话写明复用哪个共享接口、补什么事实、供哪些查询使用、删掉哪段重复逻辑。小修写在工作说明里即可。
- 先复用现有构建目录、样本和测试套件。并行任务共用只读输入，每个构建目录同一时间只有一个写入者。不要按代理或轮次复制 `s-*`、`builds/*`、`trees/*`。
- 本机临时根目录仅用 `D:\dfa-tmp\` 和 `E:\dfa-tmp\`。按用途复用 `build/<工具链>-release`、`cache/`、`temp/`、`checks/`、`logs/`。将 `TEMP`、`TMP`、`TMPDIR`、`DFA_CACHE` 和编译器缓存指向对应子目录，禁止写到 C 盘。E 盘为 exFAT。

## 共享逻辑，按职责拆文件

| 职责 | 从 `src/core/` 的现有接口接入 | 新模块目录 |
|---|---|---|
| 控制流、跳表、异常边 | `FunctionCFG`、`CFGIncoming`，EH 解析结果接回同一张图 | `cfg/`、`eh/` |
| 指令语义、值和内存 | `MicroIR`、`BraunSSA`、`KnownFacts`、`MemorySSA` | `ir/` |
| 栈帧、调用、跨函数摘要 | `AbiDescriptor`、`AbiFrame`、`solve_abi`、`AbiSummaryCache` | `abi/` |
| 调试信息、搜索 | `native_debug`、`native_pdb` 与 `search_blocks`、`search_pattern` | `debug/`、`search/` |

- 禁止平行 CFG、SSA、栈或 ABI 分析器。不同视图读取同一份事实。迁移时同步删除或折叠旧实现，沿用共享数据结构。
- 新文件建议少于 1,500 行。按子职责拆分并接入 CMake，随改动渐进归目录，不做整树搬迁。禁止向 `native_function.cpp`、`native_local.cpp`、`native_call_inputs.cpp`、`native_callsite.cpp`、`native_stack_reads.cpp`、`native_stack_calls.cpp` 大段追加功能。
- 新增或调整分析预算、深度和阈值时，在所属模块的共享头中用具名常量或预算结构集中定义，注明单位、实测或算法依据和耗尽行为。复用 `AbiBudget` 等计费接口，禁止在调用点散写 `fuel=64`、`budget=256`、`max_hops=96` 等魔法数。

## 正确性与接口

- 每条新闭合规则同时交付正例和能推翻它的反例。按适用性覆盖部分写、单侧分支、未知回调或尾调、栈逃逸、冷异常入口及边界 +1。证据不足保留未知，禁止猜参数或按样本名、地址、符号打补丁。
- 条件结论的前提（如 `assumes local array bounds`）须与对应行一起输出。验证只取 `lines`、分页和截断后仍能看到前提，不能只写在 `scope`。
- 缓存以语义为键，区分镜像、入口、上下文、ABI 与影响结果的限额。正负命中均扣原始成本，余额不足不得复用。缓存须有淘汰策略，禁止不计费或只设硬上限。展开引用后五种查询顺序的语义和行输出差异都必须为零。
- CLI、会话、JSON 和错误码统一走 `src/cli_registry.hpp` 的 `CommandRegistry` 与共享协议。修改时同步核对 `--help=commands`、`docs/CLI.md` 和 `sys_infra_cli`。

## 验证与收口

- 小改跑定向回归、反例和受影响的轻量护栏。已有 MinGW Release 构建时，检查 CFG 和已知事实可运行 `ctest --test-dir D:\dfa-tmp\build\mingw-release -C Release -R '^(cfg_order_unit|d_flow_facts)$' --no-tests=error --output-on-failure`。
- 里程碑、公共层改动及发版前，冻结同一源码，用 MSVC 与 MinGW GCC 分别构建 Release，核实依赖跟踪。运行全量 CTest、54 DLL 映射调用、五序检查、D/E 两盘大型 xref（large_code、oversize、runs）及同口径耗时与峰值 RSS 对照。
- 用 `tools/native_call_benchmark/capture_mapped.py` 采集，按下方指纹核对 54 份 DLL、真值和入口，再用 `compare_mapped.py BASE NEW --lock --out DELTA` 逐键比较。输入不符先查原因，不自动更新基线。旧正例丢失按 ① 证据不足、② 共因真退化、③ 需大改 分账。保留原判和未测项。禁止放宽口径、删除失败项或用新增得分抵消旧正例丢失。
- 收口时清理过期构建、缓存和临时样本，保留复现所需证据。先核对绝对路径、联接和 Git 状态，工作树用 `git worktree remove` 注销。可丢弃目录避免建 junction，严禁沿联接清理目标。交接写明释放量和当前占用，受阻项按整目录列出路径和原因，分别标注是否含 junction、是否含 Git worktree。

在采集结果目录运行以下 Python 片段，核对阶段 D 的 54 DLL 输入指纹。

```python
import hashlib, json
from pathlib import Path
samples = json.loads(Path("mapped.json").read_bytes())["samples"]
rows = sorted((s["name"], s["binary"], s["truth"], s["entries"]) for s in samples)
expected = "01aee7c5d9419c064fb2ce22412cead7dc0611ed40f44539558659c47ca8884e"
actual = hashlib.sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()
if len(rows) != 54 or actual != expected:
    raise SystemExit(f"54 DLL input mismatch: {actual}")
```
