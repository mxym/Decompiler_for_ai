# 精确查询 LLVM 与 GNU 的异常清理调用

基线 `4a8de44`。[上一批](2026-12-20-native-call-stored-values.md) 七项目发现 Clang 有 708 条带真值的直接调用查不到对应正文。本次把这批转为开发集。DFA 只读去掉调试信息的 PE，原始 DWARF 另存用于判分。所有样本仅作静态分析。

## 处理方式

- Win64 导入按完整 DLL 名和导出名识别。DLL 名忽略大小写，导出名区分大小写。将 [LLVM 的异常展开](https://github.com/llvm/llvm-project/blob/main/libunwind/src/UnwindLevel1.c#L466-L483)、[C++ 异常 ABI](https://github.com/llvm/llvm-project/blob/main/libcxxabi/src/cxa_exception.cpp#L256-L289) 和 [GCC 的终止入口](https://github.com/gcc-mirror/gcc/blob/master/libstdc%2B%2B-v3/libsupc%2B%2B/eh_call.cc#L31-L56) 接入控制流、调用输入和异常路径。保留 GNU 专属辅助函数的提供方限制。
- LSDA 记录数和实际要解码的指令数可能相差很大。只从到达的受保护调用激活入口，合并共享及嵌套清理。沿用元数据解析预算，明确请求单行时最多走 4096 条清理指令。普通正文、大函数重用相同的有序边界检查。大函数只保留按需生成的清理行，计入会话缓存。
- 来源查询用有内存上限的辅助入口图。对仅在已知路径证明范围的表保留局部来源和范围说明。对重叠、遍历中断、伪造提供方、区间互相冲突及无受保护调用的入口不放宽要求。
- 合成正反例涉及 80 个保护区间指向同一入口，普通、刚超过 4096 条指令及大范围入口，520 个独立入口汇聚，大小写、错 DLL、指令内部地址、冷暖顺序和无返回包装函数。

## 对照

Windows x64 Release，`--session-compact --gpu=off`。沿用 [直接调用真值工具](../../tools/native_call_benchmark/) 的筛选和独立 E8 目标核对。按 RVA 逐条执行 `explain call:rva:PC 1`。只统计 DWARF 能确定的直接调用，不能推及全部函数或间接调用。下表的恢复数每个物理点只计一次。

|样本|总点数|原漏答|现漏答|恢复|涉及调用者 / 目标|
|---|---:|---:|---:|---:|---:|
|原 41 份 GCC|40,492|0|0|0|0 / 0|
|七项目各两份|23,516|708|1|707|583 / 72|
|新增四项目各两份，首次对照|14,449|507|30|477|298 / 92|

1,184 个恢复点都标为 EH。逐个从 `xref call:rva:目标 4096` 对应行执行 `explain call:@行号 1`，均与直接请求同一行。随后 `origin rva:PC,rcx` 均有证据，`asm rva:PC 1` 都能核回原 CALL。收到一条 RCX 定义不证明它一定是形参。没有先前成功点转为失败。

- 七项目恢复分布为 SPIRV-Cross 684、WebM 19、poly2tri 4。原可答点的请求和响应总量由 1,691,012 到 1,692,430 个 o200k_base token。644 个从目标入手的严格任务，完整参数匹配 312 → 315，158,386 → 158,378 token。
- 四个新项目恢复分布为 Squirrel 280（Clang 277、GCC 3）、CSV 141、FlatBuffers 56。TinyGLTF 两份 C 构建的正文未变。原可答点总量由 1,013,066 到 1,011,746 token。新增集 307 个可评分的栈或 XMM 常量追问后仍为 286 个明确正确，寄存器常量 1,434 个仍为 1,379 个明确正确。新增调用覆盖没有直接换算为参数收益。
- 对原有缺口的构建交替次序各复跑两次，计时从写请求到收到整行。比较原可答点的会话 P95，七项目受影响构建 0.231–0.242 → 0.247–0.255 ms，新增集 0.254–0.256 → 0.253–0.254 ms。原来失败的请求换成有证据的行，七项目这部分 17,469 → 44,205 token，新增集 12,527 → 29,039 token。此次改进主要在少漏答。
- 剩余 31 处集中在三个有间接跳转的函数，分别是 SPIRV-Cross 1、FlatBuffers 28、Squirrel 2。另行检查正常路径跳转表。全量 CTest 56/56，评分工具 18/18。

## 新增项目的构建口径

沿用上一批 GCC 15.2 和 LLVM-MinGW Clang 23.1.8，`-g -gdwarf-5 -shared -Wl,--export-all-symbols`。建好后先固定两版本、真值脚本和目标文件摘要，再生成对照结果。以下源码在这次修复中首次评分。

|项目及固定版本|源文件与编译选项|
|---|---|
|[google/flatbuffers](https://github.com/google/flatbuffers/tree/0eece1ac88cc05b524632552654a9c007227f90b)|src 下 file_manager、file_name_manager、idl_parser、idl_gen_text、reflection、util，C++17，-O2|
|[albertodemichelis/squirrel](https://github.com/albertodemichelis/squirrel/tree/f9267f2f2a9afa1face89d8ea078c686331e30d1)|squirrel 和 sqstdlib 下全部 cpp，C++17，-D_SQ64，-Os|
|[vincentlaucsb/csv-parser](https://github.com/vincentlaucsb/csv-parser/tree/11e1cf30971b6f38cdefe9d156a8e5d0a21378d5)|include/internal 下递归的 cpp，C++20，-DNOMINMAX -DWIN32_LEAN_AND_MEAN，-O2|
|[syoyo/tinygltf](https://github.com/syoyo/tinygltf/tree/1a86212a13e5e863d7ce72f88c3dc2987351c492)|tiny_gltf_v3.c，gnu11，-O3|
