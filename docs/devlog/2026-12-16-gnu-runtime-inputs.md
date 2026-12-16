# Win64 GNU 分配、异常退出与调用实参

DFA 可以使用已验证的 `libstdc++-6.dll` 普通导入恢复全局 `operator new`、`operator new[]`、`operator delete`、`operator delete[]` 的输入位置。直接 IAT 调用和单条近跳板复用已有导入身份检查。延迟绑定、可写槽、可写代码、其它 DLL、寄存器间接目标和本地替换继续由各自的机器证据决定。

Itanium ABI 的普通非模板名省略返回类型。C++ 规定全局分配运算符返回 `void*`，释放运算符返回 `void`。四个运算符的编码与正常参数解析合用，可以检查首槽和同一 ABI 的所有后续槽。未识别的按值类型、浮点、变参或超出寄存器容量时保留原证据。即使已知道输入位置，仍按 ABI 处理易失寄存器和内存。分配运算符的声明没有提供此次调用的返回值，也没有把它标为无返回。[Itanium C++ ABI 运算符编码](https://itanium-cxx-abi.github.io/cxx-abi/abi.html#mangle.operator) [C++ 分配函数](https://eel.is/c++draft/basic.stc.dynamic.allocation) [C++ 释放函数](https://eel.is/c++draft/basic.stc.dynamic.deallocation) [GCC 15.2 库声明](https://github.com/gcc-mirror/gcc/blob/releases/gcc-15.2.0/libstdc%2B%2B-v3/libsupc%2B%2B/new#L115-L209) [GCC 14.2 库声明](https://github.com/gcc-mirror/gcc/blob/releases/gcc-14.2.0/libstdc%2B%2B-v3/libsupc%2B%2B/new#L120-L174) [Win64 参数位置](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention?view=msvc-170)

目标输入分析与普通流图复用同一组 GNU 异常辅助函数的完整导出名和声明。例如 `std::__throw_length_error(const char*)` 声明为 `noreturn`，实现抛出异常或终止。验证为普通只读导入之后，目标输入分析停止走该指令的正常后继。存在或无法排除局部异常处理时，异常侧的额外输入仍保持未知；实际清理入口继续可用 `handlers` 与 `function-asm` 检查。Ghidra 也先取得确切的外部函数身份，再处理原型限制、调用点覆盖和无返回属性。[GCC 15.2 异常声明](https://github.com/gcc-mirror/gcc/blob/releases/gcc-15.2.0/libstdc%2B%2B-v3/include/bits/functexcept.h#L58-L75) [GCC 15.2 实现](https://github.com/gcc-mirror/gcc/blob/releases/gcc-15.2.0/libstdc%2B%2B-v3/src/c%2B%2B11/functexcept.cc#L62-L79) [GCC 15.2 ABI 导出](https://github.com/gcc-mirror/gcc/blob/releases/gcc-15.2.0/libstdc%2B%2B-v3/config/abi/pre/gnu.ver#L717-L745) [GCC 14.2 实现](https://github.com/gcc-mirror/gcc/blob/releases/gcc-14.2.0/libstdc%2B%2B-v3/src/c%2B%2B11/functexcept.cc#L62-L79) [Win64 异常元数据](https://learn.microsoft.com/en-us/cpp/build/exception-handling-x64?view=msvc-170#struct-unwind_info) [Ghidra 去间接](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/coreaction.cc#L1190-L1209) [Ghidra 应用原型](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/fspec.cc#L5091-L5117)

完整参数表达用完函数内通用字面值额度后，仍可为已证实的物理输入补就近的真值。所有未确认的槽共享一次直线回查。每次最多查 12 条指令，每个函数额外最多查 96 条。回查只认足宽的立即写或自清零，遇到分支入口、调用、部分写、条件写或隐含写即停止相应的证明。调用点前的实际指令仍可直接查询。

## 对照

- 三个公开开发库在分配声明隔离对照中增加 7 个严格命中，实际去符号且机器码相同的版本增加 17 个。`XMLPrinter::Putc(char)` 的目标确实读 DL，新增调用中的 59 与 38 对应同宽实际值，原 `mov edx,imm32` 与调用地址仍可见。
- 在独立定向对照里，十个容器扩容目标的清理释放只能从各自真实的 GCC landing pad 进入。加入正确的正常退出判断后，恢复 24 处原有完整调用。另有两处共享字面值额度耗尽，保守补查在原调用地址恢复 `[in r8d=6]`，该函数其它完整表达保持一致。
- 手工构造的 PE 回归覆盖直接导入、跳板、符合 GCC LSDA 格式的清理入口、还可正常进入清理的分支、可写 IAT、错误模块、延迟绑定及无证间接调用。另一份手工夹具在 58 个完整调用后按页核对三处不同的近端值，原始指令可确认分支冲突、部分写和隐含 EDX 写。
