# Win64 参数保存在预留栈槽后的字段追踪

对照 [cbd66ec](https://github.com/mxym/Decompiler_for_ai/commit/cbd66ecdaa42698ec004850eb7b0549b78fca254)。GDB 里的 `fields 3bdb23` 原来返回空。这里的第二个参数保存在 `[rbp+40]`，等于入口时的 `[rsp+16]`。穿过调用和分支之后，`+0x3bdb6e` 仍在读取该对象的前八字节。现在显示 `arg2+0x0 read64`。

## 原因与改动

- 局部寄存器和栈槽的跟踪在调用和分支合流时会丢失对应关系。现在遇到未能解释的 64 位栈读取，按函数入口的栈顶统一换算 RBP 和 RSP。只记录直线入口实际保存的寄存器参数。预留了空间不代表有值。
- 每个已保存的指针占一位。各个前驱的有效位取交集，包括循环回边。部分覆盖使相应槽位无效，栈地址外传、无法排除的间接写入、动态栈和不完整路径会阻止后续推断。跨调用使用标准 Win64 ABI，检查传出参数区和对齐。
- 首轮验证时有 744 个函数找到了本地访问却少了下游访问。现在保留传参位置和真实读写地址。判断转交的子对象时只计算转交前的字段，返回后读取另一个对象不会删除原有证据。测试覆盖分页和重复查询。

## 怎么验证

```sh
python3 tests/test_native_fields.py ./build-linux/dfa
python3 tools/bench_native_win_fields.py generate out/win-fields
cd out/win-fields
x86_64-w64-mingw32-gcc -O0 -fno-omit-frame-pointer -fno-stack-protector -nostdlib -shared ledger.c adjust.c -Wl,-e,0 -o gcc.dll
python3 ../../tools/bench_native_win_fields.py check ../../build-linux/dfa gcc.dll
```

[对照工具](../../tools/bench_native_win_fields.py)只读取导出函数的静态结果。两个 C 文件分开编译并关闭 LTO。每个构建有 288 个函数，轮换前四个参数的位置，包含条件读取、写入、循环、调用后重新取值、由辅助函数换掉指针和返回两个对象之一等场景。按参数、固定偏移、读写方向、位宽四项匹配，读改写分两项。动态下标等其他格式另计。

本次用了 GCC 15.2 和 Clang 14 的 `-O0/-O1/-O2/-Os`，分别保留和省略帧指针。Clang 使用 `--target=x86_64-w64-windows-gnu -ffreestanding -fasynchronous-unwind-tables`，目标文件由 MinGW 链接。另用 MSVC 14.50 的 `/Od /O1 /O2` 分别编译，`/GS- /Zl`，链接选项为 `/nodefaultlib /dll /noentry`。

## 实测结果

- 19 个构建共 5,472 个函数。9,576 项预期中，固定偏移命中由 7,104 增至 7,424，两版都没有观察到意外的固定偏移。未命中仍有 2,152 项。另有 312 行以寄存器下标表示，未作为固定偏移计分。
- [Windows 样本](./2026-12-15-native-switch-preview.md)共 238,772 个函数。Windows x64 Release，普通会话，每个文件一个进程，执行 `fields RVA 4096`。12,069 个函数合计新增 27,259 项，未发现旧项消失。再区分本地与下游来源，仍未观察到丢失。9,367 个原本为空的函数有了结果，其中 9,291 个来自 GDB。此处统计输出覆盖变化，真实程序没有逐项源码标注。
- [ELF 跳表专项](./2026-12-15-native-pointer-switch.md)的 3,591 个函数字段集合无变化。Windows 45 项、Linux 44 项 CTest 全部通过。

## 还缺什么

更多转交路径使 361 个函数新增了 `partial: callee budget`。Clang 的私有局部槽、MSVC 的常量下标表达式还有漏报。辅助函数可以改写指针时，仍需要单独证明改写的目标和效果。
