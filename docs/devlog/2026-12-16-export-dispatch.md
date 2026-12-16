# Win64 导出循环和比较链的两种处理

基线为 [613fe24](https://github.com/mxym/Decompiler_for_ai/commit/613fe24ce97324e04d57a413911502a3d27a22df)。用[同源样本生成器](../../tools/bench_native_win_fields.py)和[19 种编译组合](2026-12-16-win64-home-inputs.md)检查一个问题。同一个循环，在一部分构建中通过表分派，在另一部分构建中编译成一串条件。前者缺边会使分支里的字段不可见，后者通常已经有完整的边，主要问题是正文难读。

## 从入口到可达分支

Clang 14 的 Win64 O2 构建省略帧指针后，导出函数 `walk_a1_8` 没有对应的展开记录。表基址在循环外设置。基线到间接跳转处停止，`fields` 为空。直接按地址向后扫描还会漏掉位于跳转之前的最后一个目标。

现在从可执行导出开始，在只读且连续的代码范围内检查可达指令。窗口受后续入口、映射范围和现有预算限制，不登记为已证实的函数长度。先提出表基址，加入候选表项后再沿各分支验证。若中途改写基址、跨出范围、调用其他函数或改变栈指针，就不能按这条叶函数路径确认。上例现在能查到 8 个表项、默认目标和 10 个首轮字段，包括偏移 72 的下一节点。

[栈上保存的下标](2026-12-16-native-switch-spill.md)和[首轮节点指针](2026-12-16-win64-loop-slots.md)处理另两类缺口。局部查询与全局 xref 分开判断覆盖。上例反查每个表项目标都能找到间接引用，整模块的 xref 仍有 12 处跳转无法证明任意入口下的完整性。

## 从比较到正文

当直接分支检查同一个未改写的整数寄存器，先用比较常量、常量的下一个值和符号边界切分取值域。在每个区间检查能到哪一臂。只有所有空隙进入同一默认路径、每个常量命中一个独立分支、所有分支直达共同后继时，才考虑用 `switch` 和 `=>` 排版。没有命中的值直接进入后继。读内存、中间改写、位宽变化和外部入口都会限制合并。

原排版与新排版共用同一份解码。新排版须能连续显示各臂，减少可见跳转，或在跳转数量不变时显著减少嵌套。试验中曾发生候选排版失败后丢掉较好的条件结构，现先保留原排版。只改 `explain` 表达，`xref` 和 `[*]` 仍以实际指令为准。普通文本省略重复标题和范围推断标签，具体中断原因、继续位置和影响字段含义的条件仍保留。

## 怎样复查

```sh
python tools/bench_native_win_fields.py generate --dispatch out/walk
cd out/walk
clang --target=x86_64-w64-windows-gnu -ffreestanding -fasynchronous-unwind-tables \
    -O2 -fno-stack-protector -fomit-frame-pointer -c ledger.c adjust.c
x86_64-w64-mingw32-gcc -nostdlib -shared ledger.o adjust.o -Wl,-e,0 -o walk.dll
python ../../tools/bench_native_win_fields.py check --dispatch ../../build-linux/dfa walk.dll
printf 'explain walk_a1_8 128\nfields walk_a1_8 128\n' | ../../build-linux/dfa walk.dll --session --gpu=off
```

- 19 个 Win64 构建共 228 个函数。IDA 9.2 在其中 192 个函数中识别到物理跳表。逐项核对 DFA，2,304 个下标对应的目标和 192 条默认边一致，每个表项目标均可反查到对应的跳转。另 36 个函数没有物理表。
- 24 个 GCC 比较链函数逐臂核对 288 个常量、字段偏移和运算。完整 `explain` 正文从 32,084 减至 17,500 字符，`goto` 从 384 减至 0。其余 12 个 MSVC O1 函数含改写选择值的递减操作，保留原条件。
- 228 个循环中，预期的 3,192 个字段由 1,512 个增至 3,192 个，均限定为首轮可确认。普通对照组 5,472 个函数的总数未变，8,928 项直接匹配、432 项带条件、216 项仍缺、另有 72 行未纳入匹配。
- 单独隔离比较链排版，按 16 个 Win64 程序的 PE 异常目录取 238,772 个代码范围，各查询 `explain` 前 256 行。62 处正文变化，错误和分页状态无变化。重新取完这 62 处正文，61 处来自 GDB，1 处来自 Node。合计 93,414 → 85,446 字符，163 → 46 个 `goto`。Node 的一处从 22 降到 15 个跳转，字符数却从 44,020 增到 45,041。上述字符数不含外层 JSON，不能直接换算成通用的 token 节省比例。
- Windows Release 54/54 和 Linux Release 53/53 通过。[导出循环测试](../../tests/test_native_export_loop.py)覆盖反向目标、另一导出入口、寄存器改写、稀疏常量、分页和会话。另见[跳表测试](../../tests/test_native_switch_forms.py)及[字段测试](../../tests/test_native_fields.py)。
