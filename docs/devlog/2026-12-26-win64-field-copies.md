# 连接源字段的读取和目标字段的写入

对照 `487d5a5`，MSVC Release。所有 DLL 都仅作静态输入。

## 观察到的值

从一个订单读取费用，将低 32 位存入另一个对象的同宽成员。现在可以从 `write32; copy@+1080` 直接定位到读入值的指令。只在读写宽度完全相同、能确认中间复制保留所有目标位且可关联到相应读取行时给出。跳过重复读取、多个写入、不同宽度、重叠存储和不明变换。经 RBP 临时保存时，反查到最初读取后仍要检查 RBP 的帧基址建立指令。

沿已有的直接调用查到辅助函数时，也给出可确认的常量或字段复制。整数寄存器和栈中输入只有在传参时已有确切的调用方来源，才能保留输入编号。辅助函数自身的寄存器编号不能直接当作调用方参数。同一目标多次调用，若赋入的值不同，按不同证据保留各自的行及调用位置。

## 生成测例

按 [写入值测试](2026-12-26-win64-field-assignments.md) 编译 11 份 GCC 和 MSVC 构建。对生成和检查命令同时传 `--copies`。

```sh
python tools/bench_native_field_writes.py generate --copies copies.cpp
g++ -O2 -fomit-frame-pointer -fno-stack-protector -nostdlib -shared copies.cpp -Wl,-e,0 -o gcc.dll
cl /nologo /O2 /GS- /Zl /LD copies.cpp /link /dll /noentry /nodefaultlib /out:msvc.dll
python tools/bench_native_field_writes.py check --copies /path/to/dfa.exe gcc.dll msvc.dll
```

输入和输出对象各取一个不同位置。双向覆盖内嵌成员和间接成员，另有判零后写入和经 volatile 局部变量复制。核对目标地址、读写宽度、源字段地址及其读取位置。4,928 个正例首答完整 0 → 4,928，1,848 个加法、乘法和扩展位宽对照未标为原样复制。首次迭代未核对 RBP 建立过程，漏掉 280 项。原有 4,400 个输入和常量正例仍全部符合。

两个常驻进程各预热一个地址，按生成顺序交替执行，`--session-compact --gpu=off`，原始回复含换行按 o200k_base 计数。单独连续查询 `fields export:名称`，首答 364,000 → 396,250 token。另测缺证据时补查 `function-asm export:名称 64`，请求 9,856 → 4,928，含补查 1,154,315 → 396,250 token。两轮累计往返分别为 248 → 157 和 248 → 161 毫秒。

## 跨项目

沿用 10,556 个调用方，完整页 118,326 → 118,375 行。99 份构建的 992 个函数新增 1,948 项说明，含 442 项本地复制、179 项辅助函数复制、1,290 项常量及 37 项入口值。按每项访问累计调用次数，去掉新增说明及传递位置后与原有访问逐项相同。反序查询结果一致。

用 iced-x86 1.22 核对上述所有写入和常量、621 对同宽读写。再由 Capstone 5.0.6 从每个源读取正向传播标记，621 对均能到达目标写入。另查栈参数目标及抽样调用方的 18,969 个地址，新添 4,931 项说明，1,873 对复制均通过同样的检查。这两批有交集。入口值仅有部分能从调用方沿直线独立还原，不把全部结果当作源码真值。

默认页首答 2,088,811 → 2,096,711 token，需翻页的函数维持 3,182。轮换顺序两轮 P50 为 0.331 → 0.330 和 0.321 → 0.320 毫秒，P95 为 1.859 → 1.866 和 1.779 → 1.777 毫秒。定向测试 `native_fields`、`native_large_fields`、`native_project`、`native_slots`、`native_stack_inputs` 和 `native_object_transfers` 全部通过。
