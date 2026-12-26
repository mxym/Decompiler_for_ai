# 连接字段读取与寄存器中的位运算

对照 `f6e5a52`，MSVC Release，DLL 仅供静态查询。

## 如何核对

在无声明的 `fields` 中，`read32; test al,0x7@+1010 (low)` 给出字段读取、实际用到的寄存器、掩码和指令地址。运算可能仅用读出值的低位，也可能先扩展后再运算。只说明寄存器中的用途。只有观察到对对象的写入才标记 `write`。已有的内存掩码和符号或零扩展提示也覆盖了子对象和经辅助函数访问的字段。

从 TEST、AND、OR、XOR 的立即数操作回看，沿用[比较常量的边界](2026-12-26-object-comparisons.md)，每项最多回看 12 条指令。另给全函数 4,096 步，避开比较的预算。写入 AL 或 AX 后使用 EAX 时，只有 AND 或 TEST 的掩码屏蔽所有未定义的高位才保留，还会标注 `(upper bits masked)`。跳过高字节寄存器、歧义定义、重叠访问和未证实的复制。每字段最多列四种不同的操作，超出时显示 `...`。

## 源码对照

```sh
python tools/bench_native_field_numeric.py generate --masks items.cpp
g++ -O2 -fomit-frame-pointer -fno-stack-protector -nostdlib -shared items.cpp -Wl,-e,0 -o gcc.dll
cl /nologo /O2 /GS- /Zl /LD items.cpp /link /dll /noentry /nodefaultlib /out:msvc.dll
python tools/bench_native_field_numeric.py check --masks /path/to/dfa.exe gcc.dll msvc.dll
```

采用上述比较测试的 11 组 GCC、MSVC 选项，输入位置遍历 1、2、3、4、5、6、8、12。直接输入、内嵌成员、读取指针和判空后使用各测七种操作。核对起点、成员偏移、访问位宽和掩码。2,464 个正例首答完整 128 → 2,464。第一版只接受高位已知的寄存器，漏了 GCC `-Os` 的 128 个例子。另有 1,056 个直接返回、动态掩码和常数比较的对照，无额外提示。

以两个常驻进程查询，`--session-compact --gpu=off`，每份文件预热一次后轮换顺序，按原始回复含换行计 o200k_base。正例单独连续查询 `fields 名称` 的首答 119,472 → 155,193 token。若首答缺少证据则补查 `function-asm 名称 64`，计入补查后共 4,800 → 2,464 个请求、480,542 → 155,193 token。两轮累计往返分别为 118 → 75 和 118 → 77 毫秒。

## 跨项目核对

沿用 141 份构建的 10,556 个调用方，完整页 118,375 → 118,448 行。111 份构建的 2,571 个调用方共有 4,533 行变化，含经辅助函数的 2,332 行和子对象的 1,769 行，两者有交集。新添 2,908 个符号或零扩展、489 个内存掩码和 1,740 个寄存器用途。寄存器用途含 951 个 TEST、716 个 AND、49 个 XOR 和 24 个 OR。按字段路径、位宽和读写方式累计调用次数，未少旧项。反序查询结果一致。

用 iced-x86 1.22 独立解码读取和操作，核对位宽与立即数。用零、一、全一、仅最高位为一及混合位五种输入复查寄存器传递，均符合。另查有交集的 18,969 个地址，新增 4,962 个扩展、592 个内存掩码和 3,002 个寄存器用途，均通过相同复核。这只验证指令证据及若干输入，无法由此推断源码中的位域和字段名。

前一批默认首答 2,096,711 → 2,128,977 token，需翻页的查询 3,182 → 3,183。轮换顺序两轮 P50 分别为 0.225 → 0.226 和 0.232 → 0.234 毫秒，P95 为 1.418 → 1.426 和 1.411 → 1.406 毫秒。定向测试 `native_fields`、`native_large_fields`、`native_project`、`native_slots`、`native_stack_inputs` 和 `native_object_transfers` 全部通过。
