# 在调用前读到被其他指令隔开的字符串

基线为 `14a3da7`，Windows x64、MSVC Release。去符号的 ufbx 在更新动画时间范围时，原来只显示 `LocalStart` 和 `ReferenceStart`。同一个函数给结束时间取地址后还会调整其他寄存器。现在对应的两行也能读到 `LocalStop` 和 `ReferenceStop`，可以直接对照[源码中的两次查找](https://github.com/ufbx/ufbx/blob/29903ab594e6c569e41ec1bf683aff23a5356116/ufbx.c#L23454-L23462)。

## 原因与改动

原来的短文本预览只检查并入调用的连续赋值。参考本机授权样本中传播前检查寄存器冲突的做法，以及 [Ghidra 印出字符指针前对只读区和文本的检查](https://github.com/NationalSecurityAgency/ghidra/blob/master/Ghidra/Features/Decompiler/src/decompile/cpp/printc.cc)，复用 DFA 已有的寄存器复制跟踪。沿连续指令最多检查 12 步，遇到控制流入口或分支就停。要求地址在下一个调用点仍完整保存在相应 ABI 的参数寄存器中。只给原地址加注释，保留实际写入顺序。这个检查不能证明被调函数读取了该参数。

每个函数仍最多 8 条、144 字节，原有预览优先。初次回放发现 19 个查询的分支折叠或排版也受到影响，现改在选定输出形式后再显示新增预览。无类型的 UTF-16LE 仅预览对齐、有终止符且每个码元都是可打印 ASCII 或常见空白的短串。只检查开头几个码元会把 GDB 中紧挨字符数组的浮点数读成文字，测试加入了同类反例。

## 复测

从[文件格式项目索引](https://github.com/alexgaoth/awesome-reverse-engineered/blob/main/categories/file-formats.md)选了 C 和 C++ 两个项目。用 [ufbx](https://github.com/ufbx/ufbx/tree/29903ab594e6c569e41ec1bf683aff23a5356116) 的 `ufbx.c`、`ufbx.h` 和放在 `pt` 目录的 [ptformat](https://github.com/zamaudio/ptformat/tree/4a6f535ac45f717db9de63b470e52f4c0ca92262) 复现。以下为 MinGW GCC 15.2 的命令，其他版本的 RVA 可能不同。样本只做静态查询。

```powershell
gcc -std=c99 -O2 -gdwarf-4 -shared ufbx.c '-Wl,--exclude-all-symbols' -o ufbx.dll
g++ -std=c++17 -O2 -Ipt -gdwarf-4 -shared pt/ptformat.cc '-Wl,--exclude-all-symbols' -o ptformat.dll
objcopy --strip-all ufbx.dll ufbx-stripped.dll
objcopy --strip-all ptformat.dll ptformat-stripped.dll
'explain rva:4150 256' | dfa ufbx-stripped.dll --session-compact --gpu=off
'explain rva:83f0 4096' | dfa ptformat-stripped.dll --session-compact --gpu=off
python tests/test_native_callsite.py build/Release/dfa.exe
ctest --test-dir build -C Release --parallel 6 --output-on-failure
```

按 PE 异常目录的起始地址逐项查询，保留带调试信息的副本用 `addr2line` 归属源码。两种会话分别跑一遍，下表按单种会话计数。

| 输入 | 查询数 | 输出改变 | 新增预览 | 其中来自项目自身 |
|---|---:|---:|---:|---:|
| ufbx | 788 | 52 | 77 | 73 |
| ptformat | 99 | 5 | 6 | 2 |

其余 8 处来自 MinGW 运行库。ptformat 自身的两处是 [十六进制打印格式](https://github.com/zamaudio/ptformat/blob/4a6f535ac45f717db9de63b470e52f4c0ca92262/ptformat.cc#L67)和[音频类型标记](https://github.com/zamaudio/ptformat/blob/4a6f535ac45f717db9de63b470e52f4c0ca92262/ptformat.cc#L710)。

## 扩展回放与代价

- 本地另外 30 个 PE、ELF 输入包括编译器、命令行工具、解析库和参考构建。两种会话各查 269,562 个入口，`explain rva:<hex> 256`。28 个输入的 20,580 次查询有变化，新增 29,945 处预览，其中 376 处为宽文本。去掉新增注释后原正文逐字相同，行地址、范围和分页不变。
- 连同两个公开样本的 30,028 处新增预览，按地址核对只读段原始字节和终止符，用 Capstone 从相应 RIP 相对取址指令独立检查到调用点的寄存器传递。分离的函数片段用 `function-asm` 找回同一函数的指令地址。计数包含共享片段和重复地址。
- 30 个输入的单轮精简正文增加 219,962 个 `o200k_base` token，平均每个发生变化的查询增加 10.7 个。未测量能节省多少后续查询。
- 关闭 GPU，按函数长度分层选 6 个程序的 768 个入口，每轮新会话先预热再按原顺序重查，交替版本顺序跑 4 轮。单版本 3,072 次管道往返的 P95 从 650.1 到 655.6 微秒。另取变化入口，每个输入最多 64 个，单版本 4,880 次的 P95 从 1,089.5 到 1,049.6 微秒。没有稳定的速度提升。
- 测试临时目录在 NTFS 时 56 项全过。基线在 exFAT 上有 3 个依赖持久化缓存的断言失败，该文件系统不能提供现有缓存所需的 USN。本次保留缓存策略。

## 边界

已有 8 条预览的函数仍会省略部分名称。已合成条件表达式的调用优先保留折叠。跨分支、栈中转和无类型的非 ASCII 宽文本仍可能只显示地址。
