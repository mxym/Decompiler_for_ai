# ELF 同名函数的可用入口

沿用 [PR #5 的问题描述](2026-12-15-elf-symbol-ambiguity.md)。在 [346b9be](https://github.com/mxym/Decompiler_for_ai/commit/346b9beef995db6bd9adbbd0da110e448e772853) 上独立实现。先前查询两个版本共用的名称，与查询不存在的代码得到一样的错误。

## 原因与改动

显式的 `sym:` 或 `export:` 名称无法解析时，复用按名称和地址排序的符号记录。只有完全同名、指向可执行字节且函数范围从该地址开始的记录才计入。至少有两个入口时在原错误字段列出前三个，第四个通过核对才显示 `...`。每次最多检查 128 条同名记录，未核对完时显示 `partial`。不选默认版本，也不增加索引。批量汇编只改变相应槽位的错误。

## 怎么验证

```sh
ctest --test-dir build-linux -R '^native_elf$' --output-on-failure
lib=/lib/x86_64-linux-gnu/libc.so.6
readelf --dyn-syms --wide "$lib" | grep ' realpath@'
printf 'function-asm sym:realpath 1\nfunction-asm rva:51470,rva:175d80 1\n' | ./build-linux/dfa "$lib" --session-compact --gpu=off
```

本机 libc 的 SHA-256 前缀为 `4ebb1967c395`。这里最低加载地址为零，两个入口为 `rva:51470` 和 `rva:175d80`。对其他文件取动态符号表中非零的函数或 IFUNC 地址，减去最低加载基址，按库和名称对地址去重。

## 实测结果

Windows MSVC Release 对比新旧构建，Linux Release 重放新构建。普通和紧凑会话分别开进程，关闭 GPU。下列计数按单平台单模式统计。

- libc 31 个、libm 32 个、libstdc++ 1 个重名函数。每个名称分别查 `function-asm`、`asm`、`explain`、`decompile`、`calls`、`fields`、`guards`、`xref`、`linear-asm` 和 `bytes` 的首行，640 次候选均与独立解析的地址一致。128 个入口逐个打开正确，64 个混合批次中相邻的有效项均保留。
- 加入 libdl、libgmp、libjpeg、libopus、libpthread、libresolv、libzstd 后，共 9,555 个唯一函数名。按 `asm sym:名称 1` 查询，Windows 的回复与基线逐字节相同，两平台首行地址均正确。
- [独立用例](../../tests/test_native_elf.py) 覆盖数据重名、无范围记录、列表截断、锚点和翻页。另构造两个函数配 124、126、127 或 250 个同名数据符号，仅后两组出现 `partial`。全套 CTest 在 Windows 通过 44 项，Linux 通过 43 项。

## 还缺什么

只列出有证据的地址，没有把符号版本标记对应到具体实现。裸名称仍沿用原有规则。IFUNC 给出文件中的解析函数地址，无法据此指定运行时最终选中的实现。
