# 大型 ELF 的函数末尾与版本化导入

基线为 [d55b2ca](https://github.com/mxym/Decompiler_for_ai/commit/d55b2ca1c10c2f872961c93642e2641ac09964b1)，对照为随本文提交的版本。在 LLVM 18 和 PyPy 中，dfa 曾把大量以终止调用结尾的函数标成 `extent ends at fall-through`，这也让 `fields` 放弃了一部分跨分支推断。

## 原因与改动

- 旧代码按重定位**总行数**限制导入识别。LLVM 的 277,970 条相对重定位就超过了旧上限。现在按需加载 GOT 名称，分别限制扫描字节和实际符号解析量。读不完整的导入索引不会发布可能有歧义的前缀。
- GNU ld 和 LLD 可以把版本记录排成不同布局。现在按相对偏移读取，校验依赖、名称、版本、哈希、边界和记录重叠。直接检查 [ELF 压缩相对重定位表](https://gabi.xinuos.com/elf/06-reloc.html) 的地址和位图，并检查跨表覆盖，包括 [TLS 描述符](https://codebrowser.dev/glibc/glibc/sysdeps/x86_64/dl-tlsdesc.h.html) 和 [COPY 写入](https://codebrowser.dev/glibc/glibc/sysdeps/x86_64/dl-machine.h.html)。
- 只有独立确认范围的函数末尾才使用这项终止证据。相同直接目标仍合并成一行，只有部分调用位置能证明终止时，`calls` 给出对应位置。同目标的其他调用保留后续指令。

## 怎么验证

```sh
ctest --test-dir build-linux -R native_elf --output-on-failure
ctest --test-dir build-msvc -C Release -R native_elf --output-on-failure
```

[回归用例](../../tests/test_native_elf_exits.py) 构造无节表的 ELF，覆盖百万行相对重定位前缀、33 个额外绑定、重叠写入、导入预算耗尽、错位或截断的版本记录、位图边界及同一目标的多次调用。

真实样本取自 Ubuntu，静态读取，不执行样本。通过 `readelf -W --debug-dump=frames-interp` 取每个 FDE 的起止地址，减去最低 LOAD 虚拟地址，保留长度至少 4 字节的范围。同起点取最长范围。Windows x64 Release 下每个样本和版本各开一个 `--session --gpu=off`，按地址顺序依次查询 `function-asm`、`calls`、`fields`，每页 4,096 行，跟随 `next_skip` 读完。

## 实测结果

| 样本 | 函数范围 | 末尾可能顺延，基线 → 当前 | 字段行数，基线 → 当前 |
| --- | ---: | ---: | ---: |
| libLLVM-18.so.1，18.1.8 | 107,500 | 44,177 → 828 | 520,114 → 611,955 |
| libpypy3-c.so，7.3.9 | 32,889 | 4,558 → 215 | 56,262 → 57,178 |

去掉终止注释后，17,169,472 行汇编逐行一致。602,079 个调用结果的原始目标和证据位置全部保留。按函数、参数路径、偏移、宽度、读写方向比较，原字段访问未减少，新增 102,072 条。这是覆盖面变化，不能据此推算语义准确率。

另用 LLD 14 对同一批目标文件分别加 `-Wl,--pack-dyn-relocs=none` 和 `-Wl,--pack-dyn-relocs=relr` 链接 PIE。样本为 dfa、ICU 70.1、SQLite 3.37.2 和 libxml2 2.9.13，库使用 `--whole-archive`。按 `.text` 内偏移、非零长度和函数名匹配 21,693 个函数。两种布局规范化地址后，字段和终止调用位置一致。压缩版的末尾顺延提示从 4,554 降到 61。用 Capstone 独立解码末条指令并用 pyelftools 追到导入槽、提供库和版本，4,493 处变化全部匹配，含最初被合并显示隐藏的 426 处。

Windows 44/44、Linux 43/43 通过。这一批验证的是控制流和字段覆盖，未单独测定提速比例。

## 还缺什么

仍有无法凭静态信息确认的外部调用、间接转移和缺少独立边界的函数。没有凭函数名或一个相邻指针推断它们一定不返回。
