# 会话诊断预览保持 UTF-8

合法 UTF-8 输入的未知命令可以刚好在第 48 字节跨字符。旧预览按字节直接截断，让本来应是普通错误的 JSONL 无法严格解码；客户端因而可能丢掉下一条本来成功的回复。现在仅在截断落入续字节时退到字符起点；保留错误类别、ASCII 截断和完整字符。不把本项当任意非法输入的清洗。

在合成 PE 的会话中，A 运行新 `tests/test_native_query.py` 在第 301 行严格解码失败（孤立的 `0xc3`）。候选普通与紧凑模式均对 2、3、4 字节边界给出有效 JSON，完整边界与 ASCII 也通过，下一条 `asm` 回到原地址。独立源审核比较 216 个合法 UTF-8 边界，不计产品运行。

同一 `a120792` 基线与候选均以 Debian 13 x86-64、GCC 14.2、CMake 3.31.8 构建，使用同一单行构建兼容改动（另见 #12；不随本提交）。合并候选的 `native_query`、`evidence_views`、`search_ranges` 共 3/3，无跳过。JUnit SHA-256 `8d3fb5f7dc214628a4d3fb9b56ff7d189a15f2589125901d5f3326e95a4328bf`；候选 CLI SHA-256 `6cce1a3e86e9ef59f7662876d6e57736ed47bc9ea6cbe45e9c512148f4bd4808`。未执行输入程序或测量性能。
```sh
ctest --test-dir "$BUILD" -R '^(native_query|evidence_views|search_ranges)$' --no-tests=error --output-on-failure
```

回退 `cli_output.hpp` 的这项修改及相应测试即可复现旧行为。
