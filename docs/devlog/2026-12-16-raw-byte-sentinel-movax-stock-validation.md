# 字节位模式与 AX 高字节比较

基线：`054145a4e353294f7a7db287f0a8a8945e46562a`（#6 已合入）。本次修正两个独立的短函数表达式，不改变字段类型或原始指令地址。

## 原因与改动

- **字节等值。** libstdc++ 的 `std::is_lt` 样例用 `CMP byte ...,0xff` 比较同一个字节的位模式。带有符号字段名字时，旧输出写成 `field==255`，会漏掉实际为真的字节 `0xff`（有符号值 −1）。只有在读取和字段宽度均有证据时才显示 `bits8(field)==0xff`，不是新增可输入的 Project 类型。
- **AX 的高字节。** 一份由公开 `WEXITSTATUS` 宏编译的短函数以 `MOV AX` 读取 16 位，再按 AH 执行无符号比较并写 AL。旧符号式可能对有符号整字右移；新版在位移前保留实际无符号位模式。继续保留单次 16 位读取，不把它伪造为单独的 8 位读取。已知返回不是该字节形态时不采用此规则。

## 怎么验证

Ubuntu 22.04.5 x86-64、GCC/G++ 11.4、CMake 3.22.1、GNU Make 4.3、Python 3.10.12，两臂使用相同的 Release 配置和不同的工作目录。无源代码兼容片。每个源树用以下配置，并确认四个测试确实注册：

```sh
cmake -S "$SRC" -B "$BUILD" -G 'Unix Makefiles' \
  -DCMAKE_C_COMPILER=/usr/bin/gcc-11 -DCMAKE_CXX_COMPILER=/usr/bin/g++-11 \
  -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
ctest --test-dir "$BUILD" --show-only=json-v1 | python3 -c '
import json, sys
want = {"native_stack_inputs", "native_fields", "native_spills", "evidence_views"}
names = {x["name"] for x in json.load(sys.stdin)["tests"]}
assert want <= names, names
'
cmake --build "$BUILD" --parallel 2
ctest --test-dir "$BUILD" -j1 --no-tests=error --output-on-failure \
  -R '^(native_stack_inputs|native_fields|native_spills|evidence_views)$'
# 对候选另外执行完整套件：
ctest --test-dir "$BUILD" -j1 --no-tests=error --output-on-failure
```

用候选的 `tests/test_native_stack_inputs.py` 依次指向基线和候选 DFA（`python3 -B -X utf8 … <dfa>`）。原版应在新 AH 的 `above_ax` 断言退出 1，候选通过。聚合脚本在第一个断言失败后没有走到 bits8，不把它计为第二条独立的红测。回归脚本生成自己的临时样本。

## 实测结果

| 同环境洁净构建 | 专项 | 全套 |
| --- | ---: | --- |
| 原样主线 | 4/4 | 本轮未跑 |
| 两修复合批 | 4/4 | 42 通过、2 GPU 跳过、0 失败 |

- 独立静态 A/B：等值样例 12 对回复，仅 `+1100` 的解释改为原始字节比较；原 `read8`、字段及锚点仍在。相邻 `+1110` 的 `!=0` 与合法形参名 `bits8` 的保守对照未变。
- AH 样例 8 对回复仅普通解释一条按预期变化；按已存正常退出参考值，199／200／255 由旧表达式的 0／0／0 修正为 0／1／1。`+1000` 的唯一 `read16`、`@1` 及原 AH／AL 指令地址不变；显式错宽 i32 对照四条回复逐字不变。
- 本轮两份冻结样本仅静态读取，没有执行。候选源树 `561773ad6bc29629048b372e7125ceb083bfc2c2`。基线与候选 CLI SHA-256 分别为 `03d2bcff1b4f6c5ecade721a1968b08cf721cdbe6a56191cb1690592a301bf03` 与 `f2652f16a0fe5427c146dfa4162586de87df5015acf30fc93ded6f2577f13fc6`。

## 还缺什么

不扩大到其他立即数、任意字节条件、较宽返回或复杂函数体。未做 Windows 原生执行、GPU 或性能验证。若需回滚，撤销代码与测试提交；本日志可单独撤销。
