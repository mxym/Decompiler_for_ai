# x64 短函数中的字节减法与无符号比较

基线是 `08f82e3aa6279c05959d2911a0349f819a605408`。本次只改短函数的表达式恢复，不改变字段类型、读写地址或输出格式。

## 原因与改动

- **减法**：两次 `MOVZX` 分别读取并零扩展一个字节，再做 32 位减法。旧表达式沿用字段的有符号声明，把亮度样本中的 `198−63` 显示成了 `−58−63`。新版在减法前明确转换两个字节，保留机器的读序与减法操作数顺序。
- **比较**：短函数读取两个字节，清零 EAX 并写入无符号条件的 `SETcc AL`，返回 32 位的 0 或 1。旧表达式可能把原始字节 `255` 当成 `−1`。新版按实际字节宽度比较，不改字段声明。本次只支持已验证的第一参数先读形式。

## 怎么验证

在 Ubuntu 22.04.5 x86-64 上，用 GCC/G++ 11.4、libstdc++11 头文件、系统 libstdc++.so.6.0.30、CMake 3.22.1、GNU Make 4.3、Python 3.10.12。基线和候选使用独立目录与缓存，**两边都没有兼容补丁**。以下变量分别指向干净的基线／候选 checkout 和新的输出目录。

```sh
set -eu
run_variant() {
  src=$1
  out=$2
  mkdir -p "$out/cache"
  export XDG_CACHE_HOME="$out/cache" DFA_CACHE="$out/cache"
  cmake -S "$src" -B "$out/build" -G 'Unix Makefiles' \
    -DCMAKE_C_COMPILER=/usr/bin/gcc-11 -DCMAKE_CXX_COMPILER=/usr/bin/g++-11 \
    -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
  ctest --test-dir "$out/build" --show-only=json-v1 | python3 -c '
import json, sys
names = {t["name"] for t in json.load(sys.stdin)["tests"]}
assert {"native_stack_inputs", "native_slots", "native_scalar_ssa",
        "native_integer_division", "native_elf_split", "native_query",
        "evidence_views", "native_fields"} <= names, names
'
  cmake --build "$out/build" --parallel 2
  ctest --test-dir "$out/build" -j1 --timeout 60 --no-tests=error --output-on-failure
}
run_variant "$BASE_SRC" "$OUT/base"
run_variant "$TRIAL_SRC" "$OUT/trial"

# 同一份新增测试先用候选程序验证，再确认原版在新断言失败。
entry="$TRIAL_SRC/tests/test_native_stack_inputs.py"
python3 -B -X utf8 "$entry" "$OUT/trial/build/dfa"
if python3 -B -X utf8 "$entry" "$OUT/base/build/dfa" >"$OUT/base-with-new-tests.log" 2>&1; then
  echo '预期基线在新增减法断言失败' >&2
  exit 1
else
  test "$?" -eq 1
fi
grep -F 'assert pe(delta, pair, "", " c3") == fixed' "$OUT/base-with-new-tests.log"
```

`native_stack_inputs` 会生成临时回归样本，无需提交或下载本机 ELF/DLL。`native_leaf_slots.py` 由它导入，不是独立的 CTest。组合版在原版上先遇到减法断言；无符号比较的旧版失败曾在单片诊断中单独记录，不能用前一个断言代替。

## 实测结果

| 同环境 Release | 注册 | 通过 | GPU 跳过 | 失败 |
| --- | ---: | ---: | ---: | ---: |
| 原样主线 | 44 | 42 | 2 | 0 |
| 组合候选 | 44 | 42 | 2 | 0 |

- 冻结的实际亮度样本：`room(63,198)` 的旧解释求值为 `−121`，修正后为 `135`；`fits(63,198)` 由错误的假修正为真。独立静态查询对照保留原始读址 `+12fc/+1300` 与 `+1307/+130c`、两条 8 位读取的顺序和 `@1/@2` 锚点。正确值由独立原生测试确认；未在 Jammy 运行这份冻结样本。
- 较早的独立诊断对照使用基线、两个单片和组合四版：五个函数、三份 ELF/PE 样本，35 对基线／组合答复只改了预期的 6 条解释。汇编、字段和锚点一致；PE 仅静态核对。此项不计入上述洁净构建套件。

代码／测试候选树：`fb04098c23ade1212daa3f8cd23042590954e856`。基线和候选 CLI SHA-256 分别为 `1fef14d45b8301fb8fc844e8a6f6dfb972f3db1974b3c1566c82d34b96ef71fc`、`9c6d3e0e22b121968fa71174bd1b0f1d31afb76aae63cb6413b05a0af5a76cf2`。

## 还缺什么

此次变更未扩展到相反的物理读序比较、宽读、有符号条件、后续按字节回绕或分段入口，也不推断运行时路径。提交 PR 时只有 Linux 测试结果。回滚时撤销本 PR 的代码和测试提交即可，日志可以单独撤销。

## 主线合并验收

在 [5e76a24](https://github.com/mxym/Decompiler_for_ai/commit/5e76a2423352b10c51b4a3ce7b5b4401b14b04d2) 上合并 [PR #6](https://github.com/mxym/Decompiler_for_ai/pull/6) 的 `5872e68`，实际测试的 Git 树为 `c4984f62ea2fbd14a7a65759a714b175cb5ee76c`。分别在 Windows x64 MSVC Release 和 Linux x86-64 Release 重新构建。Windows 45/45、Linux 44/44 通过，均包含 GPU 测试。

另用 `tests/native_leaf_slots.py` 中的 PE 指令形态做独立静态检查。两个字段分别声明为 `i8` 或 `u8`，共有四种组合。每种检查两个读取顺序的减法，以及 `SETB`、`SETNB`、`SETBE`、`SETNBE` 和有符号对照 `SETL`。比较交换 CMP 左右操作数，保持实际内存读取顺序。共 48 个表达式，每个遍历 256 × 256 种字节输入。按声明读字段，计算 `explain` 输出里的显式转换、临时值和运算。减法对照两个零扩展值之差的低 32 位，比较按对应的有符号性和操作数顺序求值。

- 每版共 3,145,728 次求值。合并前有 22 个表达式出现差异，共 589,824 次。合并后这批用例的差异为 0。
- `SETL` 对照输出未变。每个样本还核对了 `fields` 两处地址、`asm @1`、`asm @2`、`decompile` 返回行和再次查询的一致性。
- 这些数值衡量生成表达式的语义。未执行 PE 样本，没有测量速度。
