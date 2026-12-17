# 2026-12-16 · 直调名与调用者参数同形时保留目标身份

在已有的合成 x64 PE 上，为调用者声明 `u32 quote(u32* item)`，把独立的被调函数明确命名为 `arg1`。旧版将参数代号改为 `item` 时，也把目标名误改成了 `item`。目标地址始终正确。下列是普通 `explain 1010` 的新版完整正文，旧版仅第二行是 `call(+0x1040 item, ecx=3)`。

```text
v1 = mem32[item]
call(+0x1040 arg1, ecx=3)
return v1
```

## 为什么能区分这两个名字

[标量 SSA](../../src/core/native_scalar_ssa.cpp) 的物理调用行已带 CALL 指令的位置。组装[普通正文](../../src/core/native_function.cpp)时，用这条独立行的唯一 RVA 找到已解码的近程相对直调，再核对目标 RVA、Project 的正反名称映射和相应调用者参数。只有生成的调用头、旧投影词及分隔符全部吻合，才按原 Project 标签输出这一个词。参数、缓存原行、作用域和原汇编不改。

范围限显式 Project 的非引用输入、`arg` 后接不带前导零的正十进制数字、无缩进的独立物理调用行或 `vN = call(...).rax` 单独绑定行。不处理任意嵌套表达式、多调用行、自动调试信息或间接调用；证据不够就保留原显示。这里既没发现新目标，也没推断源代码函数签名。

## 单项静态对照

基线与仅含本修复的候选用同一个 1,060 字节的合成 PE，各开两个独立的 `--session --gpu=off` 会话。每次只发一条默认 `explain 1010`，两份 Project 输入只换目标名。样本只读，不执行。

| 目标名 | 旧版第二行的目标 | 新版第二行的目标 |
| --- | --- | --- |
| `cost` | `+0x1040 cost` | `+0x1040 cost`，完整回复逐字相同 |
| `arg1` | `+0x1040 item` | `+0x1040 arg1`，只有这个词变化 |

这四份回复均为 3 行正文、52 个 UTF-8 字节，JSON 含末尾 LF 为 166 字节。均未截断，范围仍是 `pseudo-C; EAX result; project u32 quote(u32* item)`。首页合成一组，锚在调用者读取的 `+101c`，不是物理 CALL。按原指令（RVA 用十六进制），`+1021` 置 ECX 为 3，`+1026` 调到 `+1040`，`+102b` 重读调用前保存的值。没有测量真实程序发生率、查询延迟、内存或 token。

## 单项登记回归

基线 `0b417b6fd82208e432a479eea2f2c2a342f50949`，仅本项源码和测试的树 `782f5e282256e30caf86df09d554874b7bd1a184`（不含日志）。Ubuntu 22.04 x86-64、GCC/G++ 11.4、CMake 3.22.1、Unix Makefiles、Release。核对编译命令、依赖及 83 个对象，仅重编 `native_function.cpp.o` 并重链。

[check_read_uses](../../tests/test_native_scalar_ssa.py) 复用已装入的两个测试程序。新增检查调用既有 `run`，使用 `--session`，没有显式指定 GPU 开关。

- `saved`：新测试对旧 CLI，`cost` 先通过，随后在第 586 行实见 `arg1` 被改为 `item` 而失败。候选还核对单行分页、`asm @1 1` 均锚在 `+1026`，`function-asm` 仍是原直调，切换 `decompile` 后重新解释与首答一致。
- `passed`：另一程序先读 `mem32[item]` 到 `v1`，再在 `+101e` 给出 `v2 = call(+0x1030 arg1, ecx=v1).rax`，随后 `return u32(v2)`。这里调用使用前一次读的值，不是常数 3。

候选只运行 55 项中的第 39 项 `native_scalar_ssa`，1 通过，0 失败，0 跳过（JUnit 0.383464 秒，非查询延迟）。

## 与本 PR 前两项的组合回归

上述默认两问对比基线与独立修复，不是第三次提交的独立回放。下表为本次 Linux 构建的身份记录，不要求其他工具链生成完全相同的 CLI 字节。树以基线加对应源码和测试计，不含本 PR 新增的日志。

| 版本 | Git 树 | CLI SHA-256 |
| --- | --- | --- |
| 基线 | `1c1277e73e1159949f7e7d2c7957c640f324908d` | `2d2e224a90fe299e15f82158e3d098c3ebb15071a3fdc2677dbb43ac8caca551` |
| 仅本修复 | `782f5e282256e30caf86df09d554874b7bd1a184` | `f6cb4b1ec47a7b4f6cc8ca7791f112ff9587916583bbca3822d074fc776a939a` |
| 本 PR 原版 | `befb92da8b2d8585ebeb32b2dc6d0d087ab4b1d8` | `4322453f0d8b05a716a1e0504358b5f07c73bb8245ba80d13d6050318e001250` |
| 本 PR 合入本项 | `5efcc677552cb3d545f4917c02c47cc595f8d7f5` | `7489a1cfe55a17341cef690e57f1d2946b5bac15a545daada84ef88c1ec4a408` |

从本 PR 原版的已验证构建增量重编并重链，83 个对象中仅 `native_function.cpp.o` 改变。55 项登记中选取 `native_project`、`native_debug`、`native_fields`、`native_stack_inputs`、`native_scalar_ssa`，5 通过、0 失败、0 跳过，CTest 合计 3.25 秒。没有叠加其他 PR 或运行全套。

## 复现

从本 PR **未压缩历史**的仓库根目录在 Bash 运行。默认 `HEAD` 是本项的第三次提交；若已有后续提交，请将 `SSA_COMMIT` 设为原第三次提交号。需本地有其父提交和基线、Git ≥2.29、GCC/G++ 11、CTest ≥3.21 与 Python 3.10。以下在临时目录做完整构建。

第三次提交的 `native_function.cpp` 已包含前两项，不能直接复制到基线当作本项单测。以下取第三次提交相对父提交的两文件增量，不用 `--index` 或三方合并，重建独立版；组合版则取该提交的八个源码和测试文件。分别核树，原仓库不写入。

发布前用已有的基线、前两项和组合代码树替代提交选择器，实际验证至三次 `write-tree` 校验。两文件差异的 SHA-256 为 `7526fdc82d3a31255cef4eb8872e5f36a7437860a90881a9dd024dddfccb66d4`，回贴后和八文件导出后分别复得上表的独立树与组合树。未在远端第三提交执行父提交检查；下面的完整构建和样本生成、查询是复现指令，前述数据来自各自的原始构建和静态对照。

```bash
set -euo pipefail
unset PYTHONOPTIMIZE GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE
base=0b417b6fd82208e432a479eea2f2c2a342f50949
prior=f305650e5da73ea9d2284f67e9795d52ed5ea9a9
third=$(git rev-parse --verify "${SSA_COMMIT:-HEAD}^{commit}")
test "$(git show -s --format=%P "$third")" = "$prior"
cpp=src/core/native_function.cpp
suite=tests/test_native_scalar_ssa.py
test "$(git rev-parse "$third:$cpp")" = ce0b5c86d89de75c094969079ad9e2d311adc1aa
test "$(git rev-parse "$third:$suite")" = a0fe16a2fe8e824d91201bb9f2d73b507c6bd941

tmp=$(mktemp -d)
git init -q --object-format=sha1 "$tmp"
mkdir "$tmp/old"
git archive "$base" | tar -x -C "$tmp/old"
cp -R "$tmp/old" "$tmp/new"
cp -R "$tmp/old" "$tmp/combined"
git diff --full-index --no-color --no-ext-diff --no-textconv --src-prefix=a/ --dst-prefix=b/ \
    -U3 --inter-hunk-context=0 "$prior" "$third" -- "$cpp" "$suite" >"$tmp/ssa.diff"
git -C "$tmp" apply --directory=new --check "$tmp/ssa.diff"
git -C "$tmp" apply --directory=new "$tmp/ssa.diff"
test "$(git hash-object --no-filters "$tmp/new/$cpp")" = 7af8fdf7fae257257be7e20ef25a308963af4599
git archive "$third" -- "$cpp" "$suite" src/core/native_debug.cpp src/core/native_debug.hpp \
    src/core/native_leaf.cpp tests/native_leaf_slots.py tests/test_native_debug.py \
    tests/test_native_fields.py | tar -x -C "$tmp/combined"
git -C "$tmp" -c core.autocrlf=false add -f -- old new combined
test "$(git -C "$tmp" write-tree --prefix=old/)" = 1c1277e73e1159949f7e7d2c7957c640f324908d
test "$(git -C "$tmp" write-tree --prefix=new/)" = 782f5e282256e30caf86df09d554874b7bd1a184
test "$(git -C "$tmp" write-tree --prefix=combined/)" = 5efcc677552cb3d545f4917c02c47cc595f8d7f5
for version in old new combined; do
    cmake -S "$tmp/$version" -B "$tmp/$version-build" -G 'Unix Makefiles' \
        -DCMAKE_C_COMPILER=gcc-11 -DCMAKE_CXX_COMPILER=g++-11 \
        -DPython3_EXECUTABLE="$(command -v python3.10)" \
        -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
    cmake --build "$tmp/$version-build" --parallel 2
done
if python3.10 -B -X utf8 "$tmp/new/tests/test_native_scalar_ssa.py" "$tmp/old-build/dfa" \
    >"$tmp/old.log" 2>&1; then
    echo 'Expected the original call-label discrepancy' >&2
    exit 1
fi
grep -F 'line 586, in check_read_uses' "$tmp/old.log"
grep -F 'call(+0x1040 item, ecx=3)' "$tmp/old.log"
ctest --test-dir "$tmp/new-build" -R '^native_scalar_ssa$' --no-tests=error \
    --output-on-failure --output-junit "$tmp/ssa.xml"
ctest --test-dir "$tmp/combined-build" --no-tests=error --output-on-failure \
    -R '^(native_debug|native_fields|native_stack_inputs|native_scalar_ssa|native_project)$' \
    --output-junit "$tmp/combined.xml"
```

沿用同一 Bash 会话，以原 `saved` 程序复现基线和独立修复的两个默认首答：

```bash
PYTHONPATH="$tmp/old/tests" python3.10 -B - "$tmp/saved.dll" <<'PY'
import struct, sys
from hashlib import sha256
from pathlib import Path
from test_native_query import program
from test_native_scalar_ssa import start, finish, callee

begin = (start+"48 89 4d 10 ").replace("ec 10", "ec 30")
end = finish.replace("c4 10", "c4 30")
code = bytearray.fromhex(begin+"8b 01 89 45 fc b9 03 00 00 00 e8 00 00 00 00 8b 45 fc"+end)
pos = code.index(b"\xe8")+1
struct.pack_into("<i", code, pos, 0x1040-0x1010-pos-4)
data, ips = program([b"\xc3", code, bytes.fromhex(callee)])
assert ips == [0x1000, 0x1010, 0x1040] and len(data) == 1060
assert sha256(data).hexdigest() == "f40f92c0924eda9449c24875c2867512746bd9feab211ae1c9fdeddf57c0c061"
Path(sys.argv[1]).write_bytes(data)
PY
for name in cost arg1; do
    printf '1010 u32 quote(u32* item)\n1040 u32 %s(u32 fee)\n' "$name" >"$tmp/$name.dfa"
    for version in old new; do
        cache="$tmp/cache-$version-$name"
        printf 'explain 1010\n' |
            DFA_CACHE="$cache" XDG_CACHE_HOME="$cache" "$tmp/$version-build/dfa" \
            "$tmp/saved.dll" --session --gpu=off --project="$tmp/$name.dfa" \
            >"$tmp/$version-$name.json"
        cat "$tmp/$version-$name.json"
        wc -c <"$tmp/$version-$name.json"
    done
done
cmp "$tmp/old-cost.json" "$tmp/new-cost.json"
```
