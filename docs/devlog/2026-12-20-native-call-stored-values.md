# 把栈来源合入选中的调用行

[上一次](2026-12-20-native-origin-memory.md) 可以直接查栈位置，但同一个调用仍需多次追问。基线 `f262335`，Windows x64 Release。单行查询与 `origin` 共用最近寄存器写入的检查。栈上保存后即使寄存器被改写，仍以保存时为准。部分写入、条件更新和不明定义阻断替换。遇到被折叠进正文的写栈指令时，从已解码的指令取证。调用返回后若条件分支的一条路径取走局部变量地址，可排除相应的额外写入。

## 开发集

使用 `measure_call_values.py` 的 `--extra --follow-stack`，请求和实际响应以 o200k_base 计费。41 份 GCC 构建中有 1,341 个调用点、1,718 个可对照的栈与 XMM 常量。首答明确正确从 1,306 增到 1,480，分布在 12 份构建，最终明确正确从 1,566 增到 1,567。两个版本均未发现明确错值。增加的一项来自两种查询的范围说明不同。

|指标|改前|本次|
|---|---:|---:|
|请求数|1,740|1,566|
|总 token|128,819|121,407|
|单任务 P95 token|163|139|
|栈整数目标等权首答率|75.21%|82.51%|
|栈浮点数目标等权首答率|79.01%|87.88%|
|去掉最大收益构建 ufbx 后的总 token|112,274|107,897|

若只查一行且不追问，40,492 次调用点查询中 193 行变化，多用 3,560 token。能按已知布局核对的新增写入没有超出对应位置。变参、可能隐含参数等只检查显示。CTest 56/56、独立评分器 18/18 通过。

## 在七个新项目上冻结验证

在首次读取对照和运行查询之前，固定输入文件、计分脚本和三份 DFA 程序。比较 `dcffdf9`、`f262335` 和本次。每个项目用本机 MinGW GCC 15.2 和 [LLVM-MinGW](https://github.com/mstorsjo/llvm-mingw/releases/tag/20261215) Clang 23.1.8 分别构建，使用 `-g -gdwarf-5 -shared -Wl,--export-all-symbols`，C 为 gnu11，C++ 为 c++17。用 GNU objcopy 留下 ELF64 调试载体并另存去符号 DLL。静态验证 .text 一致及物理调用目标，DFA 只读去符号 DLL。

|项目|提交|选项与模块|
|---|---|---|
|[nothings/stb](https://github.com/nothings/stb/tree/21866938dc8288aec83f31bb02e655a0d3847cd7)|`21866938dc`|-O3，truetype、image、image_write、vorbis|
|[jhasse/poly2tri](https://github.com/jhasse/poly2tri/tree/4732e46da88086c6b7b3935a5b4f6f87360062c3)|`4732e46da8`|-O1，全部 cc，P2T_STATIC_EXPORTS|
|[memononen/nanosvg](https://github.com/memononen/nanosvg/tree/239e102ec2c691f2902e20ace2ed36ee4a35cfe6)|`239e102ec2`|-O2，解析和栅格化|
|[jkuhlmann/cgltf](https://github.com/jkuhlmann/cgltf/tree/85cd62382dfea638278962690cf515023f33ed00)|`85cd62382d`|-Os，读写实现|
|[webmproject/libwebm](https://github.com/webmproject/libwebm/tree/3def93969e733172978969357049a56e9100667c)|`3def93969e`|-O2，mkvmuxer 和 mkvparser|
|[glfw/glfw](https://github.com/glfw/glfw/tree/92dcf4ce74f2e2554a98fea09be7c705c17daa5a)|`92dcf4ce74`|-Os，Windows DLL 和 null 平台|
|[KhronosGroup/SPIRV-Cross](https://github.com/KhronosGroup/SPIRV-Cross/tree/41c2648c7d1d45b9c97922af2f6ad75e26802c29)|`41c2648c7d`|-O2，cfg、cross、cross_parsed_ir、cross_util、parser、glsl|

- 只有五份 GCC 构建提供了该组可评分的具体常量，合计 104 个调用点的 133 个值。单行直接答对 28 → 68 → 79。含追问后明确正确 88 → 130 → 130。另 3 个只有路径证据。总成本 10,349 → 11,032 → 10,637 token。新增首答的 51 项里 43 项来自 stb。Clang 没有该组数值对照，不能把这些数字外推到 Clang。
- 严格整数 722 个调用点的 830 个已知值里，每版均明确答对 812 个，18 个未解。按目标从第一处 xref 取调用行、追 RCX、验汇编，644 个整数目标、312 个栈目标都能核到原 CALL。两端整数任务都是 158,386 token，栈目标 81,243 → 81,695。该路线问的是 RCX，未获得新的实参个数答案。
- 按地址查全部 23,516 条有编译记录的直接调用。GCC 7,395 条全部定位。Clang 16,121 条中有 708 条未返回对应行，三个版本中位置一致。涉及 583 个函数，SPIRV-Cross 685 处、libwebm 19 处、poly2tri 4 处。抽查指向异常清理路径。后续对这些路径的改动按开发集记录。
- 另查新增物理写入与声明不一致的三项。NanoSVG 两项有调用方和被调方一致的物理栈位置，超出声明序号范围，没有进入上述数值评分。cgltf 的一项只有物理写入证据，不保证属于参数。
