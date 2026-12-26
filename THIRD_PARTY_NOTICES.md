# Bundled dependencies

| Component | Upstream revision | Local distribution | License |
| --- | --- | --- | --- |
| [Abseil](https://github.com/abseil/abseil-cpp/blob/76bb24329e8bf5f39704eb10d21b9a80befa7c81/absl/debugging/internal/demangle.cc) | 20250512.1, 76bb24329e8bf5f39704eb10d21b9a80befa7c81 | Adapted the bounded Itanium parser for compact C++ call names, with a local interface and namespace. Exposed the outer function types, name components and template argument boundaries for ABI validation. Removed the Rust dispatch and runtime ABI wrapper. Preserved class names across ABI tags in constructors and destructors. | Apache-2.0 |
| Zydis | 4.1.1, a2278f1d254e492f6a6b39f6cb5d1f5d515659dc | C amalgamation with local opcode-map dispatch, operand decoding, an instruction template cache for visible operands and eligible implicit operands, hexadecimal formatting and explicit memory widths | MIT |
| Zycore-C | 1.5.2, 0b2432ced0884fd152b471d97ecf0258ff4d859f | Included in Zydis | MIT |
| miniz | 3.1.2, 77d0dce8627735138c51770d1799a1ef48f2117d | Compression and decompression sources, local export header and a reduced miniz.h with archive APIs disabled | MIT |
| Khronos OpenCL-Headers | v2024.10.24, 4ea6df132107e3b4b9407f903204b5522fdffcd6 | Three unmodified API headers used to load the system GPU driver | Apache-2.0 |

The complete license texts are included in `LICENSES/`. The CLI links the Abseil parser, Zydis, Zycore-C and miniz at build time and loads the optional OpenCL driver at runtime.
