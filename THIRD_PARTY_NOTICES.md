# Bundled dependencies

| Component | Upstream revision | Local distribution | License |
| --- | --- | --- | --- |
| Zydis | 4.1.1, a2278f1d254e492f6a6b39f6cb5d1f5d515659dc | C amalgamation with local opcode-map dispatch, operand decoding, visible-operand caches, hexadecimal formatting and explicit memory widths | MIT |
| Zycore-C | 1.5.2, 0b2432ced0884fd152b471d97ecf0258ff4d859f | Included in Zydis | MIT |
| miniz | 3.1.2, 77d0dce8627735138c51770d1799a1ef48f2117d | C sources and local export header | MIT |
| Khronos OpenCL-Headers | v2024.10.24, 4ea6df132107e3b4b9407f903204b5522fdffcd6 | Three unmodified API headers used to load the system GPU driver | Apache-2.0 |

The complete license texts are included in `LICENSES/`. The CLI links Zydis, Zycore-C and miniz at build time and loads the optional OpenCL driver at runtime.
