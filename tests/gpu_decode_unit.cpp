#include "gpu_device.hpp"
#include "native_decode.hpp"
#include "native_xref_step.hpp"
#include <array>
#include <cstdio>
#include <stdexcept>
#include <string_view>
#include <vector>

int main() {
    using namespace dfa;
    using namespace native;
    gpu::Device *device;
    try {
        device = gpu::Device::get(GpuMode::On);
    } catch (const std::runtime_error &e) {
        std::fprintf(stderr, "%s\n", e.what());
        return std::string_view(e.what()) == "no OpenCL 1.2 GPU driver available" ? 77 : 1;
    }
    std::array<std::uint8_t, 512> forms;
    for (unsigned i = 0; i < 256; ++i) {
        forms[i] = static_cast<std::uint8_t>(xref::detail::forms[i]);
        forms[256 + i] = static_cast<std::uint8_t>(xref::detail::escaped_forms[i]);
    }
    gpu::Buffer tables, input, output;
    const unsigned count = 16 * 256 * 256;
    std::vector<std::uint8_t> data(count + 15), encoded(count);
    if (!device->reserve(tables, forms.size(), CL_MEM_READ_ONLY) ||
        !device->write(tables, forms.data(), forms.size()) || !device->reserve(input, data.size(), CL_MEM_READ_ONLY) ||
        !device->reserve(output, count, CL_MEM_WRITE_ONLY))
        return 1;
    unsigned supported = 0;
    for (unsigned rex = 0; rex <= 16; ++rex)
        for (bool escaped : {false, true}) {
            for (unsigned op = 0; op < 256; ++op)
                for (unsigned mr = 0; mr < 256; ++mr) {
                    auto *p = data.data() + 16 * (op * 256 + mr);
                    if (rex)
                        *p++ = static_cast<std::uint8_t>(0x3f + rex);
                    if (escaped)
                        *p++ = 0x0f;
                    *p++ = static_cast<std::uint8_t>(op);
                    *p++ = static_cast<std::uint8_t>(mr);
                    *p = static_cast<std::uint8_t>((op ^ mr ^ rex) & 255);
                }
            if (!device->write(input, data.data(), data.size()) ||
                !device->run(gpu::Task::Decode, count, input.value, tables.value, output.value, count) ||
                !device->read(output, encoded.data(), count))
                return 1;
            for (unsigned i = 0; i < count; i += 16) {
                const auto code = encoded[i];
                if (!code)
                    continue;
                ++supported;
                ZydisDecodedInstruction ins;
                if (!intel_decoder().read(std::span(data).subspan(i, 15), ins, nullptr) || ins.length != (code & 15))
                    return 1;
                unsigned kind = 0;
                switch (ins.meta.category) {
                case ZYDIS_CATEGORY_RET:
                    kind = 1;
                    break;
                case ZYDIS_CATEGORY_UNCOND_BR:
                    kind = ins.raw.imm[0].size == 8 ? 2 : 3;
                    break;
                case ZYDIS_CATEGORY_COND_BR:
                    kind = ins.raw.imm[0].size == 8 ? 4 : 5;
                    break;
                case ZYDIS_CATEGORY_CALL:
                    kind = 6;
                    break;
                default:
                    break;
                }
                if (kind != (code >> 4) || (kind >= 2 && !ins.raw.imm[0].is_relative)) {
                    std::fprintf(stderr, "descriptor mismatch at REX %u, escape %u, opcode %02x, ModRM %02x\n", rex,
                                 escaped, i >> 12, (i >> 4) & 255);
                    return 1;
                }
            }
        }
    std::printf("Verified %u GPU descriptors against Zydis.\n", supported);
    return supported ? 0 : 1;
}
