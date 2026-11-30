#include "native_flow.hpp"
#include "gpu_device.hpp"
#include "native_decode.hpp"
#include "native_function.hpp"
#include "native_local.hpp"
#include "native_xref_step.hpp"
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstring>
#include <future>
#include <stdexcept>
#include <unordered_map>

namespace dfa::native {
namespace {
constexpr std::uint32_t missing = UINT32_MAX;
enum class Flow : std::uint8_t { Next, Stop, Jump, Conditional, Call, IndirectJump };
struct Op {
    std::uint32_t ip, target = missing;
    std::uint8_t length = 0;
    Flow flow = Flow::Next;
    bool interrupt = false;
    bool stops() const { return flow == Flow::Stop || flow == Flow::Jump || flow == Flow::IndirectJump; }
};
void target_of(Op &op, std::int64_t delta, const Image &image) {
    const auto target = std::int64_t(op.ip) + op.length + delta;
    if (target >= 0 && target < image.pe.image_size)
        op.target = static_cast<std::uint32_t>(target);
}
Op decode(const Image &image, std::uint32_t ip, std::span<const std::uint8_t> bytes, int descriptor) {
    Op op{ip};
    if (descriptor > 0) {
        op.length = descriptor & 15;
        const unsigned kind = descriptor >> 4;
        if (op.length > bytes.size()) {
            op.length = 0;
            return op;
        }
        if (kind == 1)
            op.flow = Flow::Stop;
        if (kind >= 2) {
            op.flow = kind <= 3 ? Flow::Jump : kind <= 5 ? Flow::Conditional : Flow::Call;
            const bool short_disp = kind == 2 || kind == 4;
            const auto delta = short_disp ? static_cast<std::int8_t>(bytes[op.length - 1])
                                          : xref::detail::signed32(bytes.data() + op.length - 4);
            target_of(op, delta, image);
        }
        return op;
    }
    if (descriptor < 0 && bytes.size() >= 15) {
        const auto step = xref::common_step(bytes.first<15>());
        if (step.length) {
            op.length = static_cast<std::uint8_t>(step.length);
            if (step.kind == xref::Return)
                op.flow = Flow::Stop;
            if (step.kind == xref::Jump || step.kind == xref::Conditional || step.kind == xref::Call) {
                op.flow = step.kind == xref::Jump   ? Flow::Jump
                          : step.kind == xref::Call ? Flow::Call
                                                    : Flow::Conditional;
                target_of(op, step.displacement, image);
            }
            return op;
        }
    }
    ZydisDecodedInstruction ins;
    if (!intel_decoder().read(bytes, ins, nullptr))
        return op;
    op.length = ins.length;
    const auto cat = ins.meta.category;
    op.interrupt = cat == ZYDIS_CATEGORY_INTERRUPT;
    if (cat == ZYDIS_CATEGORY_UNCOND_BR || cat == ZYDIS_CATEGORY_COND_BR || cat == ZYDIS_CATEGORY_CALL) {
        op.flow = cat == ZYDIS_CATEGORY_CALL      ? Flow::Call
                  : cat == ZYDIS_CATEGORY_COND_BR ? Flow::Conditional
                  : ins.raw.imm[0].is_relative    ? Flow::Jump
                                                  : Flow::IndirectJump;
        if (ins.raw.imm[0].is_relative)
            target_of(op, ins.raw.imm[0].value.s, image);
    } else if (cat == ZYDIS_CATEGORY_RET || cat == ZYDIS_CATEGORY_SYSRET || ins.mnemonic == ZYDIS_MNEMONIC_INT3 ||
               ins.mnemonic == ZYDIS_MNEMONIC_UD2 || ins.mnemonic == ZYDIS_MNEMONIC_HLT)
        op.flow = Flow::Stop;
    return op;
}

class Predecoder {
    gpu::Buffer bytes, forms, descriptors;
    gpu::Buffer ranges, marks, stack, pages;
    std::vector<std::uint8_t> result;
    bool upload(gpu::Device &d, std::vector<std::uint8_t> &input) {
        const auto size = input.size();
        if (!size)
            return {};
        if (!forms.value) {
            using F = xref::detail::Form;
            static_assert(unsigned(F::One) == 1 && unsigned(F::Call32) == 10 && unsigned(F::Nop) == 19);
            std::array<std::uint8_t, 512> table;
            for (unsigned i = 0; i < 256; ++i) {
                table[i] = static_cast<std::uint8_t>(xref::detail::forms[i]);
                table[256 + i] = static_cast<std::uint8_t>(xref::detail::escaped_forms[i]);
            }
            if (!d.reserve(forms, table.size(), CL_MEM_READ_ONLY) || !d.write(forms, table.data(), table.size())) {
                forms.reset();
                return {};
            }
        }
        input.resize(size + 15);
        return d.reserve(bytes, input.size(), CL_MEM_READ_ONLY) && d.write(bytes, input.data(), input.size());
    }

public:
    using Range = std::array<cl_uint, 4>;
    bool page_batch(gpu::Device &d, std::vector<std::uint8_t> &input, std::span<const Range> functions, unsigned limit,
                    unsigned skip, std::vector<cl_uint> &output) {
        const auto n = input.size(), aligned = (n + 3) & ~std::size_t(3);
        output.resize(functions.size() * (limit + 1));
        if (!upload(d, input) || !d.reserve(ranges, functions.size_bytes(), CL_MEM_READ_ONLY) ||
            !d.write(ranges, functions.data(), functions.size_bytes()) ||
            !d.reserve(marks, aligned, CL_MEM_READ_WRITE) || !d.fill(marks, 0, aligned) ||
            !d.reserve(stack, n * sizeof(cl_uint), CL_MEM_READ_WRITE) ||
            !d.reserve(pages, output.size() * sizeof(cl_uint), CL_MEM_WRITE_ONLY) ||
            !d.run(gpu::Task::Pages, functions.size(), bytes.value, forms.value, ranges.value, marks.value, stack.value,
                   pages.value, static_cast<cl_uint>(limit), static_cast<cl_uint>(skip)) ||
            !d.read(pages, output.data(), output.size() * sizeof(cl_uint))) {
            output.clear();
            return false;
        }
        for (std::size_t i = 0; i < output.size(); i += limit + 1)
            if (output[i])
                ++d.completed_pages;
        return true;
    }
    std::span<const std::uint8_t> run(gpu::Device &d, std::vector<std::uint8_t> &input) {
        const auto size = input.size();
        result.resize(size);
        if (!upload(d, input) || !d.reserve(descriptors, size, CL_MEM_WRITE_ONLY) ||
            !d.run(gpu::Task::Decode, size, bytes.value, forms.value, descriptors.value, static_cast<cl_uint>(size)) ||
            !d.read(descriptors, result.data(), size))
            return {};
        return result;
    }
};

class Occupied {
    struct Bits {
        std::uint64_t occupied, starts;
    };
    std::vector<Bits> dense;
    std::unordered_map<unsigned, Bits> sparse;
    unsigned cached_id = missing;
    Bits *cached = nullptr;
    Bits &bits(unsigned id) {
        if (!dense.empty())
            return dense[id];
        if (id != cached_id) {
            cached = &sparse[id];
            cached_id = id;
        }
        return *cached;
    }

public:
    explicit Occupied(std::size_t size) {
        if (size <= (8u << 20))
            dense.resize((size + 63) / 64 + 1);
    }
    unsigned status(unsigned at) {
        const auto &word = bits(at / 64);
        const auto bit = UINT64_C(1) << (at % 64);
        return !(word.occupied & bit) ? 0 : (word.starts & bit) ? 1 : 2;
    }
    bool insert(unsigned at, unsigned len) {
        auto &word = bits(at / 64);
        const unsigned shift = at % 64;
        const auto mask = (UINT64_C(1) << len) - 1;
        const auto low = mask << shift;
        if (word.occupied & low)
            return false;
        if (shift + len > 64) {
            const auto high = mask >> (64 - shift);
            auto &next = bits(at / 64 + 1);
            if (next.occupied & high)
                return false;
            next.occupied |= high;
        }
        word.occupied |= low;
        word.starts |= UINT64_C(1) << shift;
        return true;
    }
};

struct Code {
    std::vector<Op> ops;
    std::vector<std::uint32_t> labels;
    std::string partial;
};
std::span<const std::uint8_t> extent(const Image &image, FlowRange r, unsigned inferred_limit) {
    auto bytes = image.at(r.start, true);
    const auto count = r.end ? *r.end - r.start : inferred_limit;
    return bytes.first(std::min<std::size_t>(bytes.size(), count));
}
Code discover(const Image &image, FlowRange r, std::span<const std::uint8_t> bytes, std::span<const std::uint8_t> hints,
              std::size_t budget) {
    Code code;
    if (bytes.empty())
        return code;
    code.ops.reserve(std::min({bytes.size() / 3 + 1, budget, std::size_t(32768)}));
    Occupied visited(bytes.size());
    std::vector<std::uint32_t> todo{0};
    auto issue = [&](const char *s) {
        if (code.partial.empty())
            code.partial = s;
    };
    bool ordered = true;
    while (!todo.empty()) {
        auto at = todo.back();
        todo.pop_back();
        while (at < bytes.size()) {
            const auto occupied = visited.status(at);
            if (occupied) {
                if (occupied == 2)
                    issue("overlapping instruction streams");
                break;
            }
            if (code.ops.size() == budget) {
                issue(budget == 4096 ? "4096-instruction budget" : "control-flow instruction budget");
                todo.clear();
                break;
            }
            const auto op = decode(image, r.start + at, bytes.subspan(at),
                                   at < hints.size() && hints.size() - at >= 15 ? int(hints[at]) : -1);
            if (!op.length) {
                issue("invalid or truncated instruction");
                break;
            }
            if (!visited.insert(at, op.length)) {
                issue("overlapping instruction streams");
                break;
            }
            if (!code.ops.empty() && code.ops.back().ip > op.ip)
                ordered = false;
            code.ops.push_back(op);
            if ((op.flow == Flow::Jump || op.flow == Flow::Conditional) && op.target != missing &&
                op.target >= r.start && op.target - r.start < bytes.size() && (r.end || at || op.flow != Flow::Jump)) {
                code.labels.push_back(op.target);
                todo.push_back(op.target - r.start);
            } else if (op.flow == Flow::IndirectJump)
                issue("unresolved indirect jump");
            if (op.interrupt)
                issue("interrupt transfer");
            if (op.stops())
                break;
            at += op.length;
            if (at == bytes.size())
                issue("extent ends at fall-through");
        }
    }
    if (!ordered)
        std::sort(code.ops.begin(), code.ops.end(), [](auto a, auto b) { return a.ip < b.ip; });
    std::sort(code.labels.begin(), code.labels.end());
    code.labels.erase(std::unique(code.labels.begin(), code.labels.end()), code.labels.end());
    return code;
}
std::optional<std::uint32_t> direct(const Op &op) {
    return op.target == missing ? std::nullopt : std::optional{op.target};
}
NativeAnswer assembly_page(const Image &image, const Code &code, FlowRange r, unsigned limit, unsigned skip) {
    NativeAnswer out;
    if (code.ops.empty()) {
        out.error = "could not decode function entry";
        return out;
    }
    out.scope = "assembly";
    if (!r.end)
        out.scope += "; inferred extent";
    if (!code.partial.empty())
        out.scope += "; partial: " + code.partial;
    const auto first = std::min<std::size_t>(skip, code.ops.size());
    const auto last = first + std::min<std::size_t>(limit, code.ops.size() - first);
    out.limited = last < code.ops.size();
    for (auto i = first; i < last; ++i) {
        const auto &op = code.ops[i];
        auto text = format_flow_instruction(image, op.ip, op.length, direct(op));
        if (i == first || code.ops[i - 1].stops() || code.ops[i - 1].flow == Flow::Conditional ||
            code.ops[i - 1].ip + code.ops[i - 1].length != op.ip ||
            std::binary_search(code.labels.begin(), code.labels.end(), op.ip))
            out.lines.push_back({op.ip, std::move(text)});
        else {
            out.lines.back().text += '\n';
            out.lines.back().text += text;
        }
    }
    return out;
}
NativeAnswer device_page(const Image &image, FlowRange range, const cl_uint *page, unsigned limit, unsigned skip) {
    NativeAnswer out;
    const auto count = page[0] - 1, remaining = count - std::min(skip, count);
    out.limited = remaining > limit;
    out.scope = range.end ? "assembly" : "assembly; inferred extent";
    for (unsigned i = 0; i < std::min(limit, remaining); ++i) {
        const auto packed = page[1 + i], ip = range.start + (packed >> 8);
        auto line = format_flow_instruction(image, ip, packed & 15, {});
        if (!i || (packed & 128))
            out.lines.push_back({ip, std::move(line)});
        else {
            out.lines.back().text += '\n';
            out.lines.back().text += line;
        }
    }
    return out;
}
struct Block {
    unsigned first, last, taken = missing, fall = missing;
};
struct Choice {
    unsigned distance, block;
    bool taken;
};
struct GuardResult {
    unsigned target = missing;
    std::size_t sorted = 0;
    std::vector<Choice> choices;
};
struct Graph {
    Code code;
    std::vector<Block> blocks;
    std::vector<unsigned> owner, offsets, parents, distances;
    std::vector<std::array<cl_uint, 4>> branches;
    gpu::Buffer gpu_offsets, gpu_parents, depth, front, next, count, gpu_branches, gpu_choices, seeds;
    std::array<GuardResult, 4> recent;
    unsigned next_result = 0, traversals = 0;
    bool uploaded = false;
    explicit Graph(Code c) : code(std::move(c)), owner(code.ops.size()) {
        auto label = code.labels.begin();
        for (unsigned i = 0; i < code.ops.size(); ++i) {
            const auto &op = code.ops[i];
            while (label != code.labels.end() && *label < op.ip)
                ++label;
            if (!i || (label != code.labels.end() && *label == op.ip) || code.ops[i - 1].stops() ||
                code.ops[i - 1].flow == Flow::Conditional || code.ops[i - 1].ip + code.ops[i - 1].length != op.ip)
                blocks.push_back({i, i});
            blocks.back().last = i;
            owner[i] = static_cast<unsigned>(blocks.size() - 1);
        }
        offsets.resize(blocks.size() + 1);
        for (auto &b : blocks) {
            const auto &op = code.ops[b.last];
            if (op.flow == Flow::Jump || op.flow == Flow::Conditional)
                b.taken = block_at(op.target);
            if (!op.stops() && b.last + 1 < code.ops.size() && op.ip + op.length == code.ops[b.last + 1].ip)
                b.fall = owner[b.last + 1];
            if (b.taken != missing)
                ++offsets[b.taken + 1];
            if (b.fall != missing && b.fall != b.taken)
                ++offsets[b.fall + 1];
            if (op.flow == Flow::Conditional)
                branches.push_back({owner[b.last], b.taken, b.fall, 0});
        }
        for (std::size_t i = 1; i < offsets.size(); ++i)
            offsets[i] += offsets[i - 1];
        parents.resize(offsets.back());
        auto cursors = offsets;
        for (unsigned i = 0; i < blocks.size(); ++i) {
            const auto &b = blocks[i];
            if (b.taken != missing)
                parents[cursors[b.taken]++] = i;
            if (b.fall != missing && b.taken != b.fall)
                parents[cursors[b.fall]++] = i;
        }
    }
    unsigned block_at(std::uint32_t ip) const {
        auto it = std::lower_bound(code.ops.begin(), code.ops.end(), ip,
                                   [](const Op &op, unsigned at) { return op.ip < at; });
        return it == code.ops.end() || it->ip != ip ? missing : owner[it - code.ops.begin()];
    }
    bool device_result(gpu::Device &d, unsigned target, GuardResult &result, bool &filtered) {
        constexpr cl_uint capacity = 16384;
        if (branches.size() >= 1024) {
            if (!gpu_branches.value) {
                const auto n = branches.size() * sizeof(branches.front());
                if (!d.reserve(gpu_branches, n, CL_MEM_READ_ONLY) || !d.write(gpu_branches, branches.data(), n)) {
                    gpu_branches.reset();
                    return false;
                }
            }
            cl_uint total;
            if (!d.reserve(gpu_choices, 4 + 8 * capacity, CL_MEM_READ_WRITE) || !d.fill(gpu_choices, 0, 4) ||
                !d.run(gpu::Task::Guards, branches.size(), gpu_branches.value, depth.value, target, gpu_choices.value,
                       capacity) ||
                !d.read(gpu_choices, &total, 4))
                return false;
            if (total <= capacity) {
                std::vector<std::array<cl_uint, 2>> rows(total);
                if (total && !d.read(gpu_choices, rows.data(), 8 * total, 4))
                    return false;
                for (auto r : rows)
                    result.choices.push_back({r[0], r[1] >> 1, bool(r[1] & 1)});
                filtered = true;
                return true;
            }
        }
        return d.read(depth, distances.data(), distances.size() * 4);
    }
    bool gpu_bfs(gpu::Device &d, std::span<const unsigned> visited, std::size_t first, unsigned target,
                 GuardResult &result, bool &filtered) {
        const auto wave = visited.subspan(first);
        auto level = distances[wave.front()];
        const auto bytes = distances.size() * sizeof(unsigned);
        if (!uploaded) {
            if (!d.reserve(gpu_offsets, offsets.size() * 4, CL_MEM_READ_ONLY) ||
                !d.write(gpu_offsets, offsets.data(), offsets.size() * 4) ||
                !d.reserve(gpu_parents, parents.size() * 4, CL_MEM_READ_ONLY) ||
                !d.write(gpu_parents, parents.data(), parents.size() * 4) ||
                !d.reserve(depth, bytes, CL_MEM_READ_WRITE) || !d.reserve(front, bytes, CL_MEM_READ_WRITE) ||
                !d.reserve(next, bytes, CL_MEM_READ_WRITE) || !d.reserve(count, 8, CL_MEM_READ_WRITE))
                return false;
            uploaded = true;
        }
        if (visited.size() < distances.size() / 8) {
            std::vector<std::array<cl_uint, 2>> known;
            known.reserve(visited.size());
            for (auto v : visited)
                known.push_back({v, distances[v]});
            const auto n = known.size() * sizeof(known.front());
            if (!d.fill(depth, missing, bytes) || !d.reserve(seeds, n, CL_MEM_READ_ONLY) ||
                !d.write(seeds, known.data(), n) || !d.run(gpu::Task::Seeds, known.size(), depth.value, seeds.value))
                return false;
        } else if (!d.write(depth, distances.data(), bytes))
            return false;
        if (!d.write(front, wave.data(), wave.size_bytes()))
            return false;
        auto size = static_cast<unsigned>(wave.size());
        while (size) {
            const cl_uint shift = size >= 256 ? 0u : 5u;
            if (!d.fill(count, 0, 4) ||
                !d.run(gpu::Task::Reverse, std::size_t(size) << shift, gpu_offsets.value, gpu_parents.value,
                       depth.value, front.value, next.value, count.value, ++level, shift) ||
                !d.read(count, &size, 4) || size > blocks.size())
                return false;
            std::swap(front, next);
            // Avoid a device synchronization per edge down a long, narrow tail.
            if (size && size < 128) {
                cl_uint state[2];
                if (!d.run(gpu::Task::Tail, 128, gpu_offsets.value, gpu_parents.value, depth.value, front.value,
                           next.value, count.value, size, level) ||
                    !d.read(count, state, sizeof(state)) || state[0] > blocks.size())
                    return false;
                size = state[0];
                level = state[1];
                std::swap(front, next);
                if (!size || size >= 128)
                    continue;
                std::vector<unsigned> tail(size);
                if (!d.read(front, tail.data(), size * 4))
                    return false;
                if (!d.read(depth, distances.data(), bytes))
                    return false;
                cpu_bfs(tail);
                return true;
            }
        }
        return device_result(d, target, result, filtered);
    }
    void expand(unsigned v, std::vector<unsigned> &queue) {
        for (auto i = offsets[v]; i < offsets[v + 1]; ++i) {
            const auto p = parents[i];
            if (distances[p] != missing)
                continue;
            distances[p] = distances[v] + 1;
            queue.push_back(p);
        }
    }
    void cpu_bfs(std::vector<unsigned> &queue) {
        for (std::size_t i = 0; i < queue.size(); ++i)
            expand(queue[i], queue);
    }
    GuardResult &reverse(unsigned target, GpuMode mode) {
        for (auto &saved : recent)
            if (saved.target == target)
                return saved;
        auto &result = recent[next_result++ % recent.size()];
        result.target = missing;
        result.sorted = 0;
        result.choices.clear();
        bool filtered = false;
        ++traversals;
        distances.assign(blocks.size(), missing);
        distances[target] = 0;
        std::vector<unsigned> queue{target};
        std::size_t start = 0;
        if (offsets[target + 1] - offsets[target] >= 256) {
            expand(target, queue);
            start = 1;
        }
        for (; start < queue.size();) {
            const auto end = queue.size();
            const bool forced_wave = mode == GpuMode::On && (blocks.size() < 1024 || end - start >= 128);
            if (!parents.empty() && (forced_wave || (mode == GpuMode::Auto && end - start >= 2048))) {
                if (auto *d = gpu::Device::get(mode, traversals >= 3 && blocks.size() >= (256u << 10))) {
                    if (gpu_bfs(*d, queue, start, target, result, filtered))
                        break;
                    if (mode == GpuMode::On)
                        throw std::runtime_error("GPU control-flow traversal failed");
                    // A failed transfer may have overwritten part of the host distances.
                    distances.assign(blocks.size(), missing);
                    distances[target] = 0;
                    queue.assign(1, target);
                    cpu_bfs(queue);
                    break;
                }
            }
            for (; start < end; ++start)
                expand(queue[start], queue);
        }
        if (!filtered)
            for (const auto &b : branches) {
                if (b[0] == target)
                    continue;
                const auto td = b[1] == missing ? missing : distances[b[1]];
                const auto fd = b[2] == missing ? missing : distances[b[2]];
                if ((td == missing) != (fd == missing))
                    result.choices.push_back({std::min(td, fd), b[0], td != missing});
            }
        result.target = target;
        return result;
    }
};
} // namespace
struct FlowSession::State {
    const Image &image;
    GpuMode mode;
    Predecoder predecoder;
    std::optional<FlowRange> range;
    std::optional<Graph> graph;
    std::uint64_t batch_bytes = 0;
    struct BatchTiming {
        double cpu = 0, device = 0;
        unsigned queries = 0;
        bool try_device() {
            ++queries;
            return cpu && (!device || device <= cpu || queries % 32 == 0);
        }
        void observe(bool accelerated, double ns_per_byte) {
            auto &rate = accelerated ? device : cpu;
            rate = rate ? (3 * rate + ns_per_byte) / 4 : ns_per_byte;
        }
    };
    std::array<BatchTiming, 2> timing{};
    State(const Image &i, GpuMode m) : image(i), mode(m) {}
    std::span<const std::uint8_t> hints(gpu::Device &device, std::vector<std::uint8_t> &bytes) {
        if (bytes.empty())
            return {};
        auto result = predecoder.run(device, bytes);
        if (result.empty() && mode == GpuMode::On)
            throw std::runtime_error("GPU instruction decoding failed");
        return result;
    }
};
FlowSession::FlowSession(const Image &i, GpuMode m) : state(std::make_unique<State>(i, m)) {}
FlowSession::~FlowSession() = default;

NativeAnswer FlowSession::assembly_batch(const std::vector<BatchFunction> &functions, unsigned limit, unsigned skip) {
    auto &s = *state;
    NativeAnswer out;
    out.functions.resize(functions.size());
    for (std::size_t first = 0; first < functions.size();) {
        std::vector<std::uint8_t> input;
        std::vector<std::pair<std::size_t, std::size_t>> slices;
        std::size_t total = 0, last = first;
        for (; last < functions.size() && total < (4u << 20); ++last) {
            const auto &r = functions[last].range;
            const auto n =
                r ? std::min<std::size_t>(extent(s.image, *r, 65536).size(), r->end ? 4096u * 15u : 2048u) : 0;
            slices.emplace_back(total, n);
            total += n;
        }
        std::span<const std::uint8_t> hints;
        std::vector<cl_uint> pages;
        const bool compact_page = limit <= 64 && total / (last - first) <= 2048;
        auto &timing = s.timing[compact_page];
        const auto started = std::chrono::steady_clock::now();
        auto *device =
            total && (s.mode == GpuMode::On || (last - first >= 32 && total >= (512u << 10) && timing.try_device()))
                ? gpu::Device::get(s.mode, s.batch_bytes >= (16u << 20))
                : nullptr;
        if (device) {
            input.reserve(total + 15);
            std::vector<Predecoder::Range> ranges(last - first);
            for (auto i = first; i < last; ++i)
                if (const auto &r = functions[i].range) {
                    const auto part = s.image.at(r->start, true).first(slices[i - first].second);
                    input.insert(input.end(), part.begin(), part.end());
                    ranges[i - first] = {static_cast<cl_uint>(slices[i - first].first),
                                         static_cast<cl_uint>(part.size()),
                                         static_cast<cl_uint>(extent(s.image, *r, 65536).size()), !r->end};
                }
            if (compact_page) {
                if (!s.predecoder.page_batch(*device, input, ranges, limit, skip, pages) && s.mode == GpuMode::On)
                    throw std::runtime_error("GPU function traversal failed");
            } else
                hints = s.hints(*device, input);
        }
        s.batch_bytes += total;
        auto analyze = [&](std::size_t i) {
            const auto &[addr, r] = functions[i];
            NativeAnswer answer;
            if (!r)
                answer.error = "invalid or unmapped function address";
            else if (!pages.empty() && pages[(i - first) * (limit + 1)]) {
                answer = device_page(s.image, *r, &pages[(i - first) * (limit + 1)], limit, skip);
            } else {
                const auto [off, len] = slices[i - first];
                const auto bytes = extent(s.image, *r, 65536);
                auto code = discover(s.image, *r, bytes, hints.empty() ? hints : hints.subspan(off, len), 4096);
                answer = assembly_page(s.image, code, *r, limit, skip);
            }
            answer.requested_address = addr;
            out.functions[i] = std::move(answer);
        };
        const auto workers = std::min(
            {8u, std::max(1u, std::thread::hardware_concurrency()), static_cast<unsigned>((last - first + 15) / 16)});
        if (workers == 1 || total < (64u << 10)) {
            for (auto i = first; i < last; ++i)
                analyze(i);
        } else {
            std::atomic_size_t cursor{first};
            auto work = [&] {
                for (;;) {
                    const auto i = cursor.fetch_add(4, std::memory_order_relaxed);
                    if (i >= last)
                        return;
                    for (auto j = i; j < std::min(i + 4, last); ++j)
                        analyze(j);
                }
            };
            std::vector<std::future<void>> running;
            for (unsigned i = 1; i < workers; ++i) {
                try {
                    running.push_back(std::async(std::launch::async, work));
                } catch (const std::system_error &) {
                    break;
                }
            }
            work();
            for (auto &job : running)
                job.get();
        }
        if (s.mode == GpuMode::Auto && total && workers > 1) {
            const auto elapsed = std::chrono::steady_clock::now() - started;
            timing.observe(device != nullptr,
                           std::chrono::duration<double, std::nano>(elapsed).count() / double(total));
        }
        first = last;
    }
    return out;
}
NativeAnswer FlowSession::guards(FlowRange range, std::uint32_t target, unsigned limit, unsigned skip) {
    auto &s = *state;
    NativeAnswer out;
    if (!s.graph || s.range != range) {
        auto bytes = extent(s.image, range, 16u << 20);
        std::vector<std::uint8_t> input;
        std::span<const std::uint8_t> hints;
        auto *device = s.mode == GpuMode::On || (bytes.size() >= (2u << 20) && range.end)
                           ? gpu::Device::get(s.mode, false)
                           : nullptr;
        if (device) {
            const auto part = bytes.first(std::min<std::size_t>(bytes.size(), 4u << 20));
            input.assign(part.begin(), part.end());
            hints = s.hints(*device, input);
        }
        s.graph.emplace(discover(s.image, range, bytes, hints, 1u << 20));
        s.range = range;
    }
    auto &g = *s.graph;
    const auto dest = g.block_at(target);
    out.scope = "known intrafunction paths to +0x" + hex_rva(target);
    if (!range.end)
        out.scope += "; inferred extent";
    if (!g.code.partial.empty())
        out.scope += "; partial: " + g.code.partial;
    if (dest == missing) {
        out.scope += "; target not reached at an instruction boundary";
        return out;
    }
    auto &result = g.reverse(dest, s.mode);
    auto &choices = result.choices;
    auto order = [](auto a, auto b) { return a.distance != b.distance ? a.distance < b.distance : a.block < b.block; };
    const auto first = std::min<std::size_t>(skip, choices.size());
    const auto last = first + std::min<std::size_t>(limit, choices.size() - first);
    if (first < last && result.sorted < last) {
        std::partial_sort(choices.begin() + result.sorted, choices.begin() + last, choices.end(), order);
        result.sorted = last;
    }
    out.limited = last < choices.size();
    for (auto i = first; i < last; ++i) {
        const auto &c = choices[i];
        const auto &b = g.blocks[c.block];
        const auto &op = g.code.ops[b.last];
        auto text = std::string(c.taken ? "taken: " : "fall-through: ") +
                    format_flow_instruction(s.image, op.ip, op.length, direct(op));
        auto evidence = local_query(s.image, NativeMode::Branch,
                                    g.code.ops[std::max(b.first, b.last > 128 ? b.last - 128 : 0u)].ip, op.ip, {}, 2);
        if (evidence.lines.size() > 1)
            text += " ; +0x" + hex_rva(evidence.lines[1].rva) + " " + evidence.lines[1].text;
        out.lines.push_back({op.ip, std::move(text)});
    }
    return out;
}
} // namespace dfa::native
