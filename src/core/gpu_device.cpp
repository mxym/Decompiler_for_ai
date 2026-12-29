#include "gpu_device.hpp"
#include "gpu_source.hpp"
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <future>
#include <memory>
#include <stdexcept>
#include <vector>
#ifdef _WIN32
#include <windows.h>
#else
#include <dlfcn.h>
#endif

namespace dfa::gpu {
Device::Device(const std::atomic_bool *closing) {
    trace = std::getenv("DFA_GPU_TRACE") != nullptr;
    error = "no OpenCL 1.2 GPU driver available";
#ifdef _WIN32
    library = LoadLibraryExW(L"OpenCL.dll", nullptr, LOAD_LIBRARY_SEARCH_SYSTEM32);
    auto symbol = [&](const char *s) { return GetProcAddress(static_cast<HMODULE>(library), s); };
#else
    library = dlopen("libOpenCL.so.1", RTLD_NOW | RTLD_LOCAL);
    auto symbol = [&](const char *s) { return dlsym(library, s); };
#endif
    if (!library)
        return;
    auto cancelled = [&] {
        if (!closing || !closing->load(std::memory_order_relaxed)) return false;
        error = "initialization cancelled";
        return true;
    };
#define DFA_LOAD(f)                                                                                                    \
    if (!(f = reinterpret_cast<decltype(f)>(symbol("cl" #f))))                                                         \
    return
    DFA_LOAD(GetPlatformIDs);
    DFA_LOAD(GetDeviceIDs);
    DFA_LOAD(GetDeviceInfo);
    DFA_LOAD(CreateContext);
    DFA_LOAD(CreateCommandQueue);
    DFA_LOAD(CreateProgramWithSource);
    DFA_LOAD(BuildProgram);
    DFA_LOAD(GetProgramBuildInfo);
    DFA_LOAD(CreateKernel);
    DFA_LOAD(CreateBuffer);
    DFA_LOAD(SetKernelArg);
    DFA_LOAD(EnqueueNDRangeKernel);
    DFA_LOAD(EnqueueReadBuffer);
    DFA_LOAD(EnqueueWriteBuffer);
    DFA_LOAD(EnqueueFillBuffer);
    DFA_LOAD(Flush);
    DFA_LOAD(Finish);
    DFA_LOAD(ReleaseMemObject);
    DFA_LOAD(ReleaseKernel);
    DFA_LOAD(ReleaseProgram);
    DFA_LOAD(ReleaseCommandQueue);
    DFA_LOAD(ReleaseContext);
#undef DFA_LOAD
    EnqueueMapBuffer=reinterpret_cast<decltype(EnqueueMapBuffer)>(symbol("clEnqueueMapBuffer"));
    EnqueueUnmapMemObject=reinterpret_cast<decltype(EnqueueUnmapMemObject)>(symbol("clEnqueueUnmapMemObject"));
    cl_uint n = 0;
    if (cancelled() || GetPlatformIDs(0, nullptr, &n) || !n || cancelled())
        return;
    std::vector<cl_platform_id> platforms(n);
    if (GetPlatformIDs(n, platforms.data(), nullptr))
        return;
    struct Candidate {
        cl_device_id id;
        cl_bool unified;
        cl_ulong memory, max_alloc;
    };
    std::vector<Candidate> candidates;
    for (auto platform : platforms) {
        if (GetDeviceIDs(platform, CL_DEVICE_TYPE_GPU, 0, nullptr, &n) || !n)
            continue;
        std::vector<cl_device_id> ids(n);
        if (GetDeviceIDs(platform, CL_DEVICE_TYPE_GPU, n, ids.data(), nullptr))
            continue;
        for (auto id : ids) {
            Candidate c{id, CL_TRUE, 0, 0};
            cl_bool little = 0, compiler = 0;
            if (GetDeviceInfo(id, CL_DEVICE_ENDIAN_LITTLE, sizeof(little), &little, nullptr) || !little ||
                GetDeviceInfo(id, CL_DEVICE_COMPILER_AVAILABLE, sizeof(compiler), &compiler, nullptr) || !compiler ||
                GetDeviceInfo(id, CL_DEVICE_GLOBAL_MEM_SIZE, sizeof(c.memory), &c.memory, nullptr) ||
                GetDeviceInfo(id, CL_DEVICE_MAX_MEM_ALLOC_SIZE, sizeof(c.max_alloc), &c.max_alloc, nullptr))
                continue;
            GetDeviceInfo(id, CL_DEVICE_HOST_UNIFIED_MEMORY, sizeof(c.unified), &c.unified, nullptr);
            candidates.push_back(c);
        }
    }
    std::stable_sort(candidates.begin(), candidates.end(), [](auto a, auto b) {
        return a.unified != b.unified ? a.unified < b.unified : a.memory > b.memory;
    });
    for (const auto &c : candidates) {
        if (cancelled()) return;
        char label[256]{};
        GetDeviceInfo(c.id, CL_DEVICE_NAME, sizeof(label) - 1, label, nullptr);
        name = label;
        cl_int rc = 0;
        context = CreateContext(nullptr, 1, &c.id, nullptr, nullptr, &rc);
        if (!context)
            continue;
        if (cancelled()) return;
        queue = CreateCommandQueue(context, c.id, 0, &rc);
        const char *src = source;
        if (queue)
            program = CreateProgramWithSource(context, 1, &src, nullptr, &rc);
        if (program && BuildProgram(program, 1, &c.id, "-cl-std=CL1.2", nullptr, nullptr) == CL_SUCCESS) {
            constexpr const char *names[] = {"search_tile",      "decode_lengths", "reverse_frontier", "decode_pages",
                                             "guard_candidates", "reverse_tail",   "search_many"};
            static_assert(std::size(names)==count);
            for (unsigned i = 0; i < count; ++i)
                kernels[i] = CreateKernel(program, names[i], &rc);
            if (std::all_of(kernels.begin(), kernels.end(), [](auto k) { return k != nullptr; })) {
                resident_budget = std::min<std::uint64_t>(c.memory / 8, UINT64_C(2) << 30);
                max_allocation = c.max_alloc;
                selected_device=c.id;
                error.clear();
                return;
            }
        } else if (program) {
            std::size_t length = 0;
            GetProgramBuildInfo(program, c.id, CL_PROGRAM_BUILD_LOG, 0, nullptr, &length);
            std::string log(length, '\0');
            if (length && !GetProgramBuildInfo(program, c.id, CL_PROGRAM_BUILD_LOG, length, log.data(), nullptr))
                error = name + ": " + log.c_str();
        }
        for (auto &k : kernels)
            if (k)
                ReleaseKernel(std::exchange(k, nullptr));
        if (program)
            ReleaseProgram(std::exchange(program, nullptr));
        if (queue)
            ReleaseCommandQueue(std::exchange(queue, nullptr));
        ReleaseContext(std::exchange(context, nullptr));
    }
}
Device::~Device() {
    if (trace)
        std::fprintf(stderr,
                     "dfa GPU %s search=%llu decode=%llu reverse=%llu pages=%llu functions=%llu guards=%llu "
                     "upload=%llu download=%llu\n",
                     error.empty() ? name.c_str() : error.c_str(), static_cast<unsigned long long>(calls[0] + calls[6]),
                     static_cast<unsigned long long>(calls[1]), static_cast<unsigned long long>(calls[2] + calls[5]),
                     static_cast<unsigned long long>(calls[3]), static_cast<unsigned long long>(completed_pages),
                     static_cast<unsigned long long>(calls[4]), static_cast<unsigned long long>(uploaded),
                     static_cast<unsigned long long>(downloaded));
    for (auto k : kernels)
        if (k)
            ReleaseKernel(k);
    if (program)
        ReleaseProgram(program);
    if (queue)
        ReleaseCommandQueue(queue);
    if (staging)
        ReleaseCommandQueue(staging);
    if (context)
        ReleaseContext(context);
#ifdef _WIN32
    if (library)
        FreeLibrary(static_cast<HMODULE>(library));
#else
    if (library)
        dlclose(library);
#endif
}
namespace {
struct LocalDevice {
    // The future joins before this flag is destroyed. Abandon the remaining
    // driver stages when the calling thread has finished its last request.
    std::atomic_bool closing{false};
    std::unique_ptr<Device> device;
    std::future<std::unique_ptr<Device>> opening;
    bool launch_failed = false;
    ~LocalDevice() { closing.store(true, std::memory_order_relaxed); }
};
LocalDevice &local_device() {
    thread_local LocalDevice state;
    return state;
}
}
Device *Device::get(GpuMode mode, bool initialize_auto) {
    if (mode == GpuMode::Off) return nullptr;
    auto &state = local_device();
    if (state.opening.valid()) {
        if (mode == GpuMode::Auto && !initialize_auto &&
            state.opening.wait_for(std::chrono::seconds(0)) != std::future_status::ready) return nullptr;
        state.device = state.opening.get();
    }
    if (!state.device) {
        if (mode == GpuMode::Auto && !initialize_auto) return nullptr;
        state.device.reset(new Device);
    }
    if (state.device->error.empty()) return state.device.get();
    if (mode == GpuMode::On)
        throw std::runtime_error(state.device->error);
    return nullptr;
}
Device *Device::poll(GpuMode mode, bool start_auto) {
    if (mode != GpuMode::Auto) return get(mode);
    auto &state = local_device();
    if (start_auto && !state.device && !state.opening.valid() && !state.launch_failed) {
        try {
            state.opening = std::async(std::launch::async, [stop = &state.closing] {
                return std::unique_ptr<Device>(new Device(stop));
            });
        } catch (const std::system_error &) {
            state.launch_failed = true;
        }
    }
    return get(mode, false);
}
bool Device::preparing() {
    const auto &opening=local_device().opening;
    return opening.valid() && opening.wait_for(std::chrono::seconds(0))!=std::future_status::ready;
}
bool Device::reserve(Buffer &b, std::size_t bytes, cl_mem_flags flags) {
    if (!bytes || bytes > max_allocation)
        return false;
    if (bytes && b.size >= bytes)
        return true;
    b.reset();
    cl_int rc;
    b.value = CreateBuffer(context, flags, bytes, nullptr, &rc);
    if (!b.value)
        return false;
    b.size = bytes;
    b.release = ReleaseMemObject;
    return true;
}
bool Device::write(const Buffer &b, const void *p, std::size_t n, std::size_t offset) {
    if (offset > b.size || n > b.size - offset || EnqueueWriteBuffer(queue, b.value, CL_TRUE, offset, n, p, 0, nullptr, nullptr))
        return false;
    uploaded += n;
    return true;
}
Device::HostMemory::HostMemory(Device &owner,std::size_t size):owner_(owner) {
    if (!owner_.EnqueueMapBuffer || !owner_.EnqueueUnmapMemObject ||
        !owner_.reserve(storage_,size,CL_MEM_READ_WRITE|CL_MEM_ALLOC_HOST_PTR)) return;
    cl_int result=0;
    const auto mapped=owner_.EnqueueMapBuffer(owner_.queue,storage_.value,CL_TRUE,CL_MAP_READ|CL_MAP_WRITE,
                                              0,size,0,nullptr,nullptr,&result);
    if (result==CL_SUCCESS) data_=static_cast<std::uint8_t *>(mapped);
    if (!data_) storage_.reset();
}
Device::HostMemory::~HostMemory() {
    if (data_ && owner_.EnqueueUnmapMemObject(owner_.queue,storage_.value,data_,0,nullptr,nullptr)==CL_SUCCESS)
        owner_.Finish(owner_.queue);
}
bool Device::Upload::start(const Buffer &b,const void *p,std::size_t n) {
    if (active_ || n>b.size || !n || owner_.staging_unavailable) return false;
    if (!owner_.staging) {
        cl_int rc=0;
        owner_.staging=owner_.CreateCommandQueue(owner_.context,owner_.selected_device,0,&rc);
        if (!owner_.staging) {owner_.staging_unavailable=true;return false;}
    }
    if (owner_.Flush(owner_.queue)!=CL_SUCCESS ||
        owner_.EnqueueWriteBuffer(owner_.staging,b.value,CL_FALSE,0,n,p,0,nullptr,nullptr)!=CL_SUCCESS)
        return false;
    active_=true;
    owner_.uploaded+=n;
    // Finish below is the synchronization point even when an implementation
    // defers work until the first explicit wait.
    owner_.Flush(owner_.staging);
    return true;
}
bool Device::Upload::wait() {
    if (!active_) return true;
    active_=false;
    return owner_.Finish(owner_.staging)==CL_SUCCESS;
}
bool Device::read(const Buffer &b, void *p, std::size_t n, std::size_t offset) {
    if (offset > b.size || n > b.size - offset ||
        EnqueueReadBuffer(queue, b.value, CL_TRUE, offset, n, p, 0, nullptr, nullptr))
        return false;
    downloaded += n;
    return true;
}
bool Device::fill(const Buffer &b, cl_uint value, std::size_t n) {
    return n <= b.size &&
           EnqueueFillBuffer(queue, b.value, &value, sizeof(value), 0, n, 0, nullptr, nullptr) == CL_SUCCESS;
}
} // namespace dfa::gpu
