#pragma once
#include <atomic>
#include "dfa/gpu.hpp"
#define CL_TARGET_OPENCL_VERSION 120
#include <CL/cl.h>
#include <array>
#include <cstdint>
#include <span>
#include <string>
#include <utility>

namespace dfa::gpu {
enum class Task : unsigned { Search, Decode, Reverse, Pages, Guards, Tail, Many, Count };

class Buffer {
public:
    Buffer() = default;
    ~Buffer() { reset(); }
    Buffer(const Buffer &) = delete;
    Buffer &operator=(const Buffer &) = delete;
    Buffer(Buffer &&other) noexcept { *this = std::move(other); }
    Buffer &operator=(Buffer &&other) noexcept {
        if (this != &other) {
            reset();
            value = std::exchange(other.value, nullptr);
            release = other.release;
            size = std::exchange(other.size, 0);
        }
        return *this;
    }
    void reset() {
        if (value)
            release(std::exchange(value, nullptr));
        size = 0;
    }
    cl_mem value = nullptr;
    std::size_t size = 0;

private:
    friend class Device;
    decltype(&clReleaseMemObject) release = nullptr;
};

// Each calling thread owns its kernels, execution queue and optional
// upload queue. Search buffers stay on the same OpenCL context.
class Device {
public:
    // Initialize on the first eligible request. Auto falls back if the driver is unavailable.
    static Device *get(GpuMode mode,bool initialize_auto=true);
    // The caller can process the current work on its CPU while the driver
    // opens. Forced GPU mode still waits and propagates driver errors.
    static Device *poll(GpuMode mode,bool start_auto);
    static bool preparing();
    ~Device();
    bool reserve(Buffer &buffer, std::size_t bytes, cl_mem_flags flags);
    bool write(const Buffer &buffer, const void *data, std::size_t bytes, std::size_t offset = 0);
    // An optional driver-backed host allocation for repeated direct file
    // reads. Its mapped address is the source of writes to other buffers.
    // No kernel or copy command refers to the mapped storage itself.
    class HostMemory {
        Device &owner_;
        Buffer storage_;
        std::uint8_t *data_=nullptr;
    public:
        HostMemory(Device &owner,std::size_t size);
        HostMemory(const HostMemory &)=delete;
        HostMemory &operator=(const HostMemory &)=delete;
        ~HostMemory();
        std::uint8_t *data() const {return data_;}
    };
    // A second in-order queue stages the next search tile while the first
    // kernel runs. Destruction also waits on early returns and exceptions so
    // OpenCL can never read a borrowed host buffer after it has been reused.
    class Upload {
        Device &owner_;
        bool active_=false;
    public:
        explicit Upload(Device &owner):owner_(owner) {}
        Upload(const Upload &)=delete;
        Upload &operator=(const Upload &)=delete;
        ~Upload() { wait(); }
        bool start(const Buffer &buffer,const void *data,std::size_t bytes);
        bool wait();
    };
    bool read(const Buffer &buffer, void *data, std::size_t bytes, std::size_t offset = 0);
    bool fill(const Buffer &buffer, cl_uint value, std::size_t bytes);
    template <class... Args> bool run(Task task, std::size_t workers, const Args &...args) {
        const auto i = static_cast<unsigned>(task);
        cl_uint n = 0;
        auto set = [&](const auto &arg) { return SetKernelArg(kernels[i], n++, sizeof(arg), &arg) == CL_SUCCESS; };
        if (!(set(args) && ...) ||
            EnqueueNDRangeKernel(queue, kernels[i], 1, nullptr, &workers, task == Task::Tail ? &workers : nullptr, 0,
                                 nullptr, nullptr) != CL_SUCCESS)
            return false;
        ++calls[i];
        return true;
    }
    std::uint64_t resident_budget = 0;
    std::uint64_t completed_pages = 0;

private:
    explicit Device(const std::atomic_bool *closing = nullptr);
    void *library = nullptr;
    cl_context context = nullptr;
    cl_command_queue queue = nullptr;
    cl_device_id selected_device = nullptr;
    cl_command_queue staging = nullptr;
    bool staging_unavailable=false;
    cl_program program = nullptr;
    static constexpr auto count = static_cast<unsigned>(Task::Count);
    std::array<cl_kernel, count> kernels{};
    std::array<std::uint64_t, count> calls{};
    std::uint64_t uploaded = 0, downloaded = 0;
    std::uint64_t max_allocation = 0;
    std::string name, error;
    bool trace = false;
#define DFA_CL_PROC(f) decltype(&cl##f) f = nullptr
    DFA_CL_PROC(GetPlatformIDs);
    DFA_CL_PROC(GetDeviceIDs);
    DFA_CL_PROC(GetDeviceInfo);
    DFA_CL_PROC(CreateContext);
    DFA_CL_PROC(CreateCommandQueue);
    DFA_CL_PROC(CreateProgramWithSource);
    DFA_CL_PROC(BuildProgram);
    DFA_CL_PROC(GetProgramBuildInfo);
    DFA_CL_PROC(CreateKernel);
    DFA_CL_PROC(CreateBuffer);
    DFA_CL_PROC(SetKernelArg);
    DFA_CL_PROC(EnqueueNDRangeKernel);
    DFA_CL_PROC(EnqueueReadBuffer);
    DFA_CL_PROC(EnqueueWriteBuffer);
    DFA_CL_PROC(EnqueueMapBuffer);
    DFA_CL_PROC(EnqueueUnmapMemObject);
    DFA_CL_PROC(EnqueueFillBuffer);
    DFA_CL_PROC(Flush);
    DFA_CL_PROC(Finish);
    DFA_CL_PROC(ReleaseMemObject);
    DFA_CL_PROC(ReleaseKernel);
    DFA_CL_PROC(ReleaseProgram);
    DFA_CL_PROC(ReleaseCommandQueue);
    DFA_CL_PROC(ReleaseContext);
#undef DFA_CL_PROC
};
} // namespace dfa::gpu
