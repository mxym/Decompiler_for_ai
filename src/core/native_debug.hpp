#pragma once
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <vector>

namespace dfa::native {
struct Image;

class DebugTypes {
public:
    struct Variable { std::string type,name; };
    struct Member {
        std::string record;
        std::uint32_t offset;
        Variable field;
        std::uint32_t record_bytes=0;
        // Nonzero for a contiguous fixed array. The field's type then
        // describes one element, and offset addresses its first element.
        std::uint32_t array_count=0;
    };
    // A local and a zero-based parameter occupy the same physical register
    // throughout [begin,end). Only a fully covered instruction can use it.
    struct Alias {
        std::string local,record;
        std::uint32_t argument,begin,end;
        std::string reg;
    };
    struct Function {
        std::uint32_t entry;
        Variable result;
        std::vector<Variable> parameters;
        std::vector<Member> members;
        std::vector<Alias> aliases;
    };
    explicit DebugTypes(const Image &image);
    ~DebugTypes();
    std::optional<Function> lookup(const Image &image,std::uint32_t entry);

private:
    struct State;
    std::unique_ptr<State> state;
};
} // namespace dfa::native
