#pragma once
#include "native_debug.hpp"
#include <filesystem>
#include <string_view>

namespace dfa::native {
// Optional local CodeView metadata. A matching PDB only affects presentation.
class PdbTypes {
public:
    PdbTypes(const Image &image,const std::filesystem::path &input);
    ~PdbTypes();
    std::optional<DebugTypes::Function> lookup(const Image &image,std::uint32_t entry);
    static bool valid_name(std::string_view name);

private:
    struct State;
    std::unique_ptr<State> state;
};
} // namespace dfa::native
