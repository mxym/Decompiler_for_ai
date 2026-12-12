#pragma once
#include "native_debug.hpp"
#include <filesystem>

namespace dfa::native {
// Optional local CodeView metadata. A matching PDB only affects presentation.
class PdbTypes {
public:
    PdbTypes(const Image &image,const std::filesystem::path &input);
    ~PdbTypes();
    std::optional<DebugTypes::Function> lookup(const Image &image,std::uint32_t entry);

private:
    struct State;
    std::unique_ptr<State> state;
};
} // namespace dfa::native
