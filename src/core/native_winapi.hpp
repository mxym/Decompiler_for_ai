#pragma once
#include "native_call_inputs.hpp"

namespace dfa::native {
// For code which can prove an ordinary transfer to this provider.
// A declaration gives the input layout only. It supplies no facts
// about preservation, the return register or control flow.
CallInputs win64_header_inputs(std::string_view linkage,unsigned outgoing_slots);
CallInputs win64_import_bank(std::string_view linkage);
} // namespace dfa::native
