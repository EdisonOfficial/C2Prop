#pragma once

#include <string>
#include <string_view>

namespace c2prop {

// Repair ranges refer to the original, one-based line numbers in this input.
std::string numberedProof(std::string_view proof);
std::string extractProof(std::string_view reply, std::string_view previous = {});

} // namespace c2prop
