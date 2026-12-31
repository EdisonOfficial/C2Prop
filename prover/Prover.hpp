#pragma once

#include "ApiClient.hpp"

#include <filesystem>

namespace c2prop {

// Run once on a freshly prepared bundle. Only the independent checker assigns a verdict.
int prove(const ApiClient& api, const std::filesystem::path& repoRoot,
          const std::filesystem::path& bundle, const std::filesystem::path& leanLib);

} // namespace c2prop
