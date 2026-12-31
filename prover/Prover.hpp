#pragma once

#include "ApiClient.hpp"

#include <filesystem>

namespace c2prop {

// The initial request is separate from the repair budget. Only the checker assigns a verdict.
int prove(const ApiClient& api, const std::filesystem::path& repoRoot,
          const std::filesystem::path& bundle, const std::filesystem::path& leanLib,
          unsigned maxRepairs);

} // namespace c2prop
