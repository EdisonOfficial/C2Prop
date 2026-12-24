#pragma once

#include <string>

namespace c2prop {

enum class Verdict {
    Verified,
    Refuted,
    Unknown,
};

struct CheckResult {
    Verdict verdict = Verdict::Unknown;
    std::string rawOutput;
};

CheckResult checkProof(const std::string& verifyScriptPath,
                       const std::string& bundleDir,
                       const std::string& leanLibDir,
                       const std::string& proofPath);

} // namespace c2prop
