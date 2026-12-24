#include "Verifier.hpp"

#include <cstdio>
#include <sys/wait.h>

namespace c2prop {
namespace {

std::string shellQuote(const std::string& s) {
    std::string out = "'";
    for (char c : s) {
        if (c == '\'') out += "'\\''";
        else out.push_back(c);
    }
    out.push_back('\'');
    return out;
}

} // namespace

CheckResult checkProof(const std::string& verifyScriptPath,
                       const std::string& bundleDir,
                       const std::string& leanLibDir,
                       const std::string& proofPath) {
    CheckResult res;
    std::string cmd = "env -u BASH_ENV bash " + shellQuote(verifyScriptPath) + " "
                    + shellQuote(bundleDir) + " "
                    + shellQuote(leanLibDir) + " "
                    + shellQuote(proofPath) + " 2>&1";

    FILE* pipe = popen(cmd.c_str(), "r");
    if (!pipe) {
        res.verdict = Verdict::Unknown;
        res.rawOutput = "Failed to execute independent verifier script";
        return res;
    }

    char buf[4096];
    while (size_t n = fread(buf, 1, sizeof(buf), pipe)) {
        res.rawOutput.append(buf, n);
    }
    int status = pclose(pipe);
    int exitCode = WIFEXITED(status) ? WEXITSTATUS(status) : -1;

    if (exitCode == 0 && res.rawOutput.find("STATUS: VERIFIED") != std::string::npos) {
        res.verdict = Verdict::Verified;
    } else if (exitCode == 0 && res.rawOutput.find("STATUS: REFUTED") != std::string::npos) {
        res.verdict = Verdict::Refuted;
    } else {
        res.verdict = Verdict::Unknown;
    }
    return res;
}

} // namespace c2prop
