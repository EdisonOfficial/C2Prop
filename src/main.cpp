#include "../compiler/PropCompiler.hpp"
#include "../frontend/ClangFrontend.hpp"
#include "../verifier/Verifier.hpp"
#ifdef C2PROP_ENABLE_PROVER
#include "../prover/Prover.hpp"
#include <charconv>
#include <cstdlib>
#include <optional>
#include <string_view>
#endif

#include <filesystem>
#include <iostream>
#include <string>

namespace fs = std::filesystem;

namespace {

bool isCppSource(const std::string& path) {
    fs::path p(path);
    std::string ext = p.extension().string();
    return ext == ".cpp" || ext == ".cc" || ext == ".cxx";
}

void printUsage() {
    std::cerr << "C2Prop - Formal Verification Framework\n"
              << "Usage:\n"
              << "  c2prop prepare <source.c|source.cpp> --spec <Spec.lean> [--entry <cpp_function>] [--out <bundle_dir>] [--lean-lib <dir>]\n"
              << "  c2prop prove <source.c|source.cpp> --spec <Spec.lean> [--entry <cpp_function>] [--out <bundle_dir>] [--lean-lib <dir>] [--max-repairs <N>]\n"
              << "    --max-repairs overrides C2PROP_MAX_REPAIRS (default 2, 0 for one request)\n"
              << "  c2prop opt-prepare <orig.c> <opt.c> --spec <Spec.lean> [--out <bundle_dir>] [--lean-lib <dir>]\n"
              << "  c2prop check <Proof.lean> [--bundle <bundle_dir>] [--lean-lib <dir>]\n";
}

fs::path defaultRepoRoot(const char* argv0) {
    fs::path exe = fs::weakly_canonical(fs::path(argv0));
    fs::path dir = exe.parent_path();
    if (fs::exists(dir / "lean" / "lean-toolchain")) return dir;
    if (fs::exists(dir.parent_path() / "lean" / "lean-toolchain")) return dir.parent_path();
    return fs::current_path();
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        printUsage();
        return 2;
    }

    const fs::path repoRoot = defaultRepoRoot(argv[0]);
    const std::string cmd = argv[1];

    if (cmd == "prepare" || cmd == "prove") {
        if (argc < 3) {
            printUsage();
            return 2;
        }
        std::string sourcePath = argv[2];
        std::string specPath;
        std::string entryName;
        const char* repairLimit = nullptr;
        std::string outDir = "c2prop_bundle";
        std::string leanLibDir = (repoRoot / "lean").string();

        for (int i = 3; i < argc; ++i) {
            std::string arg = argv[i];
            if (arg == "--spec" && i + 1 < argc) {
                specPath = argv[++i];
            } else if (arg == "--entry" && i + 1 < argc) {
                if (!isCppSource(sourcePath) || !entryName.empty() || !*argv[i + 1]) {
                    std::cerr << "Error: --entry expects one C++ function name\n";
                    return 2;
                }
                entryName = argv[++i];
            } else if (cmd == "prove" && arg == "--max-repairs" && i + 1 < argc && !repairLimit) {
                repairLimit = argv[++i];
            } else if (arg == "--out" && i + 1 < argc) {
                outDir = argv[++i];
            } else if (arg == "--lean-lib" && i + 1 < argc) {
                leanLibDir = argv[++i];
            } else {
                std::cerr << "Unknown or incomplete option: " << arg << "\n";
                printUsage();
                return 2;
            }
        }

        if (specPath.empty()) {
            std::cerr << "Error: --spec <Spec.lean> is required\n";
            return 2;
        }

#ifdef C2PROP_ENABLE_PROVER
        std::optional<c2prop::ApiClient> api;
        unsigned maxRepairs = 2;
        if (cmd == "prove") {
            if (!repairLimit) repairLimit = std::getenv("C2PROP_MAX_REPAIRS");
            if (repairLimit) {
                const auto end = repairLimit + std::string_view(repairLimit).size();
                const auto [ptr, err] = std::from_chars(repairLimit, end, maxRepairs);
                if (err != std::errc{} || ptr != end) {
                    std::cerr << "Error: --max-repairs or C2PROP_MAX_REPAIRS must be a nonnegative integer\n";
                    return 2;
                }
            }
            try {
                api.emplace(c2prop::ApiClient::fromEnvironment());
                if (outDir.empty() || (fs::exists(outDir) &&
                    (!fs::is_directory(outDir) || !fs::is_empty(outDir)))) {
                    std::cerr << "Error: prove requires a new or empty --out directory\n";
                    return 2;
                }
            } catch (const std::exception& e) {
                std::cerr << "Error: " << e.what() << "\n";
                return 2;
            }
        }
        auto finish = [&] {
            return api ? c2prop::prove(*api, repoRoot, outDir, leanLibDir, maxRepairs) : 0;
        };
#else
        if (cmd == "prove") {
            std::cerr << "Error: build with -DC2PROP_ENABLE_PROVER=ON to enable prove\n";
            return 2;
        }
        auto finish = [] { return 0; };
#endif

        if (isCppSource(sourcePath)) {
            auto fe = c2prop::parseCppSourceWithClang(sourcePath);
            if (!fe.ok) {
                if (fe.unsupported) {
                    std::cerr << "REASON: " << fe.errorMessage << "\n";
                    std::cout << "STATUS: UNSUPPORTED\n";
                    return 3;
                }
                std::cerr << "ERROR: " << fe.errorMessage << "\n";
                std::cout << "STATUS: UNKNOWN\n";
                return 1;
            }
            fe.program.entryName = entryName;
            auto cr = c2prop::prepareCppBundle(fe.program, sourcePath, specPath, leanLibDir, outDir);
            if (!cr.ok) {
                std::cerr << "ERROR: " << cr.errorMessage << "\n";
                std::cout << "STATUS: UNKNOWN\n";
                return 1;
            }
            std::cout << "PREPARED: " << outDir << "\n";
            std::cout << "GENERATED: " << cr.generatedLeanPath << "\n";
            std::cout << "MANIFEST: " << cr.manifestPath << "\n";
            std::cout << "LANG: C++17\nFUNCTIONS: " << fe.program.functions.size() << "\n";
            return finish();
        }
        auto fe = c2prop::parseCSourceWithClang(sourcePath);
        if (!fe.ok) {
            if (fe.unsupported) {
                std::cerr << "REASON: " << fe.errorMessage << "\n";
                std::cout << "STATUS: UNSUPPORTED\n";
                return 3;
            }
            std::cerr << "ERROR: " << fe.errorMessage << "\n";
            std::cout << "STATUS: UNKNOWN\n";
            return 1;
        }

        auto cr = c2prop::prepareBundle(fe.function, sourcePath, specPath, leanLibDir, outDir);
        if (!cr.ok) {
            std::cerr << "ERROR: " << cr.errorMessage << "\n";
            std::cout << "STATUS: UNKNOWN\n";
            return 1;
        }

        std::cout << "PREPARED: " << outDir << "\n";
        std::cout << "GENERATED: " << cr.generatedLeanPath << "\n";
        std::cout << "MANIFEST: " << cr.manifestPath << "\n";
        std::cout << "TARGET: " << fe.function.target.targetTriple
                  << " (" << fe.function.target.cStandard
                  << ", unsigned int = " << fe.function.target.unsignedIntBits << "-bit)\n";
        return finish();
    }

    if (cmd == "opt-prepare") {
        if (argc < 4) {
            printUsage();
            return 2;
        }
        std::string origPath = argv[2];
        std::string optPath = argv[3];
        std::string specPath;
        std::string outDir = "c2prop_opt_bundle";
        std::string leanLibDir = (repoRoot / "lean").string();

        for (int i = 4; i < argc; ++i) {
            std::string arg = argv[i];
            if (arg == "--spec" && i + 1 < argc) {
                specPath = argv[++i];
            } else if (arg == "--out" && i + 1 < argc) {
                outDir = argv[++i];
            } else if (arg == "--lean-lib" && i + 1 < argc) {
                leanLibDir = argv[++i];
            } else {
                std::cerr << "Unknown or incomplete option: " << arg << "\n";
                printUsage();
                return 2;
            }
        }

        if (specPath.empty()) {
            std::cerr << "Error: --spec <Spec.lean> is required\n";
            return 2;
        }

        auto feOrig = c2prop::parseCSourceWithClang(origPath);
        if (!feOrig.ok) {
            std::cerr << "REASON (orig): " << feOrig.errorMessage << "\n";
            std::cout << (feOrig.unsupported ? "STATUS: UNSUPPORTED\n" : "STATUS: UNKNOWN\n");
            return feOrig.unsupported ? 3 : 1;
        }
        auto feOpt = c2prop::parseCSourceWithClang(optPath);
        if (!feOpt.ok) {
            std::cerr << "REASON (opt): " << feOpt.errorMessage << "\n";
            std::cout << (feOpt.unsupported ? "STATUS: UNSUPPORTED\n" : "STATUS: UNKNOWN\n");
            return feOpt.unsupported ? 3 : 1;
        }

        auto cr = c2prop::prepareOptBundle(
            feOrig.function, feOpt.function, origPath, optPath, specPath, leanLibDir, outDir);
        if (!cr.ok) {
            std::cerr << "ERROR: " << cr.errorMessage << "\n";
            std::cout << "STATUS: UNKNOWN\n";
            return 1;
        }

        std::cout << "PREPARED_OPT: " << outDir << "\n";
        std::cout << "GENERATED: " << cr.generatedLeanPath << "\n";
        std::cout << "MANIFEST: " << cr.manifestPath << "\n";
        std::cout << "TARGET: " << feOrig.function.target.targetTriple
                  << " (" << feOrig.function.target.cStandard
                  << ", int = " << feOrig.function.target.intBits << "-bit)\n";
        return 0;
    }

    if (cmd == "check") {
        if (argc < 3) {
            printUsage();
            return 2;
        }
        std::string proofPath = fs::weakly_canonical(fs::path(argv[2])).string();
        std::string bundleDir = "c2prop_bundle";
        std::string leanLibDir = (repoRoot / "lean").string();

        for (int i = 3; i < argc; ++i) {
            std::string arg = argv[i];
            if (arg == "--bundle" && i + 1 < argc) {
                bundleDir = argv[++i];
            } else if (arg == "--lean-lib" && i + 1 < argc) {
                leanLibDir = argv[++i];
            } else {
                std::cerr << "Unknown or incomplete option: " << arg << "\n";
                printUsage();
                return 2;
            }
        }

        bundleDir = fs::weakly_canonical(fs::path(bundleDir)).string();
        leanLibDir = fs::weakly_canonical(fs::path(leanLibDir)).string();

        std::string verifyScript = (repoRoot / "verifier" / "verify_proof.sh").string();
        auto res = c2prop::checkProof(verifyScript, bundleDir, leanLibDir, proofPath);
        std::cout << res.rawOutput;
        return (res.verdict == c2prop::Verdict::Verified ||
                res.verdict == c2prop::Verdict::Refuted) ? 0 : 1;
    }

    printUsage();
    return 2;
}
