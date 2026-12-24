#pragma once

#include "Ast.hpp"

#include <string>

namespace c2prop {

struct FrontendResult {
    bool ok = false;
    bool unsupported = false;
    std::string errorMessage;
    FunctionAst function;
};

struct CppFrontendResult {
    bool ok = false;
    bool unsupported = false;
    std::string errorMessage;
    ProgramAst program;
};

FrontendResult parseCSourceWithClang(const std::string& sourcePath,
                                     const TargetConfig& target = {});

CppFrontendResult parseCppSourceWithClang(const std::string& sourcePath,
                                          const TargetConfig& target = {});

} // namespace c2prop
