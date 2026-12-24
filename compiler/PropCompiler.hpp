#pragma once

#include "../frontend/Ast.hpp"

#include <string>

namespace c2prop {

struct CompileResult {
    bool ok = false;
    std::string errorMessage;
    std::string generatedLeanPath;
    std::string manifestPath;
};

std::string emitExprLean(const ExprAst& expr);
std::string emitStmtLean(const StmtAst& stmt);

std::string emitGeneratedLean(const FunctionAst& fn,
                              const std::string& sourceBasename,
                              bool hasPre,
                              bool hasCost = false);

std::string emitOptGeneratedLean(const FunctionAst& origFn,
                                 const FunctionAst& optFn,
                                 const std::string& origBasename,
                                 const std::string& optBasename,
                                 bool hasPre);

CompileResult prepareBundle(const FunctionAst& fn,
                            const std::string& sourcePath,
                            const std::string& specPath,
                            const std::string& leanLibDir,
                            const std::string& outDir);

CompileResult prepareOptBundle(const FunctionAst& origFn,
                               const FunctionAst& optFn,
                               const std::string& origPath,
                               const std::string& optPath,
                               const std::string& specPath,
                               const std::string& leanLibDir,
                               const std::string& outDir);


std::string emitProgExprLean(const ExprAst& expr);
std::string emitProgStmtLean(const StmtAst& stmt);

std::string emitCppGeneratedLean(const ProgramAst& prog,
                                 const std::string& sourceBasename,
                                 bool hasPre,
                                 bool hasCost = false);

CompileResult prepareCppBundle(const ProgramAst& prog,
                               const std::string& sourcePath,
                               const std::string& specPath,
                               const std::string& leanLibDir,
                               const std::string& outDir);

} // namespace c2prop
