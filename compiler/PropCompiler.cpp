#include "PropCompiler.hpp"

#include <cctype>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <string_view>
#include <vector>

namespace fs = std::filesystem;

namespace c2prop {
namespace {

std::string readFile(const fs::path& p) {
    std::ifstream ifs(p, std::ios::binary);
    if (!ifs) throw std::runtime_error("Failed to open file: " + p.string());
    std::ostringstream oss;
    oss << ifs.rdbuf();
    return oss.str();
}

void writeFile(const fs::path& p, const std::string& content) {
    std::ofstream ofs(p, std::ios::binary | std::ios::trunc);
    if (!ofs) throw std::runtime_error("Failed to write file: " + p.string());
    ofs << content;
}

std::string trim(std::string s) {
    while (!s.empty() && (s.back() == '\n' || s.back() == '\r' || s.back() == ' ')) s.pop_back();
    while (!s.empty() && (s.front() == ' ' || s.front() == '\t')) s.erase(s.begin());
    return s;
}

std::string shellQuote(const std::string& s) {
    std::string out = "'";
    for (char c : s) {
        if (c == '\'') out += "'\\''";
        else out.push_back(c);
    }
    out.push_back('\'');
    return out;
}

std::string sha256File(const fs::path& p) {
    std::string cmd = "sha256sum " + shellQuote(p.string());
    FILE* pipe = popen(cmd.c_str(), "r");
    if (!pipe) throw std::runtime_error("Failed to invoke sha256sum");
    char buf[256];
    std::string out;
    while (size_t n = fread(buf, 1, sizeof(buf), pipe)) {
        out.append(buf, n);
    }
    int rc = pclose(pipe);
    if (rc != 0 || out.size() < 64) {
        throw std::runtime_error("sha256sum failed for " + p.string());
    }
    return out.substr(0, 64);
}

std::string jsonEscape(const std::string& s) {
    std::string out;
    for (char c : s) {
        switch (c) {
            case '"': out += "\\\""; break;
            case '\\': out += "\\\\"; break;
            case '\n': out += "\\n"; break;
            case '\r': out += "\\r"; break;
            case '\t': out += "\\t"; break;
            default: out.push_back(c); break;
        }
    }
    return out;
}

bool specDefines(const std::string& specContent, const std::string& defName) {
    return specContent.find("def " + defName + " ") != std::string::npos ||
           specContent.find("def " + defName + "(") != std::string::npos ||
           specContent.find("def " + defName + ":") != std::string::npos ||
           specContent.find("abbrev " + defName + " ") != std::string::npos;
}

} // namespace

std::string emitExprLean(const ExprAst& expr) {
    switch (expr.kind) {
        case ExprKind::LitU32:
            return "(.litU32 (" + std::to_string(expr.u32Value) + " : BitVec 32))";
        case ExprKind::LitI32:
            return "(.litI32 (BitVec.ofInt 32 (" + std::to_string(expr.i32Value) + ")))";
        case ExprKind::LitU64:
            return "(.litU64 (" + std::to_string(expr.u64Value) + " : BitVec 64))";
        case ExprKind::LitI64:
            return "(.litI64 (BitVec.ofInt 64 (" + std::to_string(expr.i64Value) + ")))";
        case ExprKind::LitF64:
            return "(.litF64 (" + std::to_string(expr.f64Bits) + " : BitVec 64))";
        case ExprKind::Cast:
            return "(.cast " + cTypeToLean(expr.type) + " " + emitExprLean(*expr.lhs) + ")";
        case ExprKind::Var:
            return "(.var \"" + expr.varName + "\")";
        case ExprKind::Neg:
            return "(.neg " + emitExprLean(*expr.lhs) + ")";
        case ExprKind::Lnot:
            return "(.lnot " + emitExprLean(*expr.lhs) + ")";
        case ExprKind::BitNot:
            return "(.bitNot " + emitExprLean(*expr.lhs) + ")";
        case ExprKind::Add:
            return "(.add " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Sub:
            return "(.sub " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Mul:
            return "(.mul " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Div:
            return "(.div " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Mod:
            return "(.mod " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::BitAnd:
            return "(.bitAnd " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::BitOr:
            return "(.bitOr " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::BitXor:
            return "(.bitXor " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Shl:
            return "(.shl " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Shr:
            return "(.shr " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Eq:
            return "(.eq " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Ne:
            return "(.ne " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Lt:
            return "(.lt " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Le:
            return "(.le " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Gt:
            return "(.gt " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Ge:
            return "(.ge " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Land:
            return "(.land " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Lor:
            return "(.lor " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Cond:
            return "(.cond " + emitExprLean(*expr.condExpr) + " " + emitExprLean(*expr.lhs) + " " + emitExprLean(*expr.rhs) + ")";
        case ExprKind::Index:
            return "(.index \"" + expr.varName + "\" " + emitExprLean(*expr.lhs) + ")";
        case ExprKind::ToBool:
        case ExprKind::Call:
        case ExprKind::MinOp:
        case ExprKind::MaxOp:
        case ExprKind::AbsOp:
        case ExprKind::VecSize:
            throw std::runtime_error("C++17 expression requires emitProgExprLean");
    }
    throw std::runtime_error("Unhandled ExprKind in emitExprLean");
}

std::string emitStmtLean(const StmtAst& stmt) {
    switch (stmt.kind) {
        case StmtKind::Skip:
            return ".skip";
        case StmtKind::Decl:
            if (stmt.expr) {
                return "(.decl " + cTypeToLean(stmt.declType) + " \"" + stmt.varName +
                       "\" (some " + emitExprLean(*stmt.expr) + "))";
            }
            return "(.decl " + cTypeToLean(stmt.declType) + " \"" + stmt.varName + "\" none)";
        case StmtKind::Assign:
            return "(.assign \"" + stmt.varName + "\" " + emitExprLean(*stmt.expr) + ")";
        case StmtKind::ArrayAssign:
            return "(.arrayAssign \"" + stmt.varName + "\" " +
                   emitExprLean(*stmt.expr) + " " + emitExprLean(*stmt.rhsExpr) + ")";
        case StmtKind::Seq:
            return "(.seq " + emitStmtLean(*stmt.first) + " " + emitStmtLean(*stmt.second) + ")";
        case StmtKind::If:
            return "(.ite " + emitExprLean(*stmt.expr) + " " +
                   emitStmtLean(*stmt.first) + " " + emitStmtLean(*stmt.second) + ")";
        case StmtKind::While:
            return "(.whileLoop " + emitExprLean(*stmt.expr) + " " +
                   emitStmtLean(*stmt.first) + ")";
        case StmtKind::DoWhile:
            return "(.doWhile " + emitStmtLean(*stmt.first) + " " +
                   emitExprLean(*stmt.expr) + ")";
        case StmtKind::ForLoop:
            return "(.forLoop " + emitExprLean(*stmt.expr) + " " +
                   emitStmtLean(*stmt.first) + " " + emitStmtLean(*stmt.second) + ")";
        case StmtKind::Return:
            return "(.ret " + emitExprLean(*stmt.expr) + ")";
        case StmtKind::Break:
            return ".brk";
        case StmtKind::Continue:
            return ".cont";
        case StmtKind::ReturnVoid:
            return ".retVoid";
        default:
            throw std::runtime_error("C++17 statement requires emitProgStmtLean");
    }
    return "";
}

std::string emitGeneratedLean(const FunctionAst& fn,
                              const std::string& sourceBasename,
                              bool hasPre) {
    std::ostringstream out;
    out << "-- AUTO-GENERATED BY C2Prop Proposition Compiler. DO NOT EDIT.\n";
    out << "-- Source: " << sourceBasename << "\n";
    out << "-- C Standard: " << fn.target.cStandard << "\n";
    out << "-- Target: " << fn.target.targetTriple
        << " (int = " << fn.target.intBits << "-bit, unsigned int = "
        << fn.target.unsignedIntBits << "-bit)\n";
    out << "-- Aliasing Model: distinct array parameters are disjoint by construction\n";
    out << "import C2Prop\n";
    out << "import Spec\n\n";
    out << "namespace C2Prop.Generated\n\n";

    out << "def compiled : C2Prop.CFunc := {\n";
    out << "  name := \"" << fn.name << "\"\n";
    out << "  retType := " << cTypeToLean(fn.retType) << "\n";
    out << "  params := [";
    for (size_t i = 0; i < fn.params.size(); ++i) {
        if (i > 0) out << ", ";
        out << "(\"" << fn.params[i].name << "\", " << cTypeToLean(fn.params[i].type) << ")";
    }
    out << "]\n";
    out << "  body := " << emitStmtLean(*fn.body) << "\n";
    out << "}\n\n";

    std::string preFn = fn.name + "Pre";
    std::string specFn = fn.name + "Spec";

    out << "def obligation : Prop :=\n";
    out << "  ∀ ";
    for (size_t i = 0; i < fn.params.size(); ++i) {
        if (i > 0) out << " ";
        out << "(" << fn.params[i].name << " : " << cTypeToLeanType(fn.params[i].type) << ")";
    }
    out << ",\n";
    if (hasPre) {
        out << "    " << preFn;
        for (const auto& p : fn.params) out << " " << p.name;
        out << " →\n";
    }
    if (fn.retType == CTypeKind::Void) {
        out << "    ∃ (envOut : C2Prop.Env) (cost : Nat),\n";
        out << "      C2Prop.ExecVoid compiled [";
        for (size_t i = 0; i < fn.params.size(); ++i) {
            if (i > 0) out << ", ";
            out << "(" << cTypeToLean(fn.params[i].type) << " " << fn.params[i].name << ")";
        }
        out << "] envOut cost ∧\n";
        out << "      " << specFn;
        for (const auto& p : fn.params) out << " " << p.name;
        out << " envOut";
        out << "\n\n";
    } else {
        out << "    ∃ (out : C2Prop.Val) (cost : Nat),\n";
        out << "      C2Prop.Exec compiled [";
        for (size_t i = 0; i < fn.params.size(); ++i) {
            if (i > 0) out << ", ";
            out << "(" << cTypeToLean(fn.params[i].type) << " " << fn.params[i].name << ")";
        }
        out << "] out cost ∧\n";
        if (fn.retType == CTypeKind::U32) {
            out << "      out.toBitVec.toNat = " << specFn;
            for (const auto& p : fn.params) out << " " << p.name;
        } else if (fn.retType == CTypeKind::U64) {
            out << "      out.toBitVec64.toNat = " << specFn;
            for (const auto& p : fn.params) out << " " << p.name;
        } else if (fn.retType == CTypeKind::I64) {
            out << "      out.toBitVec64.toInt = " << specFn;
            for (const auto& p : fn.params) out << " " << p.name;
        } else if (fn.retType == CTypeKind::F64) {
            out << "      " << specFn;
            for (const auto& p : fn.params) out << " " << p.name;
            out << " out.toBitVec64";
        } else {
            out << "      out.toBitVec.toInt = " << specFn;
            for (const auto& p : fn.params) out << " " << p.name;
        }
        out << "\n\n";
    }
    out << "end C2Prop.Generated\n";
    return out.str();
}

CompileResult prepareBundle(const FunctionAst& fn,
                            const std::string& sourcePath,
                            const std::string& specPath,
                            const std::string& leanLibDir,
                            const std::string& outDir) {
    CompileResult res;
    try {
        fs::path out(outDir);
        fs::create_directories(out);

        fs::path src(sourcePath);
        fs::path spec(specPath);
        fs::path libDir(leanLibDir);

        if (!fs::exists(src)) throw std::runtime_error("Source file not found: " + src.string());
        if (!fs::exists(spec)) throw std::runtime_error("Spec file not found: " + spec.string());
        if (!fs::exists(libDir / "lean-toolchain")) {
            throw std::runtime_error("Lean semantic library not found at: " + libDir.string());
        }

        fs::path dstSrc = out / "source.c";
        fs::path dstSpec = out / "Spec.lean";
        fs::path dstGen = out / "Generated.lean";
        fs::path dstManifest = out / "manifest.json";

        fs::copy_file(src, dstSrc, fs::copy_options::overwrite_existing);
        fs::copy_file(spec, dstSpec, fs::copy_options::overwrite_existing);

        std::string specContent = readFile(dstSpec);
        bool hasPre = specDefines(specContent, fn.name + "Pre");

        std::string genLean = emitGeneratedLean(fn, src.filename().string(), hasPre);
        writeFile(dstGen, genLean);

        std::string toolchain = trim(readFile(libDir / "lean-toolchain"));

        std::vector<std::pair<std::string, std::string>> libHashes;
        for (const auto& rel : {"lean-toolchain", "lakefile.toml", "C2Prop.lean",
                                "C2Prop/Integer.lean", "C2Prop/Syntax.lean",
                                "C2Prop/Semantics.lean", "C2Prop/CppCall.lean", "C2Prop/ProofLib.lean"}) {
            fs::path f = libDir / rel;
            if (!fs::exists(f)) {
                throw std::runtime_error("Missing semantic library file: " + f.string());
            }
            libHashes.emplace_back(rel, sha256File(f));
        }

        bool hasArrayParam = false;
        for (const auto& p : fn.params) {
            if (isArrayType(p.type)) hasArrayParam = true;
        }

        std::ostringstream m;
        m << "{\n";
        m << "  \"schema_version\": \"3.0\",\n";
        m << "  \"c_standard\": \"" << jsonEscape(fn.target.cStandard) << "\",\n";
        m << "  \"target\": \"" << jsonEscape(fn.target.targetTriple) << "\",\n";
        m << "  \"int_bits\": " << fn.target.intBits << ",\n";
        m << "  \"unsigned_int_bits\": " << fn.target.unsignedIntBits << ",\n";
        m << "  \"aliasing_model\": \"" << (hasArrayParam ? "disjoint_array_parameters" : "no_arrays") << "\",\n";
        m << "  \"function_name\": \"" << jsonEscape(fn.name) << "\",\n";
        m << "  \"has_precondition\": " << (hasPre ? "true" : "false") << ",\n";
        m << "  \"lean_toolchain\": \"" << jsonEscape(toolchain) << "\",\n";
        m << "  \"clang_version\": \"" << jsonEscape(fn.target.clangVersion) << "\",\n";
        m << "  \"bundle_hashes\": {\n";
        m << "    \"source.c\": \"" << sha256File(dstSrc) << "\",\n";
        m << "    \"Spec.lean\": \"" << sha256File(dstSpec) << "\",\n";
        m << "    \"Generated.lean\": \"" << sha256File(dstGen) << "\"\n";
        m << "  },\n";
        m << "  \"semantic_lib_hashes\": {\n";
        for (size_t i = 0; i < libHashes.size(); ++i) {
            m << "    \"" << libHashes[i].first << "\": \"" << libHashes[i].second << "\"";
            if (i + 1 < libHashes.size()) m << ",";
            m << "\n";
        }
        m << "  }\n";
        m << "}\n";

        writeFile(dstManifest, m.str());

        res.ok = true;
        res.generatedLeanPath = dstGen.string();
        res.manifestPath = dstManifest.string();
        return res;
    } catch (const std::exception& e) {
        res.errorMessage = e.what();
        return res;
    }
}


std::string emitOptGeneratedLean(const FunctionAst& origFn,
                                 const FunctionAst& optFn,
                                 const std::string& origBasename,
                                 const std::string& optBasename,
                                 bool hasPre) {
    std::ostringstream out;
    out << "-- AUTO-GENERATED BY C2Prop Optimization Compiler (ProofOpt). DO NOT EDIT.\n";
    out << "-- Original: " << origBasename << "\n";
    out << "-- Optimized: " << optBasename << "\n";
    out << "-- C Standard: " << origFn.target.cStandard << "\n";
    out << "-- Target: " << origFn.target.targetTriple
        << " (int = " << origFn.target.intBits << "-bit, unsigned int = "
        << origFn.target.unsignedIntBits << "-bit)\n";
    out << "-- Aliasing Model: distinct array parameters are disjoint by construction\n";
    out << "import C2Prop\n";
    out << "import Spec\n\n";
    out << "namespace C2Prop.Generated\n\n";

    auto emitFunc = [&](const std::string& defName, const FunctionAst& fn) {
        out << "def " << defName << " : C2Prop.CFunc := {\n";
        out << "  name := \"" << fn.name << "\"\n";
        out << "  retType := " << cTypeToLean(fn.retType) << "\n";
        out << "  params := [";
        for (size_t i = 0; i < fn.params.size(); ++i) {
            if (i > 0) out << ", ";
            out << "(\"" << fn.params[i].name << "\", " << cTypeToLean(fn.params[i].type) << ")";
        }
        out << "]\n";
        out << "  body := " << emitStmtLean(*fn.body) << "\n";
        out << "}\n\n";
    };

    emitFunc("compiledOrig", origFn);
    emitFunc("compiledOpt", optFn);

    std::string preFn = origFn.name + "Pre";
    out << "def obligation : Prop :=\n";
    out << "  ∀ ";
    for (size_t i = 0; i < origFn.params.size(); ++i) {
        if (i > 0) out << " ";
        out << "(" << origFn.params[i].name << " : " << cTypeToLeanType(origFn.params[i].type) << ")";
    }
    out << ",\n";
    if (hasPre) {
        out << "    " << preFn;
        for (const auto& p : origFn.params) out << " " << p.name;
        out << " →\n";
    }
    std::ostringstream args;
    args << "[";
    for (size_t i = 0; i < origFn.params.size(); ++i) {
        if (i > 0) args << ", ";
        args << "(" << cTypeToLean(origFn.params[i].type) << " " << origFn.params[i].name << ")";
    }
    args << "]";

    if (origFn.retType == CTypeKind::Void) {
        out << "    ∃ (env1 env2 : C2Prop.Env) (c1 c2 : Nat),\n";
        out << "      C2Prop.ExecVoid compiledOrig " << args.str() << " env1 c1 ∧\n";
        out << "      C2Prop.ExecVoid compiledOpt " << args.str() << " env2 c2 ∧\n";
        out << "      env1.lookup \"a\" = env2.lookup \"a\"\n\n";
    } else {
        out << "    ∃ (out : C2Prop.Val) (c1 c2 : Nat),\n";
        out << "      C2Prop.Exec compiledOrig " << args.str() << " out c1 ∧\n";
        out << "      C2Prop.Exec compiledOpt " << args.str() << " out c2\n\n";
    }
    out << "end C2Prop.Generated\n";
    return out.str();
}

CompileResult prepareOptBundle(const FunctionAst& origFn,
                               const FunctionAst& optFn,
                               const std::string& origPath,
                               const std::string& optPath,
                               const std::string& specPath,
                               const std::string& leanLibDir,
                               const std::string& outDir) {
    CompileResult res;
    try {
        if (origFn.name != optFn.name) {
            throw std::runtime_error("Function name mismatch: " + origFn.name + " vs " + optFn.name);
        }
        if (origFn.retType != optFn.retType) {
            throw std::runtime_error("Return type mismatch between orig and opt");
        }
        if (origFn.params.size() != optFn.params.size()) {
            throw std::runtime_error("Parameter count mismatch between orig and opt");
        }
        for (size_t i = 0; i < origFn.params.size(); ++i) {
            if (origFn.params[i].type != optFn.params[i].type ||
                origFn.params[i].name != optFn.params[i].name) {
                throw std::runtime_error("Parameter signature mismatch at index " + std::to_string(i));
            }
        }

        fs::path out(outDir);
        fs::create_directories(out);

        fs::path srcOrig(origPath);
        fs::path srcOpt(optPath);
        fs::path spec(specPath);
        fs::path libDir(leanLibDir);

        if (!fs::exists(srcOrig)) throw std::runtime_error("Original C file not found: " + srcOrig.string());
        if (!fs::exists(srcOpt)) throw std::runtime_error("Optimized C file not found: " + srcOpt.string());
        if (!fs::exists(spec)) throw std::runtime_error("Spec/Pre file not found: " + spec.string());
        if (!fs::exists(libDir / "lean-toolchain")) {
            throw std::runtime_error("Lean semantic library not found at: " + libDir.string());
        }

        fs::path dstOrig = out / "orig.c";
        fs::path dstOpt = out / "opt.c";
        fs::path dstSpec = out / "Spec.lean";
        fs::path dstGen = out / "Generated.lean";
        fs::path dstManifest = out / "manifest.json";

        fs::copy_file(srcOrig, dstOrig, fs::copy_options::overwrite_existing);
        fs::copy_file(srcOpt, dstOpt, fs::copy_options::overwrite_existing);
        fs::copy_file(spec, dstSpec, fs::copy_options::overwrite_existing);

        std::string specContent = readFile(dstSpec);
        bool hasPre = specDefines(specContent, origFn.name + "Pre");

        std::string gen = emitOptGeneratedLean(
            origFn, optFn, srcOrig.filename().string(), srcOpt.filename().string(), hasPre);
        writeFile(dstGen, gen);

        std::string toolchain = trim(readFile(libDir / "lean-toolchain"));
        std::string clangVer = origFn.target.clangVersion;

        std::ostringstream man;
        man << "{\n";
        man << "  \"schema_version\": \"3.1\",\n";
        man << "  \"mode\": \"proofopt\",\n";
        man << "  \"c_standard\": \"" << origFn.target.cStandard << "\",\n";
        man << "  \"target\": \"" << origFn.target.targetTriple << "\",\n";
        man << "  \"int_bits\": " << origFn.target.intBits << ",\n";
        man << "  \"unsigned_int_bits\": " << origFn.target.unsignedIntBits << ",\n";
        man << "  \"aliasing_model\": \"disjoint_array_parameters\",\n";
        man << "  \"function_name\": \"" << origFn.name << "\",\n";
        man << "  \"has_precondition\": " << (hasPre ? "true" : "false") << ",\n";
        man << "  \"lean_toolchain\": \"" << toolchain << "\",\n";
        man << "  \"clang_version\": \"" << clangVer << "\",\n";
        man << "  \"bundle_hashes\": {\n";
        man << "    \"orig.c\": \"" << sha256File(dstOrig) << "\",\n";
        man << "    \"opt.c\": \"" << sha256File(dstOpt) << "\",\n";
        man << "    \"Spec.lean\": \"" << sha256File(dstSpec) << "\",\n";
        man << "    \"Generated.lean\": \"" << sha256File(dstGen) << "\"\n";
        man << "  },\n";
        man << "  \"semantic_lib_hashes\": {\n";
        const std::vector<std::string> libFiles = {
            "lean-toolchain",
            "lakefile.toml",
            "C2Prop.lean",
            "C2Prop/Integer.lean",
            "C2Prop/Syntax.lean",
            "C2Prop/Semantics.lean",
            "C2Prop/CppCall.lean",
            "C2Prop/ProofLib.lean"
        };
        for (size_t i = 0; i < libFiles.size(); ++i) {
            fs::path lf = libDir / libFiles[i];
            if (!fs::exists(lf)) {
                throw std::runtime_error("Missing semantic library file: " + lf.string());
            }
            man << "    \"" << libFiles[i] << "\": \"" << sha256File(lf) << "\""
                << (i + 1 < libFiles.size() ? "," : "") << "\n";
        }
        man << "  }\n";
        man << "}\n";
        writeFile(dstManifest, man.str());

        res.ok = true;
        res.generatedLeanPath = dstGen.string();
        res.manifestPath = dstManifest.string();
    } catch (const std::exception& e) {
        res.ok = false;
        res.errorMessage = e.what();
    }
    return res;
}


std::string emitProgExprLean(const ExprAst& expr) {
    switch (expr.kind) {
        case ExprKind::LitU32:
            return "(.litU32 (BitVec.ofNat 32 " + std::to_string(expr.u32Value) + "))";
        case ExprKind::LitI32:
            return "(.litI32 (BitVec.ofInt 32 (" + std::to_string(expr.i32Value) + ")))";
        case ExprKind::LitU64:
            return "(.litU64 (BitVec.ofNat 64 " + std::to_string(expr.u64Value) + "))";
        case ExprKind::LitI64:
            return "(.litI64 (BitVec.ofInt 64 (" + std::to_string(expr.i64Value) + ")))";
        case ExprKind::LitF64:
            return "(.litF64 (BitVec.ofNat 64 " + std::to_string(expr.u64Value) + "))";
        case ExprKind::Var:
            return "(.var \"" + expr.varName + "\")";
        case ExprKind::Cast:
            return "(.cast " + cTypeToLean(expr.type) + " " + emitProgExprLean(*expr.lhs) + ")";
        case ExprKind::Neg:
            return "(.neg " + emitProgExprLean(*expr.lhs) + ")";
        case ExprKind::ToBool:
            return "(.toBool " + emitProgExprLean(*expr.lhs) + ")";
        case ExprKind::Lnot:
            return "(.lnot " + emitProgExprLean(*expr.lhs) + ")";
        case ExprKind::BitNot:
            return "(.bitNot " + emitProgExprLean(*expr.lhs) + ")";
        case ExprKind::Add:
            return "(.bin .add " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Sub:
            return "(.bin .sub " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Mul:
            return "(.bin .mul " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Div:
            return "(.bin .div " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Mod:
            return "(.bin .mod " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::BitAnd:
            return "(.bin .bitAnd " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::BitOr:
            return "(.bin .bitOr " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::BitXor:
            return "(.bin .bitXor " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Shl:
            return "(.bin .shl " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Shr:
            return "(.bin .shr " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Eq:
            return "(.cmp .eq " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Ne:
            return "(.cmp .ne " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Lt:
            return "(.cmp .lt " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Le:
            return "(.cmp .le " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Gt:
            return "(.cmp .gt " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Ge:
            return "(.cmp .ge " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Land:
            return "(.land " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Lor:
            return "(.lor " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::Index:
            return "(.index \"" + expr.varName + "\" " + emitProgExprLean(*expr.lhs) + ")";
        case ExprKind::Cond:
            return "(.cond " + emitProgExprLean(*expr.condExpr) + " " +
                   emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::MinOp:
            return "(.minOp " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::MaxOp:
            return "(.maxOp " + emitProgExprLean(*expr.lhs) + " " + emitProgExprLean(*expr.rhs) + ")";
        case ExprKind::AbsOp:
            return "(.absOp " + emitProgExprLean(*expr.lhs) + ")";
        case ExprKind::VecSize:
            return "(.vecSize \"" + expr.varName + "\")";
        case ExprKind::Call: {
            std::ostringstream oss;
            oss << "(.call \"" << expr.callName << "\" [";
            for (size_t i = 0; i < expr.args.size(); ++i) {
                if (i > 0) oss << ", ";
                oss << emitProgExprLean(*expr.args[i]);
            }
            oss << "])";
            return oss.str();
        }
    }
    return "(.litI32 0)";
}

std::string emitProgStmtLean(const StmtAst& stmt) {
    switch (stmt.kind) {
        case StmtKind::Skip:
            return ".skip";
        case StmtKind::Decl:
            if (stmt.expr) {
                return "(.decl " + cTypeToLean(stmt.declType) + " \"" + stmt.varName +
                       "\" (some " + emitProgExprLean(*stmt.expr) + "))";
            }
            return "(.decl " + cTypeToLean(stmt.declType) + " \"" + stmt.varName + "\" none)";
        case StmtKind::Assign:
            return "(.assign \"" + stmt.varName + "\" " + emitProgExprLean(*stmt.expr) + ")";
        case StmtKind::ArrayAssign:
            return "(.arrayAssign \"" + stmt.varName + "\" " +
                   emitProgExprLean(*stmt.expr) + " " + emitProgExprLean(*stmt.rhsExpr) + ")";
        case StmtKind::Seq:
            return "(.seq " + emitProgStmtLean(*stmt.first) + " " + emitProgStmtLean(*stmt.second) + ")";
        case StmtKind::If:
            return "(.ite " + emitProgExprLean(*stmt.expr) + " " +
                   emitProgStmtLean(*stmt.first) + " " + emitProgStmtLean(*stmt.second) + ")";
        case StmtKind::While:
            return "(.whileLoop " + emitProgExprLean(*stmt.expr) + " " +
                   emitProgStmtLean(*stmt.first) + ")";
        case StmtKind::DoWhile:
            return "(.doWhile " + emitProgStmtLean(*stmt.first) + " " +
                   emitProgExprLean(*stmt.expr) + ")";
        case StmtKind::ForLoop:
            return "(.forLoop " + emitProgExprLean(*stmt.expr) + " " +
                   emitProgStmtLean(*stmt.first) + " " + emitProgStmtLean(*stmt.second) + ")";
        case StmtKind::Break:
            return ".brk";
        case StmtKind::Continue:
            return ".cont";
        case StmtKind::Return:
            return "(.ret " + emitProgExprLean(*stmt.expr) + ")";
        case StmtKind::ReturnVoid:
            return ".retVoid";
        case StmtKind::SwapVar:
            return "(.swapVar \"" + stmt.varName + "\" \"" + stmt.otherVarName + "\")";
        case StmtKind::SwapElem:
            return "(.swapElem \"" + stmt.varName + "\" " +
                   emitProgExprLean(*stmt.expr) + " " + emitProgExprLean(*stmt.rhsExpr) + ")";
        case StmtKind::VecPush:
            return "(.vecPush \"" + stmt.varName + "\" " + emitProgExprLean(*stmt.expr) + ")";
        case StmtKind::VecPop:
            return "(.vecPop \"" + stmt.varName + "\")";
        case StmtKind::VecReverse:
            return "(.vecReverse \"" + stmt.varName + "\")";
        case StmtKind::CallVoid: {
            std::ostringstream oss;
            oss << "(.callVoid \"" << stmt.callName << "\" [";
            for (size_t i = 0; i < stmt.args.size(); ++i) {
                if (i > 0) oss << ", ";
                oss << emitProgExprLean(*stmt.args[i]);
            }
            oss << "])";
            return oss.str();
        }
    }
    return ".skip";
}

namespace {

// Find conventional def/abbrev names in Spec.lean. Ignore examples in Lean
// comments and strings when choosing which function to verify.
std::set<std::string> cppSpecNames(std::string_view code) {
    std::set<std::string> names;
    bool afterDef = false;
    while (!code.empty()) {
        if (code.starts_with("--")) {
            code.remove_prefix(code.substr(0, code.find('\n')).size());
        } else if (code.starts_with("/-")) {
            unsigned depth = 1;
            code.remove_prefix(2);
            while (!code.empty() && depth) {
                if (code.starts_with("/-")) { ++depth; code.remove_prefix(2); }
                else if (code.starts_with("-/")) { --depth; code.remove_prefix(2); }
                else code.remove_prefix(1);
            }
        } else if (code.front() == '"') {
            afterDef = false;
            code.remove_prefix(1);
            while (!code.empty()) {
                char c = code.front();
                code.remove_prefix(1);
                if (c == '"') break;
                if (c == '\\' && !code.empty()) code.remove_prefix(1);
            }
        } else if (std::isspace(static_cast<unsigned char>(code.front()))) {
            code.remove_prefix(1);
        } else {
            size_t n = 0;
            while (n < code.size() && (std::isalnum(static_cast<unsigned char>(code[n])) ||
                   code[n] == '_' || code[n] == '\'' || code[n] == '.' || code[n] == '?' || code[n] == '!')) ++n;
            auto token = code.substr(0, n);
            if (afterDef && n) names.emplace(token);
            afterDef = token == "def" || token == "abbrev";
            code.remove_prefix(n ? n : 1);
        }
    }
    return names;
}

const FunctionAst& cppEntry(const ProgramAst& prog, const std::set<std::string>& names) {
    if (!prog.entryName.empty()) {
        for (const auto& fn : prog.functions) {
            if (fn.name == prog.entryName) return fn;
        }
        throw std::runtime_error("Unknown C++ entry function: " + prog.entryName);
    }
    if (prog.functions.size() == 1) return prog.functions.front();
    const FunctionAst* entry = nullptr;
    for (const auto& fn : prog.functions) {
        if (!names.contains(fn.name + "Spec")) continue;
        if (entry) throw std::runtime_error("Multiple C++ functions have specifications; select one with --entry");
        entry = &fn;
    }
    if (!entry) throw std::runtime_error("Cannot infer C++ entry from Spec.lean; specify --entry");
    return *entry;
}

std::string emitCppProgram(const ProgramAst& prog, const FunctionAst& entry,
                           const std::string& sourceBasename, bool hasPre, bool hasPost) {
    std::ostringstream out;
    out << "-- Auto-generated by C2Prop (C++17 OI/CP mode) from " << sourceBasename << "\n";
    out << "import C2Prop\nimport Spec\n\nnamespace C2Prop.Generated\n\n";

    out << "def compiledProg : C2Prop.CProg := [\n";
    for (size_t fi = 0; fi < prog.functions.size(); ++fi) {
        const auto& fn = prog.functions[fi];
        out << "  {\n";
        out << "    name := \"" << fn.name << "\"\n";
        out << "    retType := " << cTypeToLean(fn.retType) << "\n";
        out << "    params := [";
        for (size_t i = 0; i < fn.params.size(); ++i) {
            if (i > 0) out << ", ";
            out << "(\"" << fn.params[i].name << "\", " << cTypeToLean(fn.params[i].type) << ")";
        }
        out << "]\n";
        out << "    refs := [";
        bool firstRef = true;
        for (const auto& p : fn.params) {
            if (p.passing == Passing::Value) continue;
            if (!firstRef) out << ", ";
            out << "\"" << p.name << "\"";
            firstRef = false;
        }
        out << "]\n";
        out << "    body := " << emitProgStmtLean(*fn.body) << "\n";
        out << "  }";
        if (fi + 1 < prog.functions.size()) out << ",";
        out << "\n";
    }
    out << "]\n\n";

    const auto& fn = entry;
    std::string args;
    std::string values;
    std::string vars;
    std::string links;
    std::map<std::string, size_t> refCounts;
    for (const auto& p : fn.params) {
        if (p.passing != Passing::Value) ++refCounts[p.refType];
    }
    for (const auto& p : fn.params) {
        const std::string value = "(" + (p.isBool ? "C2Prop.boolToI32" : cTypeToLean(p.type)) + " " + p.name + ")";
        args += " " + p.name;
        if (!values.empty()) values += ", ";
        values += value;
        if (p.passing != Passing::Value && refCounts.at(p.refType) > 1) {
            if (!links.empty()) { vars += ", "; links += ", "; }
            vars += "(\"" + p.name + "\", " + value + ")";
            links += "(\"" + p.name + "\", \"" + p.refType + ":\" ++ loc' \"" + p.name + "\")";
        }
    }

    out << "def obligation : Prop :=\n";
    if (!fn.params.empty()) {
        out << "  ∀";
        for (const auto& p : fn.params) {
            out << " (" << p.name << " : " << (p.isBool ? "Bool" : cTypeToLeanType(p.type)) << ")";
        }
        out << ",\n";
    }
    if (hasPre) out << "    " << fn.name << "Pre" << args << " →\n";
    // Quantify over sharing as well as separate objects at an external entry.
    if (!links.empty()) {
        out << "    ∀ (loc' : String → String),\n"
            << "    C2Prop.validRefs [" << vars << "] [" << links << "] →\n";
    }
    const bool isVoid = fn.retType == CTypeKind::Void;
    out << "    ∃ " << (isVoid ? "" : "(out' : C2Prop.Val) ")
        << "(frame' : C2Prop.ProgFrame) (cost' : Nat),\n"
        << "      C2Prop.ExecProgCall compiledProg \"" << fn.name << "\" [" << values
        << "] [" << links << "] " << (isVoid ? ".unit" : "out'") << " frame' cost' ∧\n      ";
    const std::string spec = fn.name + "Spec" + args;
    if (isVoid) out << spec << " frame'.snapshot";
    else if (fn.returnsBool) out << "out' = C2Prop.boolToI32 (" << spec << ")";
    else if (fn.retType == CTypeKind::U32) out << "out'.toBitVec.toNat = " << spec;
    else if (fn.retType == CTypeKind::U64) out << "out'.toBitVec64.toNat = " << spec;
    else if (fn.retType == CTypeKind::I64) out << "out'.toBitVec64.toInt = " << spec;
    else if (fn.retType == CTypeKind::F64) out << spec << " out'.toBitVec64";
    else out << "out'.toBitVec.toInt = " << spec;
    if (hasPost) out << " ∧\n      " << fn.name << "Post" << args << " frame'.snapshot";
    out << "\n\n";
    out << "end C2Prop.Generated\n";
    return out.str();
}

} // namespace

std::string emitCppGeneratedLean(const ProgramAst& prog,
                                 const std::string& sourceBasename,
                                 bool hasPre, bool hasPost) {
    return emitCppProgram(prog, cppEntry(prog, {}), sourceBasename, hasPre, hasPost);
}

CompileResult prepareCppBundle(const ProgramAst& prog,
                               const std::string& sourcePath,
                               const std::string& specPath,
                               const std::string& leanLibDir,
                               const std::string& outDir) {
    CompileResult res;
    try {
        fs::path out(outDir);
        fs::path src(sourcePath);
        fs::path spec(specPath);
        fs::path libDir(leanLibDir);
        const auto specContent = readFile(spec);
        const auto names = cppSpecNames(specContent);
        const auto& entry = cppEntry(prog, names);
        const bool hasPre = names.contains(entry.name + "Pre");
        const bool hasPost = names.contains(entry.name + "Post");

        fs::create_directories(out);
        fs::path dstSrc = out / "source.cpp";
        fs::path dstSpec = out / "Spec.lean";
        fs::path dstGen = out / "Generated.lean";
        fs::path dstManifest = out / "manifest.json";

        fs::copy_file(src, dstSrc, fs::copy_options::overwrite_existing);
        writeFile(dstSpec, specContent);

        std::string genLean = emitCppProgram(prog, entry, src.filename().string(), hasPre, hasPost);
        writeFile(dstGen, genLean);

        std::string toolchain = trim(readFile(libDir / "lean-toolchain"));
        std::vector<std::pair<std::string, std::string>> libHashes;
        for (const auto& rel : {"lean-toolchain", "lakefile.toml", "C2Prop.lean",
                                "C2Prop/Integer.lean", "C2Prop/Int64.lean", "C2Prop/Float.lean",
                                "C2Prop/FloatError.lean", "C2Prop/Syntax.lean",
                                "C2Prop/Semantics.lean", "C2Prop/CppCall.lean", "C2Prop/ProofLib.lean"}) {
            fs::path f = libDir / rel;
            libHashes.emplace_back(rel, sha256File(f));
        }

        std::ostringstream m;
        m << "{\n";
        m << "  \"schema_version\": \"3.2\",\n";
        m << "  \"c_standard\": \"c++17\",\n";
        m << "  \"target\": \"" << jsonEscape(prog.target.targetTriple) << "\",\n";
        m << "  \"function_name\": \"" << jsonEscape(entry.name) << "\",\n";
        m << "  \"function_count\": " << prog.functions.size() << ",\n";
        m << "  \"has_precondition\": " << (hasPre ? "true" : "false") << ",\n";
        m << "  \"has_postcondition\": " << (hasPost ? "true" : "false") << ",\n";
        m << "  \"lean_toolchain\": \"" << jsonEscape(toolchain) << "\",\n";
        m << "  \"bundle_hashes\": {\n";
        m << "    \"source.cpp\": \"" << sha256File(dstSrc) << "\",\n";
        m << "    \"Spec.lean\": \"" << sha256File(dstSpec) << "\",\n";
        m << "    \"Generated.lean\": \"" << sha256File(dstGen) << "\"\n";
        m << "  },\n";
        m << "  \"semantic_lib_hashes\": {\n";
        for (size_t i = 0; i < libHashes.size(); ++i) {
            m << "    \"" << libHashes[i].first << "\": \"" << libHashes[i].second << "\"";
            if (i + 1 < libHashes.size()) m << ",";
            m << "\n";
        }
        m << "  }\n}\n";
        writeFile(dstManifest, m.str());

        res.ok = true;
        res.generatedLeanPath = dstGen.string();
        res.manifestPath = dstManifest.string();
    } catch (const std::exception& e) {
        res.errorMessage = e.what();
    }
    return res;
}

} // namespace c2prop
