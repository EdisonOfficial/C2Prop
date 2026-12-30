#include "ClangFrontend.hpp"
#include "Json.hpp"

#include <cstdio>
#include <functional>
#include <limits>
#include <map>
#include <sstream>
#include <stdexcept>
#include <sys/wait.h>

namespace c2prop {
namespace {

struct CppUnsupportedError : std::runtime_error {
    using std::runtime_error::runtime_error;
};

std::string shellQuote(const std::string& s) {
    std::string out = "'";
    for (char c : s) {
        if (c == '\'') out += "'\\''";
        else out.push_back(c);
    }
    out.push_back('\'');
    return out;
}

struct CmdOutput {
    int exitCode = -1;
    std::string output;
};

CmdOutput runCmd(const std::string& cmd) {
    CmdOutput res;
    FILE* pipe = popen(cmd.c_str(), "r");
    if (!pipe) {
        res.exitCode = -1;
        res.output = "Failed to spawn command: " + cmd;
        return res;
    }
    char buf[4096];
    while (size_t n = fread(buf, 1, sizeof(buf), pipe)) {
        res.output.append(buf, n);
    }
    int status = pclose(pipe);
    res.exitCode = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
    return res;
}

std::string getQualType(const JsonValue& node) {
    if (!node.hasKey("type") || !node.at("type").isObject()) return "";
    return node.at("type").getStringOr("qualType");
}

std::string stripCvRef(std::string qt) {
    auto trim = [](std::string& s) {
        while (!s.empty() && (s.front() == ' ' || s.front() == '\t')) s.erase(s.begin());
        while (!s.empty() && (s.back() == ' ' || s.back() == '\t')) s.pop_back();
    };
    trim(qt);
    // Strip trailing &, &&
    while (!qt.empty() && qt.back() == '&') {
        qt.pop_back();
        trim(qt);
    }
    // Strip leading const
    if (qt.rfind("const ", 0) == 0) {
        qt = qt.substr(6);
        trim(qt);
    }
    return qt;
}

bool parseScalarCppType(const std::string& raw, CTypeKind& out) {
    std::string qt = stripCvRef(raw);
    if (qt == "unsigned int" || qt == "uint32_t") { out = CTypeKind::U32; return true; }
    if (qt == "int" || qt == "int32_t" || qt == "bool") { out = CTypeKind::I32; return true; }
    if (qt == "unsigned long long" || qt == "unsigned long long int" ||
        qt == "unsigned long" || qt == "unsigned long int" || qt == "uint64_t" ||
        qt == "size_t" || qt == "std::size_t") {
        out = CTypeKind::U64;
        return true;
    }
    if (qt == "long long" || qt == "long long int" ||
        qt == "long" || qt == "long int" || qt == "int64_t") {
        out = CTypeKind::I64;
        return true;
    }
    if (qt == "double") { out = CTypeKind::F64; return true; }
    return false;
}

bool parseParamCppType(const std::string& raw, CTypeKind& out) {
    if (parseScalarCppType(raw, out)) return true;
    std::string qt = stripCvRef(raw);
    if (qt == "int *" || qt == "const int *") { out = CTypeKind::ArrI32; return true; }
    if (qt == "unsigned int *" || qt == "const unsigned int *") { out = CTypeKind::ArrU32; return true; }
    if (qt == "long long *" || qt == "const long long *" || qt == "int64_t *" || qt == "const int64_t *") {
        out = CTypeKind::ArrI64; return true;
    }
    if (qt == "unsigned long long *" || qt == "const unsigned long long *" ||
        qt == "uint64_t *" || qt == "const uint64_t *") {
        out = CTypeKind::ArrU64; return true;
    }
    if (qt == "double *" || qt == "const double *") { out = CTypeKind::ArrF64; return true; }

    // std::vector<T> (with optional allocator arg)
    if (qt.find("vector<int>") != std::string::npos || qt.find("vector<int,") != std::string::npos ||
        qt.find("vector<int32_t>") != std::string::npos) {
        out = CTypeKind::ArrI32; return true;
    }
    if (qt.find("vector<unsigned int>") != std::string::npos || qt.find("vector<uint32_t>") != std::string::npos) {
        out = CTypeKind::ArrU32; return true;
    }
    if (qt.find("vector<long long>") != std::string::npos || qt.find("vector<int64_t>") != std::string::npos) {
        out = CTypeKind::ArrI64; return true;
    }
    if (qt.find("vector<unsigned long long>") != std::string::npos || qt.find("vector<uint64_t>") != std::string::npos) {
        out = CTypeKind::ArrU64; return true;
    }
    if (qt.find("vector<double>") != std::string::npos) {
        out = CTypeKind::ArrF64; return true;
    }
    return false;
}

bool parseRetCppType(const std::string& raw, CTypeKind& out) {
    if (stripCvRef(raw) == "void") { out = CTypeKind::Void; return true; }
    return parseParamCppType(raw, out);
}



CTypeKind elemTypeOf(CTypeKind t) {
    switch (t) {
        case CTypeKind::ArrU32: return CTypeKind::U32;
        case CTypeKind::ArrI32: return CTypeKind::I32;
        case CTypeKind::ArrU64: return CTypeKind::U64;
        case CTypeKind::ArrI64: return CTypeKind::I64;
        case CTypeKind::ArrF64: return CTypeKind::F64;
        default: throw CppUnsupportedError("Indexing non-vector/array type");
    }
}

const JsonValue& unwrapExpr(const JsonValue& node) {
    const JsonValue* cur = &node;
    while (cur->isObject()) {
        std::string kind = cur->getStringOr("kind");
        if ((kind == "ParenExpr" || kind == "ImplicitCastExpr" ||
             kind == "MaterializeTemporaryExpr" || kind == "ExprWithCleanups" ||
             kind == "CXXBindTemporaryExpr" || kind == "FullExpr") &&
            cur->hasKey("inner") && cur->at("inner").isArray() &&
            !cur->at("inner").asArray().empty()) {
            // Preserve casts only when we inspect them in translateExpr
            if (kind == "ImplicitCastExpr") {
                std::string ck = cur->getStringOr("castKind");
                if (ck == "NoOp" || ck == "LValueToRValue" || ck == "FunctionToPointerDecay" ||
                    ck == "ArrayToPointerDecay" || ck == "DerivedToBase") {
                    cur = &cur->at("inner").asArray()[0];
                    continue;
                }
                break;
            }
            cur = &cur->at("inner").asArray()[0];
            continue;
        }
        break;
    }
    return *cur;
}

const JsonValue& stripAllWrappers(const JsonValue& node) {
    const JsonValue* cur = &node;
    while (cur->isObject()) {
        std::string kind = cur->getStringOr("kind");
        if ((kind == "ParenExpr" || kind == "ImplicitCastExpr" ||
             kind == "MaterializeTemporaryExpr" || kind == "ExprWithCleanups" ||
             kind == "CXXBindTemporaryExpr" || kind == "FullExpr") &&
            cur->hasKey("inner") && cur->at("inner").isArray() &&
            !cur->at("inner").asArray().empty()) {
            cur = &cur->at("inner").asArray()[0];
            continue;
        }
        break;
    }
    return *cur;
}

std::string getCalleeName(const JsonValue& callExpr) {
    if (!callExpr.hasKey("inner") || !callExpr.at("inner").isArray() ||
        callExpr.at("inner").asArray().empty()) {
        return "";
    }
    const JsonValue& callee = stripAllWrappers(callExpr.at("inner").asArray()[0]);
    if (callee.getStringOr("kind") == "DeclRefExpr" && callee.hasKey("referencedDecl")) {
        return callee.at("referencedDecl").getStringOr("name");
    }
    if (callee.getStringOr("kind") == "MemberExpr") {
        return callee.getStringOr("name");
    }
    return "";
}

using Scope = std::map<std::string, CTypeKind>;
using FuncSigMap = std::map<std::string, CTypeKind>;

// The vector operations in the IR refer to a named container, not a view
// or a temporary returned by another call.
std::string vectorReceiver(const JsonValue& call, const Scope& scope) {
    const auto& member = stripAllWrappers(call.at("inner").asArray().at(0));
    if (member.getStringOr("kind") == "MemberExpr" && member.hasKey("inner") &&
        member.at("inner").asArray().size() == 1) {
        const auto& object = stripAllWrappers(member.at("inner").asArray().front());
        if (object.getStringOr("kind") == "DeclRefExpr") {
            const auto name = object.at("referencedDecl").getStringOr("name");
            auto it = scope.find(name);
            if (it != scope.end() && isArrayType(it->second)) return name;
        }
    }
    throw CppUnsupportedError("Expected a named vector for " + getCalleeName(call));
}

int64_t parseIntLiteralValue(const JsonValue& node) {
    std::string vs = node.getStringOr("value");
    if (vs.empty()) throw CppUnsupportedError("Empty integer literal");
    return std::stoll(vs);
}

std::unique_ptr<ExprAst> translateCppExpr(const JsonValue& rawNode,
                                          const Scope& scope,
                                          const FuncSigMap& funcRets) {
    const JsonValue& node = unwrapExpr(rawNode);
    std::string kind = node.getStringOr("kind");

    if (kind == "IntegerLiteral") {
        CTypeKind ty = CTypeKind::I32;
        parseScalarCppType(getQualType(node), ty);
        int64_t v = parseIntLiteralValue(node);
        if (ty == CTypeKind::U32) return ExprAst::makeLitU32(static_cast<uint32_t>(v));
        if (ty == CTypeKind::U64) return ExprAst::makeLitU64(static_cast<uint64_t>(v));
        if (ty == CTypeKind::I64) return ExprAst::makeLitI64(v);
        return ExprAst::makeLitI32(static_cast<int32_t>(v));
    }

    if (kind == "CXXBoolLiteralExpr") {
        bool bv = node.hasKey("value") && node.at("value").isBool() && node.at("value").asBool();
        return ExprAst::makeLitI32(bv ? 1 : 0);
    }

    if (kind == "FloatingLiteral") {
        std::string vs = node.getStringOr("value");
        double d = std::stod(vs);
        uint64_t bits = 0;
        static_assert(sizeof(bits) == sizeof(d));
        char* bp = reinterpret_cast<char*>(&bits);
        const char* dp = reinterpret_cast<const char*>(&d);
        for (size_t i = 0; i < sizeof(d); ++i) bp[i] = dp[i];
        return ExprAst::makeLitF64Bits(bits);
    }

    if (kind == "DeclRefExpr") {
        std::string name = node.at("referencedDecl").getStringOr("name");
        auto it = scope.find(name);
        if (it == scope.end()) {
            throw CppUnsupportedError("Unknown variable in C++ expr: " + name);
        }
        return ExprAst::makeVar(name, it->second);
    }

    if (kind == "ImplicitCastExpr" || kind == "CStyleCastExpr" || kind == "CXXStaticCastExpr") {
        std::string ck = node.getStringOr("castKind");
        const auto& inner = node.at("inner").asArray();
        if (inner.empty()) throw CppUnsupportedError("Empty cast expr");
        if (ck == "NoOp" || ck == "LValueToRValue" || ck == "FunctionToPointerDecay" ||
            ck == "ArrayToPointerDecay") {
            return translateCppExpr(inner[0], scope, funcRets);
        }
        CTypeKind toTy = CTypeKind::I32;
        if (!parseScalarCppType(getQualType(node), toTy)) {
            return translateCppExpr(inner[0], scope, funcRets);
        }
        auto op = translateCppExpr(inner[0], scope, funcRets);
        if (op->type == toTy) return op;
        return ExprAst::makeCast(toTy, std::move(op));
    }

    if (kind == "UnaryOperator") {
        std::string op = node.getStringOr("opcode");
        auto operand = translateCppExpr(node.at("inner").asArray()[0], scope, funcRets);
        CTypeKind ty = operand->type;
        if (op == "-") return ExprAst::makeNeg(std::move(operand), ty);
        if (op == "+") return operand;
        if (op == "!") return ExprAst::makeUnary(ExprKind::Lnot, std::move(operand), CTypeKind::I32);
        if (op == "~") return ExprAst::makeUnary(ExprKind::BitNot, std::move(operand), ty);
        throw CppUnsupportedError("Unsupported C++ unary operator: " + op);
    }

    if (kind == "BinaryOperator") {
        std::string op = node.getStringOr("opcode");
        const auto& inner = node.at("inner").asArray();
        auto lhs = translateCppExpr(inner[0], scope, funcRets);
        auto rhs = translateCppExpr(inner[1], scope, funcRets);
        CTypeKind ty = CTypeKind::I32;
        if (!parseScalarCppType(getQualType(node), ty)) ty = lhs->type;

        if (op == "+") return ExprAst::makeBinary(ExprKind::Add, ty, std::move(lhs), std::move(rhs));
        if (op == "-") return ExprAst::makeBinary(ExprKind::Sub, ty, std::move(lhs), std::move(rhs));
        if (op == "*") return ExprAst::makeBinary(ExprKind::Mul, ty, std::move(lhs), std::move(rhs));
        if (op == "/") return ExprAst::makeBinary(ExprKind::Div, ty, std::move(lhs), std::move(rhs));
        if (op == "%") return ExprAst::makeBinary(ExprKind::Mod, ty, std::move(lhs), std::move(rhs));
        if (op == "&") return ExprAst::makeBinary(ExprKind::BitAnd, ty, std::move(lhs), std::move(rhs));
        if (op == "|") return ExprAst::makeBinary(ExprKind::BitOr, ty, std::move(lhs), std::move(rhs));
        if (op == "^") return ExprAst::makeBinary(ExprKind::BitXor, ty, std::move(lhs), std::move(rhs));
        if (op == "<<") return ExprAst::makeBinary(ExprKind::Shl, ty, std::move(lhs), std::move(rhs));
        if (op == ">>") return ExprAst::makeBinary(ExprKind::Shr, ty, std::move(lhs), std::move(rhs));
        if (op == "==") return ExprAst::makeBinary(ExprKind::Eq, CTypeKind::I32, std::move(lhs), std::move(rhs));
        if (op == "!=") return ExprAst::makeBinary(ExprKind::Ne, CTypeKind::I32, std::move(lhs), std::move(rhs));
        if (op == "<") return ExprAst::makeBinary(ExprKind::Lt, CTypeKind::I32, std::move(lhs), std::move(rhs));
        if (op == "<=") return ExprAst::makeBinary(ExprKind::Le, CTypeKind::I32, std::move(lhs), std::move(rhs));
        if (op == ">") return ExprAst::makeBinary(ExprKind::Gt, CTypeKind::I32, std::move(lhs), std::move(rhs));
        if (op == ">=") return ExprAst::makeBinary(ExprKind::Ge, CTypeKind::I32, std::move(lhs), std::move(rhs));
        if (op == "&&") return ExprAst::makeBinary(ExprKind::Land, CTypeKind::I32, std::move(lhs), std::move(rhs));
        if (op == "||") return ExprAst::makeBinary(ExprKind::Lor, CTypeKind::I32, std::move(lhs), std::move(rhs));
        throw CppUnsupportedError("Unsupported C++ binary operator: " + op);
    }

    if (kind == "ConditionalOperator") {
        const auto& inner = node.at("inner").asArray();
        auto c = translateCppExpr(inner[0], scope, funcRets);
        auto t = translateCppExpr(inner[1], scope, funcRets);
        auto f = translateCppExpr(inner[2], scope, funcRets);
        CTypeKind resTy = t->type;
        parseScalarCppType(getQualType(node), resTy);
        return ExprAst::makeCond(resTy, std::move(c), std::move(t), std::move(f));
    }

    if (kind == "ArraySubscriptExpr") {
        const auto& inner = node.at("inner").asArray();
        const JsonValue& base = stripAllWrappers(inner[0]);
        std::string arrName = base.at("referencedDecl").getStringOr("name");
        auto it = scope.find(arrName);
        if (it == scope.end() || !isArrayType(it->second)) {
            throw CppUnsupportedError("Subscript on non-array variable: " + arrName);
        }
        auto idx = translateCppExpr(inner[1], scope, funcRets);
        return ExprAst::makeIndex(arrName, elemTypeOf(it->second), std::move(idx));
    }

    // vector::operator[](i)
    if (kind == "CXXOperatorCallExpr") {
        const auto& inner = node.at("inner").asArray();
        std::string opName = getCalleeName(node);
        if (opName == "operator[]" && inner.size() == 3) {
            const JsonValue& base = stripAllWrappers(inner[1]);
            std::string arrName = base.at("referencedDecl").getStringOr("name");
            auto it = scope.find(arrName);
            if (it == scope.end() || !isArrayType(it->second)) {
                throw CppUnsupportedError("operator[] on non-vector: " + arrName);
            }
            auto idx = translateCppExpr(inner[2], scope, funcRets);
            return ExprAst::makeIndex(arrName, elemTypeOf(it->second), std::move(idx));
        }
        throw CppUnsupportedError("Unsupported C++ operator call: " + opName);
    }

    // v.size()
    if (kind == "CXXMemberCallExpr") {
        const auto& inner = node.at("inner").asArray();
        std::string method = getCalleeName(node);
        if (method == "size" && inner.size() == 1) {
            return ExprAst::makeVecSize(vectorReceiver(node, scope));
        }
        throw CppUnsupportedError("Unsupported C++ member call in expr: " + method);
    }

    // Function calls & std::min / std::max / std::abs
    if (kind == "CallExpr") {
        const auto& inner = node.at("inner").asArray();
        std::string fn = getCalleeName(node);
        if ((fn == "min" || fn == "max") && inner.size() == 3) {
            auto l = translateCppExpr(inner[1], scope, funcRets);
            auto r = translateCppExpr(inner[2], scope, funcRets);
            CTypeKind ty = l->type;
            return (fn == "min") ? ExprAst::makeMin(ty, std::move(l), std::move(r))
                                 : ExprAst::makeMax(ty, std::move(l), std::move(r));
        }
        if (fn == "abs" && inner.size() == 2) {
            auto op = translateCppExpr(inner[1], scope, funcRets);
            CTypeKind ty = op->type;
            return ExprAst::makeAbs(ty, std::move(op));
        }
        auto it = funcRets.find(fn);
        if (it == funcRets.end() || it->second == CTypeKind::Void) {
            throw CppUnsupportedError("Unsupported/unknown function call in expr: " + fn);
        }
        std::vector<std::unique_ptr<ExprAst>> args;
        for (size_t i = 1; i < inner.size(); ++i) {
            args.push_back(translateCppExpr(inner[i], scope, funcRets));
        }
        return ExprAst::makeCall(fn, it->second, std::move(args));
    }

    throw CppUnsupportedError("Unsupported C++ expression kind: " + kind);
}

std::unique_ptr<StmtAst> translateCppStmt(const JsonValue& node,
                                          Scope& scope,
                                          const FuncSigMap& funcRets) {
    std::string kind = node.getStringOr("kind");

    // Clang wraps calls such as v.push_back(x + y) for the temporary argument.
    // Only transparent wrappers can be lowered to the enclosed statement.
    if (kind == "ExprWithCleanups") {
        if (node.getBoolOr("cleanupsHaveSideEffects") || !node.hasKey("inner") ||
            !node.at("inner").isArray() || node.at("inner").asArray().size() != 1) {
            throw CppUnsupportedError("Unsupported C++ temporary cleanup");
        }
        return translateCppStmt(node.at("inner").asArray().front(), scope, funcRets);
    }

    if (kind == "NullStmt") return StmtAst::makeSkip();

    if (kind == "CompoundStmt") {
        Scope innerScope = scope;
        std::unique_ptr<StmtAst> acc = StmtAst::makeSkip();
        if (node.hasKey("inner") && node.at("inner").isArray()) {
            for (const auto& s : node.at("inner").asArray()) {
                auto ts = translateCppStmt(s, innerScope, funcRets);
                if (acc->kind == StmtKind::Skip) acc = std::move(ts);
                else if (ts->kind != StmtKind::Skip) acc = StmtAst::makeSeq(std::move(acc), std::move(ts));
            }
        }
        return acc;
    }

    if (kind == "DeclStmt") {
        std::unique_ptr<StmtAst> acc = StmtAst::makeSkip();
        if (node.hasKey("inner") && node.at("inner").isArray()) {
            for (const auto& d : node.at("inner").asArray()) {
                if (d.getStringOr("kind") != "VarDecl") continue;
                std::string name = d.getStringOr("name");
                CTypeKind ty = CTypeKind::I32;
                if (!parseParamCppType(getQualType(d), ty)) {
                    throw CppUnsupportedError("Unsupported C++ local variable type: " + getQualType(d));
                }
                scope[name] = ty;
                std::unique_ptr<ExprAst> init;
                if (d.hasKey("inner") && d.at("inner").isArray() && !d.at("inner").asArray().empty()) {
                    init = translateCppExpr(d.at("inner").asArray()[0], scope, funcRets);
                }
                auto ds = StmtAst::makeDecl(ty, name, std::move(init));
                if (acc->kind == StmtKind::Skip) acc = std::move(ds);
                else acc = StmtAst::makeSeq(std::move(acc), std::move(ds));
            }
        }
        return acc;
    }

    if (kind == "ReturnStmt") {
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().empty()) {
            return StmtAst::makeReturnVoid();
        }
        return StmtAst::makeReturn(translateCppExpr(node.at("inner").asArray()[0], scope, funcRets));
    }

    if (kind == "BreakStmt") return StmtAst::makeBreak();
    if (kind == "ContinueStmt") return StmtAst::makeContinue();

    if (kind == "IfStmt") {
        const auto& inner = node.at("inner").asArray();
        auto cond = translateCppExpr(inner[0], scope, funcRets);
        Scope thenScope = scope;
        auto thenB = translateCppStmt(inner[1], thenScope, funcRets);
        std::unique_ptr<StmtAst> elseB = StmtAst::makeSkip();
        if (inner.size() >= 3 && inner[2].isObject()) {
            Scope elseScope = scope;
            elseB = translateCppStmt(inner[2], elseScope, funcRets);
        }
        return StmtAst::makeIf(std::move(cond), std::move(thenB), std::move(elseB));
    }

    if (kind == "WhileStmt") {
        const auto& inner = node.at("inner").asArray();
        auto cond = translateCppExpr(inner[0], scope, funcRets);
        Scope bodyScope = scope;
        auto body = translateCppStmt(inner[1], bodyScope, funcRets);
        return StmtAst::makeWhile(std::move(cond), std::move(body));
    }

    if (kind == "DoStmt") {
        const auto& inner = node.at("inner").asArray();
        Scope bodyScope = scope;
        auto body = translateCppStmt(inner[0], bodyScope, funcRets);
        auto cond = translateCppExpr(inner[1], scope, funcRets);
        return StmtAst::makeDoWhile(std::move(body), std::move(cond));
    }

    if (kind == "ForStmt") {
        const auto& inner = node.at("inner").asArray();
        Scope loopScope = scope;
        std::unique_ptr<StmtAst> init = StmtAst::makeSkip();
        if (inner.size() > 0 && inner[0].isObject()) {
            init = translateCppStmt(inner[0], loopScope, funcRets);
        }
        // Clang AST ForStmt inner layout: [init, condVar, cond, inc, body]
        std::unique_ptr<ExprAst> cond = ExprAst::makeLitI32(1);
        if (inner.size() > 2 && inner[2].isObject()) {
            cond = translateCppExpr(inner[2], loopScope, funcRets);
        }
        std::unique_ptr<StmtAst> step = StmtAst::makeSkip();
        if (inner.size() > 3 && inner[3].isObject()) {
            step = translateCppStmt(inner[3], loopScope, funcRets);
        }
        std::unique_ptr<StmtAst> body = StmtAst::makeSkip();
        if (inner.size() > 4 && inner[4].isObject()) {
            Scope bScope = loopScope;
            body = translateCppStmt(inner[4], bScope, funcRets);
        }
        auto loop = StmtAst::makeForLoop(std::move(cond), std::move(body), std::move(step));
        if (init->kind == StmtKind::Skip) return loop;
        return StmtAst::makeSeq(std::move(init), std::move(loop));
    }

    // Assignment / compound assignment
    if (kind == "BinaryOperator" || kind == "CompoundAssignOperator") {
        std::string op = node.getStringOr("opcode");
        const auto& inner = node.at("inner").asArray();
        const JsonValue& lhs = stripAllWrappers(inner[0]);
        auto rhs = translateCppExpr(inner[1], scope, funcRets);

        if (op == "=") {
            if (lhs.getStringOr("kind") == "ArraySubscriptExpr") {
                const auto& li = lhs.at("inner").asArray();
                std::string arrName = stripAllWrappers(li[0]).at("referencedDecl").getStringOr("name");
                auto idx = translateCppExpr(li[1], scope, funcRets);
                return StmtAst::makeArrayAssign(arrName, std::move(idx), std::move(rhs));
            }
            if (lhs.getStringOr("kind") == "CXXOperatorCallExpr" && getCalleeName(lhs) == "operator[]") {
                const auto& li = lhs.at("inner").asArray();
                std::string arrName = stripAllWrappers(li[1]).at("referencedDecl").getStringOr("name");
                auto idx = translateCppExpr(li[2], scope, funcRets);
                return StmtAst::makeArrayAssign(arrName, std::move(idx), std::move(rhs));
            }
            std::string name = lhs.at("referencedDecl").getStringOr("name");
            return StmtAst::makeAssign(name, std::move(rhs));
        }

        // Compound assignment: x += rhs  -->  x = x + rhs
        ExprKind ek = ExprKind::Add;
        if (op == "+=") ek = ExprKind::Add;
        else if (op == "-=") ek = ExprKind::Sub;
        else if (op == "*=") ek = ExprKind::Mul;
        else if (op == "/=") ek = ExprKind::Div;
        else if (op == "%=") ek = ExprKind::Mod;
        else if (op == "&=") ek = ExprKind::BitAnd;
        else if (op == "|=") ek = ExprKind::BitOr;
        else if (op == "^=") ek = ExprKind::BitXor;
        else if (op == "<<=") ek = ExprKind::Shl;
        else if (op == ">>=") ek = ExprKind::Shr;
        else throw CppUnsupportedError("Unsupported compound assignment: " + op);

        if (lhs.getStringOr("kind") == "DeclRefExpr") {
            std::string name = lhs.at("referencedDecl").getStringOr("name");
            CTypeKind ty = scope.at(name);
            return StmtAst::makeAssign(name, ExprAst::makeBinary(ek, ty, ExprAst::makeVar(name, ty), std::move(rhs)));
        }
        throw CppUnsupportedError("Unsupported compound assignment target");
    }

    // ++x / x++ / --x / x--
    if (kind == "UnaryOperator") {
        std::string op = node.getStringOr("opcode");
        if (op == "++" || op == "--") {
            const JsonValue& target = stripAllWrappers(node.at("inner").asArray()[0]);
            std::string name = target.at("referencedDecl").getStringOr("name");
            CTypeKind ty = scope.at(name);
            ExprKind ek = (op == "++") ? ExprKind::Add : ExprKind::Sub;
            auto one = (ty == CTypeKind::U32) ? ExprAst::makeLitU32(1)
                     : (ty == CTypeKind::U64) ? ExprAst::makeLitU64(1)
                     : (ty == CTypeKind::I64) ? ExprAst::makeLitI64(1)
                                              : ExprAst::makeLitI32(1);
            return StmtAst::makeAssign(name, ExprAst::makeBinary(ek, ty, ExprAst::makeVar(name, ty), std::move(one)));
        }
        throw CppUnsupportedError("Unsupported C++ unary stmt: " + op);
    }

    // v.push_back(x) / v.pop_back()
    if (kind == "CXXMemberCallExpr") {
        const auto& inner = node.at("inner").asArray();
        std::string method = getCalleeName(node);
        if (method == "push_back" && inner.size() == 2) {
            return StmtAst::makeVecPush(vectorReceiver(node, scope), translateCppExpr(inner[1], scope, funcRets));
        }
        if (method == "pop_back" && inner.size() == 1) {
            return StmtAst::makeVecPop(vectorReceiver(node, scope));
        }
        throw CppUnsupportedError("Unsupported C++ member call stmt: " + method);
    }

    // std::swap(a, b) / std::swap(v[i], v[j]) / std::reverse / void call
    if (kind == "CallExpr") {
        const auto& inner = node.at("inner").asArray();
        std::string fn = getCalleeName(node);
        if (fn == "swap" && inner.size() == 3) {
            const JsonValue& a = stripAllWrappers(inner[1]);
            const JsonValue& b = stripAllWrappers(inner[2]);
            if (a.getStringOr("kind") == "DeclRefExpr" && b.getStringOr("kind") == "DeclRefExpr") {
                return StmtAst::makeSwapVar(a.at("referencedDecl").getStringOr("name"),
                                            b.at("referencedDecl").getStringOr("name"));
            }
            if ((a.getStringOr("kind") == "ArraySubscriptExpr" || a.getStringOr("kind") == "CXXOperatorCallExpr") &&
                (b.getStringOr("kind") == "ArraySubscriptExpr" || b.getStringOr("kind") == "CXXOperatorCallExpr")) {
                auto getBaseAndIdx = [&](const JsonValue& e) -> std::pair<std::string, std::unique_ptr<ExprAst>> {
                    const auto& ei = e.at("inner").asArray();
                    if (e.getStringOr("kind") == "ArraySubscriptExpr") {
                        return {stripAllWrappers(ei[0]).at("referencedDecl").getStringOr("name"),
                                translateCppExpr(ei[1], scope, funcRets)};
                    }
                    return {stripAllWrappers(ei[1]).at("referencedDecl").getStringOr("name"),
                            translateCppExpr(ei[2], scope, funcRets)};
                };
                auto [ba, ia] = getBaseAndIdx(a);
                auto [bb, ib] = getBaseAndIdx(b);
                if (ba == bb) {
                    return StmtAst::makeSwapElem(ba, std::move(ia), std::move(ib));
                }
            }
            throw CppUnsupportedError("Unsupported std::swap operands");
        }
        if (fn == "reverse" && inner.size() == 3) {
            // vecReverse models the whole vector, so both endpoints matter.
            const JsonValue& beg = stripAllWrappers(inner[1]);
            if (beg.getStringOr("kind") == "CXXMemberCallExpr" && getCalleeName(beg) == "begin") {
                const JsonValue& end = stripAllWrappers(inner[2]);
                const auto arrName = vectorReceiver(beg, scope);
                if (end.getStringOr("kind") != "CXXMemberCallExpr" || getCalleeName(end) != "end" ||
                    vectorReceiver(end, scope) != arrName) {
                    throw CppUnsupportedError("Expected std::reverse(v.begin(), v.end()) on one vector");
                }
                return StmtAst::makeVecReverse(arrName);
            }
        }
        auto it = funcRets.find(fn);
        if (it != funcRets.end() && it->second == CTypeKind::Void) {
            std::vector<std::unique_ptr<ExprAst>> args;
            for (size_t i = 1; i < inner.size(); ++i) {
                args.push_back(translateCppExpr(inner[i], scope, funcRets));
            }
            return StmtAst::makeCallVoid(fn, std::move(args));
        }
        throw CppUnsupportedError("Unsupported C++ call statement: " + fn);
    }

    throw CppUnsupportedError("Unsupported C++ statement kind: " + kind);
}

std::string extractFuncRetType(const std::string& fnQualType) {
    auto pos = fnQualType.find('(');
    if (pos == std::string::npos) return fnQualType;
    std::string ret = fnQualType.substr(0, pos);
    while (!ret.empty() && ret.back() == ' ') ret.pop_back();
    return ret;
}

} // namespace

CppFrontendResult parseCppSourceWithClang(const std::string& sourcePath,
                                          const TargetConfig& target) {
    CppFrontendResult res;
    res.program.target = target;

    std::string cmd = "clang++ -std=c++17 -target " + shellQuote(target.targetTriple) +
                      " -Xclang -ast-dump=json -fsyntax-only " + shellQuote(sourcePath) + " 2>&1";
    CmdOutput out = runCmd(cmd);
    if (out.exitCode != 0) {
        res.errorMessage = "clang++ failed on " + sourcePath + ":\n" + out.output;
        return res;
    }

    JsonValue root;
    try {
        root = JsonParser(out.output).parse();
    } catch (const std::exception& e) {
        res.errorMessage = std::string("Failed to parse clang++ AST JSON: ") + e.what();
        return res;
    }

    if (!root.hasKey("inner") || !root.at("inner").isArray()) {
        res.errorMessage = "Malformed clang++ AST JSON (missing inner)";
        return res;
    }

    // Collect user-defined FunctionDecls (skip system header functions)
    std::vector<const JsonValue*> funcDecls;
    FuncSigMap funcRets;

    auto isFromSource = [&](const JsonValue& decl) -> bool {
        if (!decl.hasKey("loc") || !decl.at("loc").isObject()) return false;
        const auto& loc = decl.at("loc");
        if (loc.hasKey("includedFrom") && loc.at("includedFrom").isObject()) {
            return false;
        }
        return true;
    };

    try {
        for (const auto& d : root.at("inner").asArray()) {
            if (d.getStringOr("kind") != "FunctionDecl") continue;
            if (!isFromSource(d)) continue;
            if (!d.hasKey("inner") || !d.at("inner").isArray()) continue;
            bool hasBody = false;
            for (const auto& ch : d.at("inner").asArray()) {
                if (ch.getStringOr("kind") == "CompoundStmt") { hasBody = true; break; }
            }
            if (!hasBody) continue;
            std::string name = d.getStringOr("name");
            CTypeKind retTy = CTypeKind::Void;
            if (!parseRetCppType(extractFuncRetType(getQualType(d)), retTy)) {
                throw CppUnsupportedError("Unsupported C++ return type in " + name + ": " + getQualType(d));
            }
            if (!funcRets.emplace(name, retTy).second) {
                throw CppUnsupportedError("Overloaded C++ function: " + name);
            }
            funcDecls.push_back(&d);
        }

        if (funcDecls.empty()) {
            res.errorMessage = "No user-defined function bodies found in " + sourcePath;
            return res;
        }

        for (const JsonValue* dp : funcDecls) {
            const JsonValue& d = *dp;
            FunctionAst fn;
            fn.name = d.getStringOr("name");
            fn.retType = funcRets.at(fn.name);
            fn.target = target;

            Scope scope;
            const JsonValue* bodyNode = nullptr;
            for (const auto& ch : d.at("inner").asArray()) {
                std::string ck = ch.getStringOr("kind");
                if (ck == "ParmVarDecl") {
                    ParamAst p;
                    p.name = ch.getStringOr("name");
                    if (!parseParamCppType(getQualType(ch), p.type)) {
                        throw CppUnsupportedError("Unsupported C++ param type in " + fn.name + ": " + getQualType(ch));
                    }
                    scope[p.name] = p.type;
                    fn.params.push_back(std::move(p));
                } else if (ck == "CompoundStmt") {
                    bodyNode = &ch;
                }
            }
            if (!bodyNode) continue;
            fn.body = translateCppStmt(*bodyNode, scope, funcRets);
            res.program.functions.push_back(std::move(fn));
        }

        res.ok = true;
    } catch (const CppUnsupportedError& e) {
        res.unsupported = true;
        res.errorMessage = e.what();
    } catch (const std::exception& e) {
        res.errorMessage = e.what();
    }
    return res;
}

} // namespace c2prop
