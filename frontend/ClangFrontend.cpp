#include <cstring>
#include <functional>
#include "ClangFrontend.hpp"
#include "Json.hpp"

#include <cstdio>
#include <limits>
#include <map>
#include <sstream>
#include <stdexcept>
#include <sys/wait.h>

namespace c2prop {
namespace {

struct UnsupportedError : std::runtime_error {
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

CmdOutput runCommand(const std::string& cmd) {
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
    if (WIFEXITED(status)) {
        res.exitCode = WEXITSTATUS(status);
    } else {
        res.exitCode = -1;
    }
    return res;
}

std::string trimFirstLine(const std::string& s) {
    size_t nl = s.find('\n');
    std::string line = (nl == std::string::npos) ? s : s.substr(0, nl);
    while (!line.empty() && (line.back() == '\r' || line.back() == ' ')) {
        line.pop_back();
    }
    return line;
}

std::string getQualType(const JsonValue& node) {
    if (!node.hasKey("type") || !node.at("type").isObject()) return "";
    return node.at("type").getStringOr("qualType");
}

bool parseScalarCType(const std::string& qt, CTypeKind& out) {
    if (qt == "unsigned int") {
        out = CTypeKind::U32;
        return true;
    }
    if (qt == "int") {
        out = CTypeKind::I32;
        return true;
    }
    if (qt == "unsigned long long" || qt == "unsigned long long int" ||
        qt == "unsigned long" || qt == "unsigned long int" || qt == "uint64_t") {
        out = CTypeKind::U64;
        return true;
    }
    if (qt == "long long" || qt == "long long int" ||
        qt == "long" || qt == "long int" || qt == "int64_t") {
        out = CTypeKind::I64;
        return true;
    }
    if (qt == "double") {
        out = CTypeKind::F64;
        return true;
    }
    return false;
}

bool parseParamCType(const std::string& qt, CTypeKind& out) {
    if (parseScalarCType(qt, out)) return true;
    if (qt == "int *" || qt == "const int *") {
        out = CTypeKind::ArrI32;
        return true;
    }
    if (qt == "unsigned int *" || qt == "const unsigned int *") {
        out = CTypeKind::ArrU32;
        return true;
    }
    if (qt == "long long *" || qt == "const long long *" ||
        qt == "long *" || qt == "const long *" ||
        qt == "int64_t *" || qt == "const int64_t *") {
        out = CTypeKind::ArrI64;
        return true;
    }
    if (qt == "unsigned long long *" || qt == "const unsigned long long *" ||
        qt == "unsigned long *" || qt == "const unsigned long *" ||
        qt == "uint64_t *" || qt == "const uint64_t *") {
        out = CTypeKind::ArrU64;
        return true;
    }
    if (qt == "double *" || qt == "const double *") {
        out = CTypeKind::ArrF64;
        return true;
    }
    return false;
}

bool parseU32Literal(const std::string& raw, uint32_t& out) {
    if (raw.empty() || raw[0] == '-') return false;
    try {
        size_t idx = 0;
        unsigned long long val = std::stoull(raw, &idx, 10);
        if (idx != raw.size() || val > std::numeric_limits<uint32_t>::max()) return false;
        out = static_cast<uint32_t>(val);
        return true;
    } catch (...) {
        return false;
    }
}

bool parseI32Literal(const std::string& raw, int32_t& out) {
    if (raw.empty()) return false;
    try {
        size_t idx = 0;
        long long val = std::stoll(raw, &idx, 10);
        if (idx != raw.size()) return false;
        if (val < std::numeric_limits<int32_t>::min() || val > std::numeric_limits<int32_t>::max()) {
            return false;
        }
        out = static_cast<int32_t>(val);
        return true;
    } catch (...) {
        return false;
    }
}

using Scope = std::map<std::string, CTypeKind>;

ExprKind mapBinOpcode(const std::string& op, bool& isCmp, bool& isLogic) {
    isCmp = false;
    isLogic = false;
    if (op == "+") return ExprKind::Add;
    if (op == "-") return ExprKind::Sub;
    if (op == "*") return ExprKind::Mul;
    if (op == "/") return ExprKind::Div;
    if (op == "%") return ExprKind::Mod;
    if (op == "&") return ExprKind::BitAnd;
    if (op == "|") return ExprKind::BitOr;
    if (op == "^") return ExprKind::BitXor;
    if (op == "<<") return ExprKind::Shl;
    if (op == ">>") return ExprKind::Shr;
    if (op == "&&") { isLogic = true; return ExprKind::Land; }
    if (op == "||") { isLogic = true; return ExprKind::Lor; }
    isCmp = true;
    if (op == "==") return ExprKind::Eq;
    if (op == "!=") return ExprKind::Ne;
    if (op == "<") return ExprKind::Lt;
    if (op == "<=") return ExprKind::Le;
    if (op == ">") return ExprKind::Gt;
    if (op == ">=") return ExprKind::Ge;
    throw UnsupportedError("Unsupported binary operator '" + op + "'");
}

ExprKind mapCompoundOpcode(const std::string& op) {
    if (op == "+=") return ExprKind::Add;
    if (op == "-=") return ExprKind::Sub;
    if (op == "*=") return ExprKind::Mul;
    if (op == "/=") return ExprKind::Div;
    if (op == "%=") return ExprKind::Mod;
    if (op == "&=") return ExprKind::BitAnd;
    if (op == "|=") return ExprKind::BitOr;
    if (op == "^=") return ExprKind::BitXor;
    if (op == "<<=") return ExprKind::Shl;
    if (op == ">>=") return ExprKind::Shr;
    throw UnsupportedError("Unsupported compound assignment operator '" + op + "'");
}

std::string unwrapArrayBaseName(const JsonValue& node, const Scope& scope, CTypeKind& outArrTy) {
    const std::string kind = node.getStringOr("kind");
    if (kind == "ImplicitCastExpr" && node.getStringOr("castKind") == "LValueToRValue") {
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 1) {
            throw UnsupportedError("Malformed ImplicitCastExpr on array base");
        }
        return unwrapArrayBaseName(node.at("inner").asArray()[0], scope, outArrTy);
    }
    if (kind == "ParenExpr") {
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 1) {
            throw UnsupportedError("Malformed ParenExpr on array base");
        }
        return unwrapArrayBaseName(node.at("inner").asArray()[0], scope, outArrTy);
    }
    if (kind == "DeclRefExpr") {
        if (!node.hasKey("referencedDecl") || !node.at("referencedDecl").isObject()) {
            throw UnsupportedError("DeclRefExpr missing referencedDecl");
        }
        const std::string name = node.at("referencedDecl").getStringOr("name");
        auto it = scope.find(name);
        if (it == scope.end() || !isArrayType(it->second)) {
            throw UnsupportedError("Subscript base '" + name + "' is not a supported array parameter");
        }
        outArrTy = it->second;
        return name;
    }
    throw UnsupportedError("Array subscript base must be a direct array parameter identifier");
}

std::unique_ptr<ExprAst> translateExpr(const JsonValue& node, const Scope& scope) {
    if (!node.isObject()) {
        throw UnsupportedError("Expected JSON object for expression AST node");
    }
    const std::string kind = node.getStringOr("kind");

    if (kind == "ParenExpr") {
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 1) {
            throw UnsupportedError("Malformed ParenExpr node");
        }
        return translateExpr(node.at("inner").asArray()[0], scope);
    }

    if (kind == "ImplicitCastExpr") {
        const std::string castKind = node.getStringOr("castKind");
        const std::string qt = getQualType(node);
        CTypeKind targetTy;
        if (!parseScalarCType(qt, targetTy)) {
            throw UnsupportedError("Unsupported ImplicitCastExpr target type '" + qt +
                                   "' (pointer arithmetic/dereference is not supported)");
        }
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 1) {
            throw UnsupportedError("Malformed ImplicitCastExpr node");
        }
        const JsonValue& inner = node.at("inner").asArray()[0];

        if (castKind == "LValueToRValue") {
            return translateExpr(inner, scope);
        }

        if (castKind == "IntegralCast") {
            if (targetTy == CTypeKind::U32 && inner.getStringOr("kind") == "IntegerLiteral") {
                uint32_t v = 0;
                if (parseU32Literal(inner.getStringOr("value"), v)) {
                    return ExprAst::makeLitU32(v);
                }
            }
            auto operand = translateExpr(inner, scope);
            return ExprAst::makeCast(targetTy, std::move(operand));
        }

        throw UnsupportedError("Unsupported ImplicitCastExpr (castKind=" + castKind +
                               ", type=" + qt + ")");
    }

    if (kind == "CStyleCastExpr") {
        const std::string castKind = node.getStringOr("castKind");
        const std::string qt = getQualType(node);
        CTypeKind targetTy;
        if (!parseScalarCType(qt, targetTy)) {
            throw UnsupportedError("Unsupported CStyleCastExpr target type '" + qt + "'");
        }
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 1) {
            throw UnsupportedError("Malformed CStyleCastExpr node");
        }
        auto operand = translateExpr(node.at("inner").asArray()[0], scope);
        if (castKind == "NoOp" || operand->type == targetTy) {
            return operand;
        }
        if (castKind == "IntegralCast") {
            return ExprAst::makeCast(targetTy, std::move(operand));
        }
        throw UnsupportedError("Unsupported CStyleCastExpr (castKind=" + castKind + ", type=" + qt + ")");
    }

    if (kind == "FloatingLiteral") {
        const std::string qt = getQualType(node);
        CTypeKind ty;
        if (!parseScalarCType(qt, ty) || ty != CTypeKind::F64) {
            throw UnsupportedError("Unsupported FloatingLiteral type '" + qt + "' (only `double` is supported)");
        }
        const std::string raw = node.getStringOr("value");
        try {
            double d = std::stod(raw);
            uint64_t bits = 0;
            std::memcpy(&bits, &d, sizeof(bits));
            return ExprAst::makeLitF64Bits(bits);
        } catch (...) {
            throw UnsupportedError("Invalid FloatingLiteral value: " + raw);
        }
    }

    if (kind == "ArraySubscriptExpr") {
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 2) {
            throw UnsupportedError("Malformed ArraySubscriptExpr node");
        }
        const auto& arr = node.at("inner").asArray();
        CTypeKind arrTy;
        std::string arrName = unwrapArrayBaseName(arr[0], scope, arrTy);
        auto idx = translateExpr(arr[1], scope);
        return ExprAst::makeIndex(std::move(arrName), arrayElemType(arrTy), std::move(idx));
    }

    if (kind == "IntegerLiteral") {
        const std::string qt = getQualType(node);
        CTypeKind ty;
        if (!parseScalarCType(qt, ty)) {
            throw UnsupportedError("Unsupported IntegerLiteral type '" + qt + "'");
        }
        const std::string raw = node.getStringOr("value");
        if (ty == CTypeKind::U32) {
            uint32_t v = 0;
            if (!parseU32Literal(raw, v)) {
                throw UnsupportedError("Unsigned integer literal out of range: " + raw);
            }
            return ExprAst::makeLitU32(v);
        } else if (ty == CTypeKind::U64) {
            try {
                size_t idx = 0;
                unsigned long long v = std::stoull(raw, &idx, 10);
                if (idx != raw.size()) throw std::invalid_argument("trailing");
                return ExprAst::makeLitU64(static_cast<uint64_t>(v));
            } catch (...) {
                throw UnsupportedError("Unsigned 64-bit integer literal out of range: " + raw);
            }
        } else if (ty == CTypeKind::I64) {
            try {
                size_t idx = 0;
                long long v = std::stoll(raw, &idx, 10);
                if (idx != raw.size()) throw std::invalid_argument("trailing");
                return ExprAst::makeLitI64(static_cast<int64_t>(v));
            } catch (...) {
                throw UnsupportedError("Signed 64-bit integer literal out of range: " + raw);
            }
        } else {
            int32_t v = 0;
            if (!parseI32Literal(raw, v)) {
                throw UnsupportedError("Signed integer literal out of range: " + raw);
            }
            return ExprAst::makeLitI32(v);
        }
    }

    if (kind == "DeclRefExpr") {
        const std::string qt = getQualType(node);
        CTypeKind ty;
        if (!parseScalarCType(qt, ty)) {
            throw UnsupportedError("Unsupported variable reference type '" + qt +
                                   "' (pointer values may only be subscripted as a[i])");
        }
        if (!node.hasKey("referencedDecl") || !node.at("referencedDecl").isObject()) {
            throw UnsupportedError("DeclRefExpr missing referencedDecl");
        }
        const std::string name = node.at("referencedDecl").getStringOr("name");
        auto it = scope.find(name);
        if (it == scope.end()) {
            throw UnsupportedError("Reference to undeclared identifier '" + name + "'");
        }
        if (it->second != ty) {
            throw UnsupportedError("Type mismatch for identifier '" + name + "'");
        }
        return ExprAst::makeVar(name, ty);
    }

    if (kind == "UnaryOperator") {
        const std::string op = node.getStringOr("opcode");
        const std::string qt = getQualType(node);
        CTypeKind ty;
        if (!parseScalarCType(qt, ty)) {
            throw UnsupportedError("Unsupported UnaryOperator result type '" + qt + "'");
        }
        if (op != "-" && op != "!" && op != "~") {
            throw UnsupportedError("Unsupported unary operator '" + op + "' in expression");
        }
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 1) {
            throw UnsupportedError("Malformed UnaryOperator node");
        }
        const JsonValue& inner = node.at("inner").asArray()[0];
        if (op == "-" && inner.getStringOr("kind") == "IntegerLiteral") {
            const std::string raw = inner.getStringOr("value");
            if (ty == CTypeKind::I32 && raw == "2147483648") {
                return ExprAst::makeLitI32(std::numeric_limits<int32_t>::min());
            }
            if (ty == CTypeKind::I64 && raw == "9223372036854775808") {
                return ExprAst::makeLitI64(std::numeric_limits<int64_t>::min());
            }
        }
        auto operand = translateExpr(inner, scope);
        if (op == "!") return ExprAst::makeUnary(ExprKind::Lnot, std::move(operand), CTypeKind::I32);
        if (op == "~") return ExprAst::makeUnary(ExprKind::BitNot, std::move(operand), ty);
        return ExprAst::makeNeg(std::move(operand), ty);
    }

    if (kind == "BinaryOperator") {
        const std::string qt = getQualType(node);
        CTypeKind resTy;
        if (!parseScalarCType(qt, resTy)) {
            throw UnsupportedError("Unsupported BinaryOperator result type '" + qt + "'");
        }
        const std::string op = node.getStringOr("opcode");
        if (op == "=") {
            throw UnsupportedError("Assignment expression is only supported as a standalone statement");
        }
        bool isCmp = false, isLogic = false;
        ExprKind ek = mapBinOpcode(op, isCmp, isLogic);
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 2) {
            throw UnsupportedError("Malformed BinaryOperator node");
        }
        const auto& arr = node.at("inner").asArray();
        auto lhs = translateExpr(arr[0], scope);
        auto rhs = translateExpr(arr[1], scope);
        if (!isLogic && lhs->type != rhs->type) {
            throw UnsupportedError("Mixed signed/unsigned binary operation is not supported");
        }
        return ExprAst::makeBinary(ek, (isCmp || isLogic) ? CTypeKind::I32 : resTy,
                                   std::move(lhs), std::move(rhs));
    }

    if (kind == "ConditionalOperator") {
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 3) {
            throw UnsupportedError("Malformed ConditionalOperator node");
        }
        const std::string qt = getQualType(node);
        CTypeKind resTy;
        if (!parseScalarCType(qt, resTy)) {
            throw UnsupportedError("Unsupported ConditionalOperator result type '" + qt + "'");
        }
        const auto& arr = node.at("inner").asArray();
        auto c = translateExpr(arr[0], scope);
        auto t = translateExpr(arr[1], scope);
        auto f = translateExpr(arr[2], scope);
        return ExprAst::makeCond(resTy, std::move(c), std::move(t), std::move(f));
    }

    throw UnsupportedError("Unsupported C expression AST node: '" + kind + "'");
}

std::string getLValueVarName(const JsonValue& node, const Scope& scope, CTypeKind& outTy) {
    if (node.getStringOr("kind") != "DeclRefExpr") {
        throw UnsupportedError("Assignment target must be a simple variable identifier");
    }
    if (!node.hasKey("referencedDecl") || !node.at("referencedDecl").isObject()) {
        throw UnsupportedError("DeclRefExpr missing referencedDecl");
    }
    const std::string name = node.at("referencedDecl").getStringOr("name");
    auto it = scope.find(name);
    if (it == scope.end()) {
        throw UnsupportedError("Assignment to undeclared variable '" + name + "'");
    }
    if (isArrayType(it->second)) {
        throw UnsupportedError("Reassigning array parameter '" + name + "' is not supported");
    }
    outTy = it->second;
    return name;
}

std::unique_ptr<StmtAst> translateStmt(const JsonValue& node, Scope& scope, CTypeKind fnRetType);

std::unique_ptr<StmtAst> translateCompound(const JsonValue& node, Scope& scope, CTypeKind fnRetType) {
    if (!node.hasKey("inner") || !node.at("inner").isArray()) {
        return StmtAst::makeSkip();
    }
    Scope innerScope = scope;
    std::unique_ptr<StmtAst> acc = StmtAst::makeSkip();
    for (const auto& s : node.at("inner").asArray()) {
        auto translated = translateStmt(s, innerScope, fnRetType);
        acc = StmtAst::makeSeq(std::move(acc), std::move(translated));
    }
    return acc;
}

std::unique_ptr<StmtAst> translateStmt(const JsonValue& node, Scope& scope, CTypeKind fnRetType) {
    if (!node.isObject()) {
        throw UnsupportedError("Expected JSON object for statement AST node");
    }
    const std::string kind = node.getStringOr("kind");

    if (kind == "NullStmt") {
        return StmtAst::makeSkip();
    }

    if (kind == "CompoundStmt") {
        return translateCompound(node, scope, fnRetType);
    }

    if (kind == "DeclStmt") {
        if (!node.hasKey("inner") || !node.at("inner").isArray()) {
            throw UnsupportedError("Malformed DeclStmt node");
        }
        std::unique_ptr<StmtAst> acc = StmtAst::makeSkip();
        for (const auto& decl : node.at("inner").asArray()) {
            if (decl.getStringOr("kind") != "VarDecl") {
                throw UnsupportedError("Unsupported declaration inside DeclStmt: '" +
                                       decl.getStringOr("kind") + "'");
            }
            const std::string varName = decl.getStringOr("name");
            const std::string varQt = getQualType(decl);
            CTypeKind varTy;
            if (!parseScalarCType(varQt, varTy)) {
                throw UnsupportedError("Unsupported local variable type '" + varQt +
                                       "' for '" + varName + "'");
            }
            std::unique_ptr<ExprAst> initExpr;
            if (decl.hasKey("inner") && decl.at("inner").isArray() && !decl.at("inner").asArray().empty()) {
                initExpr = translateExpr(decl.at("inner").asArray()[0], scope);
                if (initExpr->type != varTy) {
                    throw UnsupportedError("Initializer type mismatch for local variable '" + varName + "'");
                }
            }
            scope[varName] = varTy;
            acc = StmtAst::makeSeq(std::move(acc), StmtAst::makeDecl(varTy, varName, std::move(initExpr)));
        }
        return acc;
    }

    if (kind == "ReturnStmt") {
        if (fnRetType == CTypeKind::Void) {
            if (node.hasKey("inner") && node.at("inner").isArray() && !node.at("inner").asArray().empty()) {
                throw UnsupportedError("void function cannot return a value");
            }
            return StmtAst::makeReturnVoid();
        }
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 1) {
            throw UnsupportedError("Return statement must return a value");
        }
        auto expr = translateExpr(node.at("inner").asArray()[0], scope);
        if (expr->type != fnRetType) {
            throw UnsupportedError("Return expression type does not match function return type");
        }
        return StmtAst::makeReturn(std::move(expr));
    }

    if (kind == "BinaryOperator" && node.getStringOr("opcode") == "=") {
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 2) {
            throw UnsupportedError("Malformed assignment node");
        }
        const auto& arr = node.at("inner").asArray();
        if (arr[0].getStringOr("kind") == "ArraySubscriptExpr") {
            const auto& sub = arr[0].at("inner").asArray();
            CTypeKind arrTy;
            std::string arrName = unwrapArrayBaseName(sub[0], scope, arrTy);
            auto idx = translateExpr(sub[1], scope);
            auto rhs = translateExpr(arr[1], scope);
            if (rhs->type != arrayElemType(arrTy)) {
                throw UnsupportedError("Array element assignment type mismatch for '" + arrName + "'");
            }
            return StmtAst::makeArrayAssign(std::move(arrName), std::move(idx), std::move(rhs));
        }
        CTypeKind lhsTy;
        std::string name = getLValueVarName(arr[0], scope, lhsTy);
        auto rhs = translateExpr(arr[1], scope);
        if (rhs->type != lhsTy) {
            throw UnsupportedError("Assignment type mismatch for variable '" + name + "'");
        }
        return StmtAst::makeAssign(std::move(name), std::move(rhs));
    }

    if (kind == "CompoundAssignOperator") {
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 2) {
            throw UnsupportedError("Malformed CompoundAssignOperator node");
        }
        const auto& arr = node.at("inner").asArray();
        CTypeKind lhsTy;
        std::string name = getLValueVarName(arr[0], scope, lhsTy);
        auto rhs = translateExpr(arr[1], scope);
        if (rhs->type != lhsTy) {
            throw UnsupportedError("Compound assignment type mismatch for variable '" + name + "'");
        }
        ExprKind ek = mapCompoundOpcode(node.getStringOr("opcode"));
        auto desugared = ExprAst::makeBinary(ek, lhsTy, ExprAst::makeVar(name, lhsTy), std::move(rhs));
        return StmtAst::makeAssign(std::move(name), std::move(desugared));
    }

    if (kind == "UnaryOperator") {
        const std::string op = node.getStringOr("opcode");
        if (op == "++" || op == "--") {
            if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 1) {
                throw UnsupportedError("Malformed increment/decrement statement");
            }
            CTypeKind lhsTy;
            std::string name = getLValueVarName(node.at("inner").asArray()[0], scope, lhsTy);
            auto one = (lhsTy == CTypeKind::U32) ? ExprAst::makeLitU32(1) : ExprAst::makeLitI32(1);
            ExprKind ek = (op == "++") ? ExprKind::Add : ExprKind::Sub;
            auto desugared = ExprAst::makeBinary(ek, lhsTy, ExprAst::makeVar(name, lhsTy), std::move(one));
            return StmtAst::makeAssign(std::move(name), std::move(desugared));
        }
        throw UnsupportedError("Unsupported unary statement operator: '" + op + "'");
    }

    if (kind == "IfStmt") {
        if (!node.hasKey("inner") || !node.at("inner").isArray()) {
            throw UnsupportedError("Malformed IfStmt node");
        }
        const auto& arr = node.at("inner").asArray();
        if (arr.size() < 2) {
            throw UnsupportedError("Malformed IfStmt node (fewer than 2 children)");
        }
        auto cond = translateExpr(arr[0], scope);
        Scope thenScope = scope;
        auto thenB = translateStmt(arr[1], thenScope, fnRetType);
        std::unique_ptr<StmtAst> elseB = StmtAst::makeSkip();
        if (arr.size() >= 3 && !arr[2].isNull()) {
            Scope elseScope = scope;
            elseB = translateStmt(arr[2], elseScope, fnRetType);
        }
        return StmtAst::makeIf(std::move(cond), std::move(thenB), std::move(elseB));
    }

    if (kind == "WhileStmt") {
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 2) {
            throw UnsupportedError("Malformed WhileStmt node");
        }
        const auto& arr = node.at("inner").asArray();
        auto cond = translateExpr(arr[0], scope);
        Scope bodyScope = scope;
        auto body = translateStmt(arr[1], bodyScope, fnRetType);
        return StmtAst::makeWhile(std::move(cond), std::move(body));
    }

    if (kind == "ForStmt") {
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 5) {
            throw UnsupportedError("Malformed ForStmt node");
        }
        const auto& arr = node.at("inner").asArray();
        Scope forScope = scope;
        std::unique_ptr<StmtAst> init = StmtAst::makeSkip();
        if (!arr[0].isNull()) {
            init = translateStmt(arr[0], forScope, fnRetType);
        }
        std::unique_ptr<ExprAst> cond = arr[2].isNull()
            ? ExprAst::makeLitI32(1)
            : translateExpr(arr[2], forScope);
        std::unique_ptr<StmtAst> inc = StmtAst::makeSkip();
        if (!arr[3].isNull()) {
            inc = translateStmt(arr[3], forScope, fnRetType);
        }
        Scope bodyScope = forScope;
        auto body = translateStmt(arr[4], bodyScope, fnRetType);
        // When `continue` appears inside a `for` loop with an increment, emit native `forLoop`
        // so `continue` runs `inc` before re-checking `cond` (exact C11 semantics).
        // Loops without `continue` keep lowering to `whileLoop` for backward compatibility.
        bool needsForLoop = false;
        if (inc && inc->kind != StmtKind::Skip) {
            std::function<bool(const StmtAst*)> hasContinue = [&](const StmtAst* s) -> bool {
                if (!s) return false;
                if (s->kind == StmtKind::Continue) return true;
                if (s->kind == StmtKind::While || s->kind == StmtKind::DoWhile || s->kind == StmtKind::ForLoop) {
                    return false; // belongs to inner loop
                }
                return hasContinue(s->first.get()) || hasContinue(s->second.get());
            };
            needsForLoop = hasContinue(body.get());
        }
        if (needsForLoop) {
            return StmtAst::makeSeq(std::move(init),
                                    StmtAst::makeForLoop(std::move(cond), std::move(body), std::move(inc)));
        }
        auto loopBody = StmtAst::makeSeq(std::move(body), std::move(inc));
        return StmtAst::makeSeq(std::move(init), StmtAst::makeWhile(std::move(cond), std::move(loopBody)));
    }

    if (kind == "DoStmt") {
        if (!node.hasKey("inner") || !node.at("inner").isArray() || node.at("inner").asArray().size() != 2) {
            throw UnsupportedError("Malformed DoStmt node");
        }
        const auto& arr = node.at("inner").asArray();
        Scope bodyScope = scope;
        auto body = translateStmt(arr[0], bodyScope, fnRetType);
        auto cond = translateExpr(arr[1], scope);
        return StmtAst::makeDoWhile(std::move(body), std::move(cond));
    }

    if (kind == "BreakStmt") {
        return StmtAst::makeBreak();
    }

    if (kind == "ContinueStmt") {
        return StmtAst::makeContinue();
    }

    throw UnsupportedError("Unsupported C statement AST node: '" + kind + "'");
}

} // namespace

FrontendResult parseCSourceWithClang(const std::string& sourcePath,
                                     const TargetConfig& target) {
    FrontendResult result;
    result.function.target = target;

    CmdOutput ver = runCommand("clang --version");
    if (ver.exitCode != 0) {
        result.errorMessage = "clang compiler not found or failed to run";
        return result;
    }
    result.function.target.clangVersion = trimFirstLine(ver.output);

    std::ostringstream cmd;
    cmd << "clang -std=" << target.cStandard
        << " -target " << target.targetTriple
        << " -Xclang -ast-dump=json -fsyntax-only "
        << shellQuote(sourcePath) << " 2>&1";

    CmdOutput dump = runCommand(cmd.str());
    if (dump.exitCode != 0) {
        result.errorMessage = "Clang failed to parse C source:\n" + dump.output;
        return result;
    }

    try {
        JsonParser parser(dump.output);
        JsonValue root = parser.parse();

        if (root.getStringOr("kind") != "TranslationUnitDecl" || !root.hasKey("inner")) {
            throw UnsupportedError("Unexpected Clang AST root node");
        }

        const auto& topDecls = root.at("inner").asArray();
        std::vector<const JsonValue*> userFuncs;
        for (const auto& decl : topDecls) {
            if (!decl.isObject()) continue;
            if (decl.getBoolOr("isImplicit", false)) continue;
            const std::string dk = decl.getStringOr("kind");
            if (dk == "FunctionDecl") {
                userFuncs.push_back(&decl);
            } else if (dk == "TypedefDecl") {
                continue;
            } else {
                throw UnsupportedError("Unsupported top-level declaration kind: '" + dk + "'");
            }
        }

        if (userFuncs.empty()) {
            throw UnsupportedError("No user-defined function found in source file");
        }
        if (userFuncs.size() > 1) {
            throw UnsupportedError("Phase 3 supports only a single function per source file (found " +
                                   std::to_string(userFuncs.size()) + ")");
        }

        const JsonValue& fn = *userFuncs[0];
        const std::string fnName = fn.getStringOr("name");
        const std::string fnType = getQualType(fn);

        CTypeKind retTy;
        const size_t parenPos = fnType.find(" (");
        const std::string retPrefix = (parenPos == std::string::npos) ? fnType : fnType.substr(0, parenPos);
        if (retPrefix == "void") {
            retTy = CTypeKind::Void;
        } else if (!parseScalarCType(retPrefix, retTy)) {
            throw UnsupportedError(
                "Unsupported function return type in signature '" + fnType +
                "' (supported: void, int, unsigned int, long long, unsigned long long, long, unsigned long, int64_t, uint64_t, double)");
        }

        if (!fn.hasKey("inner") || !fn.at("inner").isArray()) {
            throw UnsupportedError("Function '" + fnName + "' has no body");
        }

        std::vector<ParamAst> params;
        Scope scope;
        const JsonValue* bodyNode = nullptr;

        for (const auto& child : fn.at("inner").asArray()) {
            const std::string ck = child.getStringOr("kind");
            if (ck == "ParmVarDecl") {
                const std::string pQt = getQualType(child);
                CTypeKind pTy;
                if (!parseParamCType(pQt, pTy)) {
                    throw UnsupportedError("Unsupported parameter type '" + pQt +
                                           "' for parameter '" + child.getStringOr("name") + "'");
                }
                const std::string pName = child.getStringOr("name");
                if (pName.empty()) {
                    throw UnsupportedError("Unnamed parameter is not supported");
                }
                if (scope.find(pName) != scope.end()) {
                    throw UnsupportedError("Duplicate parameter name '" + pName + "'");
                }
                scope[pName] = pTy;
                params.push_back(ParamAst{pName, pTy});
            } else if (ck == "CompoundStmt") {
                if (bodyNode != nullptr) {
                    throw UnsupportedError("Multiple CompoundStmt nodes in function body");
                }
                bodyNode = &child;
            } else {
                throw UnsupportedError("Unsupported declaration/attribute inside function: '" + ck + "'");
            }
        }

        if (!bodyNode) {
            throw UnsupportedError("Function '" + fnName + "' is a declaration without a body");
        }

        auto bodyStmt = translateCompound(*bodyNode, scope, retTy);

        result.ok = true;
        result.function.name = fnName;
        result.function.retType = retTy;
        result.function.params = std::move(params);
        result.function.body = std::move(bodyStmt);
        return result;
    } catch (const UnsupportedError& e) {
        result.unsupported = true;
        result.errorMessage = e.what();
        return result;
    } catch (const std::exception& e) {
        result.errorMessage = std::string("AST parse error: ") + e.what();
        return result;
    }
}

} // namespace c2prop
