#pragma once

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace c2prop {

struct TargetConfig {
    std::string cStandard = "c11";
    std::string targetTriple = "x86_64-linux-gnu";
    unsigned unsignedIntBits = 32;
    unsigned intBits = 32;
    std::string clangVersion;
};

enum class CTypeKind {
    Void,
    U32,
    I32,
    U64,
    I64,
    F64,
    ArrU32,
    ArrI32,
    ArrU64,
    ArrI64,
    ArrF64,
};

inline bool isArrayType(CTypeKind t) {
    return t == CTypeKind::ArrU32 || t == CTypeKind::ArrI32 ||
           t == CTypeKind::ArrU64 || t == CTypeKind::ArrI64 ||
           t == CTypeKind::ArrF64;
}

inline CTypeKind arrayElemType(CTypeKind t) {
    switch (t) {
        case CTypeKind::ArrU32: return CTypeKind::U32;
        case CTypeKind::ArrI32: return CTypeKind::I32;
        case CTypeKind::ArrU64: return CTypeKind::U64;
        case CTypeKind::ArrI64: return CTypeKind::I64;
        case CTypeKind::ArrF64: return CTypeKind::F64;
        default: return CTypeKind::I32;
    }
}

inline std::string cTypeToLean(CTypeKind t) {
    switch (t) {
        case CTypeKind::Void: return ".void";
        case CTypeKind::U32: return ".u32";
        case CTypeKind::I32: return ".i32";
        case CTypeKind::U64: return ".u64";
        case CTypeKind::I64: return ".i64";
        case CTypeKind::F64: return ".f64";
        case CTypeKind::ArrU32: return ".arrU32";
        case CTypeKind::ArrI32: return ".arrI32";
        case CTypeKind::ArrU64: return ".arrU64";
        case CTypeKind::ArrI64: return ".arrI64";
        case CTypeKind::ArrF64: return ".arrF64";
    }
    return ".void";
}

inline std::string cTypeToLeanType(CTypeKind t) {
    switch (t) {
        case CTypeKind::Void: return "Unit";
        case CTypeKind::U32: return "C2Prop.U32";
        case CTypeKind::I32: return "C2Prop.I32";
        case CTypeKind::U64: return "C2Prop.U64";
        case CTypeKind::I64: return "C2Prop.I64";
        case CTypeKind::F64: return "C2Prop.F64";
        case CTypeKind::ArrU32: return "List C2Prop.U32";
        case CTypeKind::ArrI32: return "List C2Prop.I32";
        case CTypeKind::ArrU64: return "List C2Prop.U64";
        case CTypeKind::ArrI64: return "List C2Prop.I64";
        case CTypeKind::ArrF64: return "List C2Prop.F64";
    }
    return "Unit";
}

enum class ExprKind {
    LitU32,
    LitI32,
    LitU64,
    LitI64,
    LitF64,
    Cast,
    ToBool,
    Var,
    Neg,
    Lnot,
    BitNot,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Land,
    Lor,
    Index,
    Cond,
    Call,
    MinOp,
    MaxOp,
    AbsOp,
    VecSize
};

struct ExprAst {
    ExprKind kind;
    CTypeKind type = CTypeKind::U32;
    uint32_t u32Value = 0;
    int32_t i32Value = 0;
    uint64_t u64Value = 0;
    int64_t i64Value = 0;
    uint64_t f64Bits = 0;
    std::string varName;
    std::unique_ptr<ExprAst> lhs;
    std::unique_ptr<ExprAst> rhs;
    std::unique_ptr<ExprAst> condExpr;
    std::string callName;
    std::vector<std::unique_ptr<ExprAst>> args;

    static std::unique_ptr<ExprAst> makeLitU32(uint32_t v) {
        auto e = std::make_unique<ExprAst>();
        e->kind = ExprKind::LitU32;
        e->type = CTypeKind::U32;
        e->u32Value = v;
        return e;
    }

    static std::unique_ptr<ExprAst> makeLitU64(uint64_t v) {
        auto e = std::make_unique<ExprAst>();
        e->kind = ExprKind::LitU64;
        e->type = CTypeKind::U64;
        e->u64Value = v;
        return e;
    }

    static std::unique_ptr<ExprAst> makeLitI64(int64_t v) {
        auto e = std::make_unique<ExprAst>();
        e->kind = ExprKind::LitI64;
        e->type = CTypeKind::I64;
        e->i64Value = v;
        return e;
    }

    static std::unique_ptr<ExprAst> makeLitF64Bits(uint64_t bits) {
        auto e = std::make_unique<ExprAst>();
        e->kind = ExprKind::LitF64;
        e->type = CTypeKind::F64;
        e->f64Bits = bits;
        return e;
    }

    static std::unique_ptr<ExprAst> makeCond(CTypeKind ty,
                                             std::unique_ptr<ExprAst> c,
                                             std::unique_ptr<ExprAst> t,
                                             std::unique_ptr<ExprAst> f) {
        auto e = std::make_unique<ExprAst>();
        e->kind = ExprKind::Cond;
        e->type = ty;
        e->condExpr = std::move(c);
        e->lhs = std::move(t);
        e->rhs = std::move(f);
        return e;
    }

    static std::unique_ptr<ExprAst> makeCast(CTypeKind toTy, std::unique_ptr<ExprAst> op) {
        auto e = std::make_unique<ExprAst>();
        e->kind = ExprKind::Cast;
        e->type = toTy;
        e->lhs = std::move(op);
        return e;
    }

    static std::unique_ptr<ExprAst> makeLitI32(int32_t v) {
        auto e = std::make_unique<ExprAst>();
        e->kind = ExprKind::LitI32;
        e->type = CTypeKind::I32;
        e->i32Value = v;
        return e;
    }

    static std::unique_ptr<ExprAst> makeVar(std::string name, CTypeKind t) {
        auto e = std::make_unique<ExprAst>();
        e->kind = ExprKind::Var;
        e->type = t;
        e->varName = std::move(name);
        return e;
    }

    static std::unique_ptr<ExprAst> makeUnary(ExprKind k, std::unique_ptr<ExprAst> op, CTypeKind t) {
        auto e = std::make_unique<ExprAst>();
        e->kind = k;
        e->type = t;
        e->lhs = std::move(op);
        return e;
    }

    static std::unique_ptr<ExprAst> makeNeg(std::unique_ptr<ExprAst> op, CTypeKind t) {
        return makeUnary(ExprKind::Neg, std::move(op), t);
    }

    static std::unique_ptr<ExprAst> makeBinary(ExprKind k, CTypeKind t,
                                               std::unique_ptr<ExprAst> l,
                                               std::unique_ptr<ExprAst> r) {
        auto e = std::make_unique<ExprAst>();
        e->kind = k;
        e->type = t;
        e->lhs = std::move(l);
        e->rhs = std::move(r);
        return e;
    }

    static std::unique_ptr<ExprAst> makeCall(std::string fn, CTypeKind retTy,
                                             std::vector<std::unique_ptr<ExprAst>> callArgs) {
        auto e = std::make_unique<ExprAst>();
        e->kind = ExprKind::Call;
        e->type = retTy;
        e->callName = std::move(fn);
        e->args = std::move(callArgs);
        return e;
    }

    static std::unique_ptr<ExprAst> makeMin(CTypeKind ty, std::unique_ptr<ExprAst> l, std::unique_ptr<ExprAst> r) {
        return makeBinary(ExprKind::MinOp, ty, std::move(l), std::move(r));
    }

    static std::unique_ptr<ExprAst> makeMax(CTypeKind ty, std::unique_ptr<ExprAst> l, std::unique_ptr<ExprAst> r) {
        return makeBinary(ExprKind::MaxOp, ty, std::move(l), std::move(r));
    }

    static std::unique_ptr<ExprAst> makeAbs(CTypeKind ty, std::unique_ptr<ExprAst> op) {
        return makeUnary(ExprKind::AbsOp, std::move(op), ty);
    }

    static std::unique_ptr<ExprAst> makeVecSize(std::string arrName) {
        auto e = std::make_unique<ExprAst>();
        e->kind = ExprKind::VecSize;
        e->type = CTypeKind::U64;
        e->varName = std::move(arrName);
        return e;
    }

    static std::unique_ptr<ExprAst> makeIndex(std::string arrName, CTypeKind elemTy,
                                              std::unique_ptr<ExprAst> idx) {
        auto e = std::make_unique<ExprAst>();
        e->kind = ExprKind::Index;
        e->type = elemTy;
        e->varName = std::move(arrName);
        e->lhs = std::move(idx);
        return e;
    }
};

enum class StmtKind {
    Skip,
    Decl,
    Assign,
    ArrayAssign,
    Seq,
    If,
    While,
    DoWhile,
    ForLoop,
    Break,
    Continue,
    Return,
    ReturnVoid,
    SwapVar,
    SwapElem,
    VecPush,
    VecPop,
    VecReverse,
    CallVoid
};

struct StmtAst {
    StmtKind kind;
    std::string otherVarName;
    std::string callName;
    std::vector<std::unique_ptr<ExprAst>> args;
    CTypeKind declType = CTypeKind::I32;
    std::string varName;
    std::unique_ptr<ExprAst> expr;        // init / assign rhs / cond / return expr / array idx
    std::unique_ptr<ExprAst> rhsExpr;     // array assign rhs
    std::unique_ptr<StmtAst> first;       // seq first / thenBranch / while body
    std::unique_ptr<StmtAst> second;      // seq second / elseBranch

    static std::unique_ptr<StmtAst> makeSkip() {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::Skip;
        return s;
    }

    static std::unique_ptr<StmtAst> makeDecl(CTypeKind ty, std::string name,
                                             std::unique_ptr<ExprAst> init) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::Decl;
        s->declType = ty;
        s->varName = std::move(name);
        s->expr = std::move(init);
        return s;
    }

    static std::unique_ptr<StmtAst> makeAssign(std::string name,
                                               std::unique_ptr<ExprAst> rhs) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::Assign;
        s->varName = std::move(name);
        s->expr = std::move(rhs);
        return s;
    }

    static std::unique_ptr<StmtAst> makeArrayAssign(std::string arrName,
                                                    std::unique_ptr<ExprAst> idx,
                                                    std::unique_ptr<ExprAst> rhs) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::ArrayAssign;
        s->varName = std::move(arrName);
        s->expr = std::move(idx);
        s->rhsExpr = std::move(rhs);
        return s;
    }

    static std::unique_ptr<StmtAst> makeSeq(std::unique_ptr<StmtAst> a,
                                            std::unique_ptr<StmtAst> b) {
        if (!a || a->kind == StmtKind::Skip) return b ? std::move(b) : makeSkip();
        if (!b || b->kind == StmtKind::Skip) return a;
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::Seq;
        s->first = std::move(a);
        s->second = std::move(b);
        return s;
    }

    static std::unique_ptr<StmtAst> makeIf(std::unique_ptr<ExprAst> cond,
                                           std::unique_ptr<StmtAst> thenB,
                                           std::unique_ptr<StmtAst> elseB) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::If;
        s->expr = std::move(cond);
        s->first = thenB ? std::move(thenB) : makeSkip();
        s->second = elseB ? std::move(elseB) : makeSkip();
        return s;
    }

    static std::unique_ptr<StmtAst> makeWhile(std::unique_ptr<ExprAst> cond,
                                              std::unique_ptr<StmtAst> body) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::While;
        s->expr = std::move(cond);
        s->first = body ? std::move(body) : makeSkip();
        return s;
    }

    static std::unique_ptr<StmtAst> makeDoWhile(std::unique_ptr<StmtAst> body,
                                                std::unique_ptr<ExprAst> cond) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::DoWhile;
        s->first = body ? std::move(body) : makeSkip();
        s->expr = std::move(cond);
        return s;
    }

    static std::unique_ptr<StmtAst> makeForLoop(std::unique_ptr<ExprAst> cond,
                                                std::unique_ptr<StmtAst> body,
                                                std::unique_ptr<StmtAst> step) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::ForLoop;
        s->expr = std::move(cond);
        s->first = body ? std::move(body) : makeSkip();
        s->second = step ? std::move(step) : makeSkip();
        return s;
    }

    static std::unique_ptr<StmtAst> makeReturn(std::unique_ptr<ExprAst> e) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::Return;
        s->expr = std::move(e);
        return s;
    }

    static std::unique_ptr<StmtAst> makeBreak() {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::Break;
        return s;
    }

    static std::unique_ptr<StmtAst> makeContinue() {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::Continue;
        return s;
    }

    static std::unique_ptr<StmtAst> makeSwapVar(std::string a, std::string b) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::SwapVar;
        s->varName = std::move(a);
        s->otherVarName = std::move(b);
        return s;
    }

    static std::unique_ptr<StmtAst> makeSwapElem(std::string arr, std::unique_ptr<ExprAst> i, std::unique_ptr<ExprAst> j) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::SwapElem;
        s->varName = std::move(arr);
        s->expr = std::move(i);
        s->rhsExpr = std::move(j);
        return s;
    }

    static std::unique_ptr<StmtAst> makeVecPush(std::string arr, std::unique_ptr<ExprAst> v) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::VecPush;
        s->varName = std::move(arr);
        s->expr = std::move(v);
        return s;
    }

    static std::unique_ptr<StmtAst> makeVecPop(std::string arr) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::VecPop;
        s->varName = std::move(arr);
        return s;
    }

    static std::unique_ptr<StmtAst> makeVecReverse(std::string arr) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::VecReverse;
        s->varName = std::move(arr);
        return s;
    }

    static std::unique_ptr<StmtAst> makeCallVoid(std::string fn, std::vector<std::unique_ptr<ExprAst>> callArgs) {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::CallVoid;
        s->callName = std::move(fn);
        s->args = std::move(callArgs);
        return s;
    }

    static std::unique_ptr<StmtAst> makeReturnVoid() {
        auto s = std::make_unique<StmtAst>();
        s->kind = StmtKind::ReturnVoid;
        return s;
    }
};

enum class Passing { Value, ConstRef, MutRef };

struct ParamAst {
    std::string name;
    CTypeKind type;
    Passing passing = Passing::Value;
    bool isBool = false;
    // Distinguish source types that share a runtime representation, e.g. bool and int.
    std::string refType = {};
};

struct FunctionAst {
    std::string name;
    CTypeKind retType = CTypeKind::U32;
    std::vector<ParamAst> params;
    std::unique_ptr<StmtAst> body;
    TargetConfig target;
    bool returnsBool = false;
};

struct ProgramAst {
    std::vector<FunctionAst> functions;
    // Empty selects the sole function or the unique entry named by Spec.lean.
    std::string entryName;
    TargetConfig target;
};

} // namespace c2prop
