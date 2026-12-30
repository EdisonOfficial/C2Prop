#include "../compiler/PropCompiler.hpp"
#include "../frontend/Ast.hpp"

#include <cassert>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace c2prop;

namespace {

void expectContains(const std::string& haystack, const std::string& needle, const char* label) {
    if (haystack.find(needle) == std::string::npos) {
        std::cerr << "[FAIL] " << label << ": expected substring '" << needle
                  << "' in:\n" << haystack << "\n";
        std::exit(1);
    }
}

void expectThrows(auto&& fn, const char* label) {
    try {
        fn();
    } catch (const std::runtime_error&) {
        return;
    }
    std::cerr << "[FAIL] " << label << ": expected std::runtime_error\n";
    std::exit(1);
}

void testCppExprCodegen() {
    std::vector<std::unique_ptr<ExprAst>> args;
    args.push_back(ExprAst::makeVar("n", CTypeKind::I32));
    auto callExpr = ExprAst::makeCall("fact", CTypeKind::I32, std::move(args));
    assert(emitProgExprLean(*callExpr) == "(.call \"fact\" [(.var \"n\")])");

    auto minExpr = ExprAst::makeMin(
        CTypeKind::I32,
        ExprAst::makeVar("a", CTypeKind::I32),
        ExprAst::makeVar("b", CTypeKind::I32));
    assert(emitProgExprLean(*minExpr) == "(.minOp (.var \"a\") (.var \"b\"))");

    auto maxExpr = ExprAst::makeMax(
        CTypeKind::I32,
        ExprAst::makeVar("a", CTypeKind::I32),
        ExprAst::makeVar("b", CTypeKind::I32));
    assert(emitProgExprLean(*maxExpr) == "(.maxOp (.var \"a\") (.var \"b\"))");

    auto absExpr = ExprAst::makeAbs(CTypeKind::I32, ExprAst::makeVar("x", CTypeKind::I32));
    assert(emitProgExprLean(*absExpr) == "(.absOp (.var \"x\"))");

    auto sizeExpr = ExprAst::makeVecSize("v");
    assert(sizeExpr->type == CTypeKind::U64);
    assert(emitProgExprLean(*sizeExpr) == "(.vecSize \"v\")");
    auto truth = ExprAst::makeUnary(ExprKind::ToBool, std::move(sizeExpr), CTypeKind::I32);
    assert(emitProgExprLean(*truth) == "(.toBool (.vecSize \"v\"))");

    // C11 emitExprLean must strictly reject C++17 AST nodes rather than silently dropping them.
    expectThrows([&]() { (void)emitExprLean(*callExpr); }, "emitExprLean rejects Call");
    expectThrows([&]() { (void)emitExprLean(*minExpr); }, "emitExprLean rejects MinOp");
    expectThrows([&]() { (void)emitExprLean(*maxExpr); }, "emitExprLean rejects MaxOp");
    expectThrows([&]() { (void)emitExprLean(*absExpr); }, "emitExprLean rejects AbsOp");
    expectThrows([&]() { (void)emitExprLean(*truth->lhs); }, "emitExprLean rejects VecSize");
    expectThrows([&]() { (void)emitExprLean(*truth); }, "emitExprLean rejects ToBool");
}

void testCppStmtCodegen() {
    auto sv = StmtAst::makeSwapVar("a", "b");
    assert(emitProgStmtLean(*sv) == "(.swapVar \"a\" \"b\")");

    auto se = StmtAst::makeSwapElem("arr", ExprAst::makeLitI32(0), ExprAst::makeLitI32(1));
    assert(emitProgStmtLean(*se) ==
           "(.swapElem \"arr\" (.litI32 (BitVec.ofInt 32 (0))) (.litI32 (BitVec.ofInt 32 (1))))");

    auto push = StmtAst::makeVecPush("arr", ExprAst::makeLitI32(42));
    assert(emitProgStmtLean(*push) == "(.vecPush \"arr\" (.litI32 (BitVec.ofInt 32 (42))))");

    auto pop = StmtAst::makeVecPop("arr");
    assert(emitProgStmtLean(*pop) == "(.vecPop \"arr\")");

    auto rev = StmtAst::makeVecReverse("arr");
    assert(emitProgStmtLean(*rev) == "(.vecReverse \"arr\")");

    std::vector<std::unique_ptr<ExprAst>> vargs;
    vargs.push_back(ExprAst::makeVar("x", CTypeKind::I32));
    auto cv = StmtAst::makeCallVoid("helper", std::move(vargs));
    assert(emitProgStmtLean(*cv) == "(.callVoid \"helper\" [(.var \"x\")])");

    // C11 emitStmtLean must strictly reject C++17 statement nodes.
    expectThrows([&]() { (void)emitStmtLean(*sv); }, "emitStmtLean rejects SwapVar");
    expectThrows([&]() { (void)emitStmtLean(*push); }, "emitStmtLean rejects VecPush");
    expectThrows([&]() { (void)emitStmtLean(*rev); }, "emitStmtLean rejects VecReverse");
    expectThrows([&]() { (void)emitStmtLean(*cv); }, "emitStmtLean rejects CallVoid");
}

void testMultiFunctionEmit() {
    ProgramAst prog;
    prog.entryName = "is_even";

    FunctionAst fEven;
    fEven.name = "is_even";
    fEven.retType = CTypeKind::I32;
    fEven.params.push_back({"n", CTypeKind::I32});
    std::vector<std::unique_ptr<ExprAst>> oddArgs;
    oddArgs.push_back(ExprAst::makeBinary(
        ExprKind::Sub, CTypeKind::I32,
        ExprAst::makeVar("n", CTypeKind::I32),
        ExprAst::makeLitI32(1)));
    fEven.body = StmtAst::makeIf(
        ExprAst::makeBinary(
            ExprKind::Eq, CTypeKind::I32,
            ExprAst::makeVar("n", CTypeKind::I32),
            ExprAst::makeLitI32(0)),
        StmtAst::makeReturn(ExprAst::makeLitI32(1)),
        StmtAst::makeReturn(ExprAst::makeCall("is_odd", CTypeKind::I32, std::move(oddArgs))));

    FunctionAst fOdd;
    fOdd.name = "is_odd";
    fOdd.retType = CTypeKind::I32;
    fOdd.params.push_back({"n", CTypeKind::I32});
    std::vector<std::unique_ptr<ExprAst>> evenArgs;
    evenArgs.push_back(ExprAst::makeBinary(
        ExprKind::Sub, CTypeKind::I32,
        ExprAst::makeVar("n", CTypeKind::I32),
        ExprAst::makeLitI32(1)));
    fOdd.body = StmtAst::makeIf(
        ExprAst::makeBinary(
            ExprKind::Eq, CTypeKind::I32,
            ExprAst::makeVar("n", CTypeKind::I32),
            ExprAst::makeLitI32(0)),
        StmtAst::makeReturn(ExprAst::makeLitI32(0)),
        StmtAst::makeReturn(ExprAst::makeCall("is_even", CTypeKind::I32, std::move(evenArgs))));

    prog.functions.push_back(std::move(fEven));
    prog.functions.push_back(std::move(fOdd));

    const std::string lean = emitCppGeneratedLean(prog, "mutual.cpp", /*hasPre=*/true);
    expectContains(lean, "def compiledProg : C2Prop.CProg", "compiledProg header");
    expectContains(lean, "name := \"is_even\"", "is_even entry");
    expectContains(lean, "name := \"is_odd\"", "is_odd entry");
    expectContains(lean, "(.call \"is_odd\"", "call to is_odd");
    expectContains(lean, "(.call \"is_even\"", "call to is_even");
    expectContains(lean, "is_evenPre", "precondition reference");
    expectContains(lean, "is_evenSpec", "spec reference");
    expectContains(lean, "C2Prop.ExecProgCall compiledProg \"is_even\"", "selected entry");

    prog.entryName = "is_odd";
    const auto odd = emitCppGeneratedLean(prog, "mutual.cpp", /*hasPre=*/false);
    expectContains(odd, "C2Prop.ExecProgCall compiledProg \"is_odd\"", "alternate entry");
    expectContains(odd, "is_oddSpec n", "alternate specification");
    prog.entryName = "missing";
    expectThrows([&] { (void)emitCppGeneratedLean(prog, "mutual.cpp", false); }, "unknown entry");
    prog.entryName.clear();
    expectThrows([&] { (void)emitCppGeneratedLean(prog, "mutual.cpp", false); }, "ambiguous entry");
    expectThrows([] { (void)emitCppGeneratedLean({}, "empty.cpp", false); }, "empty program");
}

void testCppPostconditions() {
    ProgramAst prog;
    FunctionAst fn;
    fn.name = "check";
    fn.retType = CTypeKind::I32;
    fn.returnsBool = true;
    fn.params = {{"a", CTypeKind::I32, Passing::MutRef, false, "int"},
                 {"b", CTypeKind::I32, Passing::ConstRef, false, "int"},
                 {"flag", CTypeKind::I32, Passing::Value, true}};
    fn.body = StmtAst::makeReturn(ExprAst::makeVar("flag", CTypeKind::I32));
    prog.functions.push_back(std::move(fn));
    const auto lean = emitCppGeneratedLean(prog, "check.cpp", false, true);
    expectContains(lean, "refs := [\"a\", \"b\"]", "reference parameters");
    expectContains(lean, "(flag : Bool)", "boolean parameter");
    expectContains(lean, "C2Prop.validRefs", "alias layouts");
    expectContains(lean, "out' = C2Prop.boolToI32 (checkSpec a b flag)", "boolean result");
    expectContains(lean, "checkPost a b flag frame'.snapshot", "postcondition");

    auto& param = prog.functions.front().params[1];
    param.isBool = true;
    param.refType = "bool";
    const auto separate = emitCppGeneratedLean(prog, "check.cpp", false);
    assert(separate.find("validRefs") == std::string::npos);
    assert(separate.find("checkPost") == std::string::npos);
}

void testOptEquivalenceOnly() {
    FunctionAst origFn, optFn;
    origFn.name = "f";
    origFn.retType = CTypeKind::I32;
    origFn.params.push_back({"x", CTypeKind::I32});
    origFn.body = StmtAst::makeReturn(ExprAst::makeVar("x", CTypeKind::I32));
    optFn.name = "f";
    optFn.retType = CTypeKind::I32;
    optFn.params.push_back({"x", CTypeKind::I32});
    optFn.body = StmtAst::makeReturn(ExprAst::makeVar("x", CTypeKind::I32));

    const std::string lean = emitOptGeneratedLean(origFn, optFn, "orig.c", "opt.c", /*hasPre=*/true);
    expectContains(lean, "C2Prop.Exec compiledOrig", "orig exec");
    expectContains(lean, "C2Prop.Exec compiledOpt", "opt exec");
    if (lean.find("c2 < c1") != std::string::npos) {
        std::cerr << "[FAIL] testOptEquivalenceOnly: unexpected 'c2 < c1' speedup clause\n";
        std::exit(1);
    }
}

void testC11Regression() {
    auto addExpr = ExprAst::makeBinary(
        ExprKind::Add, CTypeKind::U32,
        ExprAst::makeVar("a", CTypeKind::U32),
        ExprAst::makeLitU32(7));
    assert(emitExprLean(*addExpr) == "(.add (.var \"a\") (.litU32 (7 : BitVec 32)))");
}

} // namespace

int main() {
    testCppExprCodegen();
    testCppStmtCodegen();
    testMultiFunctionEmit();
    testCppPostconditions();
    testOptEquivalenceOnly();
    testC11Regression();
    std::cout << "ALL C++20 CODEGEN UNIT TESTS PASSED (6/6 suites)\n";
    return 0;
}
