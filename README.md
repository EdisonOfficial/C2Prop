# C2Prop（Schema v3.2）

**确定性地表达问题，非确定性地解决问题，确定性地验证结果。**

C2Prop 是一个面向 Agent 时代的轻量级 **C11 / C++17** 形式化验证框架（C++20 + Lean 4.37.1 + Shell，无 Python 运行时依赖、无 Mathlib 依赖）。它把源码与形式化规约 `Spec.lean` 机械地编译为 Lean 4 数学命题 `obligation`，并锁定 SHA-256 指纹；任何求解器（人类或 AI Agent）只需提交候选证明或反例证明，最终由 Lean 4 内核独立校验并给出四态结论之一：

- 证明 `obligation` → **`VERIFIED`**（对所有合法输入安全终止并满足规约）
- 证明 `¬ obligation` → **`REFUTED`**（给出并证实反例或未定义行为）
- 证明无效、文件被篡改或使用了未授权公理 → **`UNKNOWN`**
- 程序包含尚未建模的语言特性 → **`UNSUPPORTED`**

## 架构与信任边界

```mermaid
flowchart TD
    subgraph TCB["可信计算基 (TCB)"]
        SRC["C11 / C++17 源码"]
        SPEC["Spec.lean (Pre / Spec)"]
        FE["ClangFrontend / CppFrontend"]
        PC["PropCompiler (Schema 3.2)"]
        LIB["lean/C2Prop/*.lean"]
        KERNEL["Lean 4.37.1 内核"]
    end

    subgraph BUNDLE["哈希锁定 Bundle"]
        GEN["Generated.lean"]
        MAN["manifest.json (SHA-256)"]
    end

    subgraph UNTRUSTED["不可信求解层"]
        SOLVER["人 / AI Agent"]
        PROOF["Proof.lean"]
    end

    SRC --> FE --> PC
    SPEC --> PC
    PC --> GEN
    PC --> MAN
    LIB --> MAN
    GEN --> SOLVER --> PROOF
    MAN --> KERNEL
    LIB --> KERNEL
    GEN --> KERNEL
    PROOF --> KERNEL
```

所有内核校验均强制执行：SHA-256 完整性比对、禁用关键字扫描（`sorry` / `admit` / `axiom` / `unsafe` / `implemented_by` / `extern`）以及公理白名单审计（仅允许 `[propext, Classical.choice, Quot.sound]`）。

## 已建模语义（`lean/C2Prop/`）

- **数据类型与位宽**：`u32` / `i32`（`BitVec 32`）、`u64` / `i64`（`BitVec 64`）、`f64`（IEEE-754 位模式 `BitVec 64`）、`void` / `unit`，以及数组/`std::vector` 容器 `arrU32` / `arrI32` / `arrU64` / `arrI64` / `arrF64`（不同数组参数默认构造上互不相交）。
- **显式错误 / UB (`ExecError`)**：`unboundVar`、`arityMismatch`、`typeMismatch`、`divByZero`、`signedOverflow`、`shiftOutOfRange`、`outOfBounds`、`notAnArray`、`unsupportedCast`。
- **表达式与语句**：字面量、变量、`cast`、四则/取模/位运算/比较、短路 `&&`/`||` 与三目 `?:`、下标读写、`decl`、`assign`、`if`/`else`、`while`/`do-while`/`for`、`break`/`continue`/`return`。
- **C++17 OI/CP 扩展 (`C2Prop.CppCall`)**：多函数程序 `CProg`、互归纳大步语义 `EvalProgExpr` / `EvalProgArgs` / `ExecProgStmt`（支持**直接递归与互递归，无需 `fuel`**）、`std::min` / `std::max` / `std::abs`、`std::swap`、`std::vector` 的 `[]` / `size()` / `push_back` / `pop_back` / `std::reverse`。
- **抽象步数 (`cost`)**：所有执行判定同步记录 `cost : Nat`，支持联合验证功能正确性与时间复杂度上界。
- **明确排除范围**：复杂模板/SFINAE/`concept`、异常、虚函数与多继承、任意裸指针别名、`cin`/`cout` 流式 I/O。

## 项目结构

```text
C2Prop/
├── CMakeLists.txt
├── src/main.cpp                   # CLI 入口（按 .c / .cpp 后缀自动分派）
├── frontend/                      # Clang AST 前端与统一 IR（Ast.hpp / Json.hpp）
│   ├── ClangFrontend.{hpp,cpp}    # C11 前端
│   └── CppFrontend.cpp            # C++17 OI/CP 多函数前端
├── compiler/PropCompiler.{hpp,cpp}# Lean 4 命题编译器与 Schema 3.2 manifest
├── verifier/
│   ├── Verifier.{hpp,cpp}         # C++ 验证器封装
│   ├── verify_proof.sh            # 隔离 Lean 内核校验脚本
│   ├── run_benchmark.sh           # C11 / OI 回归基准套件（39/39 通过）
│   └── run_cpp_unit_tests.sh      # C++20 代码生成单元测试脚本
├── tests/
│   ├── run_tests.sh               # 端到端测试脚本
│   └── test_cpp_codegen.cpp       # 零外部依赖 C++20 单元测试（4 组套件）
├── lean/                          # Lean 4.37.1 语义库（零 Mathlib）
│   └── C2Prop/                    # Integer / Int64 / Float / FloatError / Syntax / Semantics / ProofLib / CppCall
└── benchmarks/                    # 38 个顶层基准目录（含 OI 10 题 + C++17/递归 5 题 + 复杂度 + ProofOpt）
```

## 当前验证结果

- **C11 / OI 回归基准（`verifier/run_benchmark.sh`）**：**39/39 通过，0 不匹配**（32 `VERIFIED`、6 `REFUTED`、0 `UNKNOWN`、1 `UNSUPPORTED`，总耗时 `176202ms`，平均 `4518ms/case`）。
  - 覆盖 10 个 OI 经典算法：`oi_fast_pow`、`oi_is_prime`、`oi_kadane`、`oi_reverse_array`、`oi_dsu`、`oi_heap`、`oi_kmp`、`oi_knapsack01`、`oi_sieve`、`oi_dijkstra`。
  - 覆盖复杂度上界（`linear_search_cost`、`binary_search_cost`、`insertion_sort_cost`、`bellman_ford`）与优化等价性（`proofopt/sum_i32`）。
- **C++17 / 递归基准（全部 `STATUS: VERIFIED`，标准公理 `[propext, Classical.choice, Quot.sound]`）**：
  - `benchmarks/cpp_rec_fact/`：递归阶乘 `fact(n)`
  - `benchmarks/cpp_rec_gcd/`：递归欧几里得 `rec_gcd(a, b)`
  - `benchmarks/cpp_mutual_rec/`：真互递归 `is_even` ↔ `is_odd`（无 `fuel`）
  - `benchmarks/cpp_vec_ops/`：`std::vector<int>&`、`std::swap`、`std::min`/`std::max`、`push_back`、`size()`
  - `benchmarks/cpp_vec_reverse_abs/`：`std::reverse`、`pop_back`、`std::abs`、`size()`
- **C++20 单元测试（`verifier/run_cpp_unit_tests.sh`）**：`ALL C++20 CODEGEN UNIT TESTS PASSED (4/4 suites)`（`-Wall -Wextra -Wpedantic -Werror` 零告警）。

## 构建与运行

```bash
# 1. 构建 Lean 4 语义库（需要 leanprover/lean4:v4.37.1）
(cd lean && lake build)

# 2. 构建 C++20 主程序（CMake 或直接 g++）
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release && cmake --build build -j
# 或无 cmake 环境直接编译：
# g++ -std=c++20 -O2 -Wall -Wextra -Wpedantic -Werror -Ifrontend -Icompiler -Iverifier \
#   src/main.cpp frontend/ClangFrontend.cpp frontend/CppFrontend.cpp \
#   compiler/PropCompiler.cpp verifier/Verifier.cpp -o build/c2prop

# 3. 运行测试与基准
bash verifier/run_cpp_unit_tests.sh
bash verifier/run_benchmark.sh   # 端到端 prepare 需要环境安装 clang / clang++
```

> 说明：`c2prop prepare` 依赖 `clang` / `clang++` 导出 AST JSON；`c2prop check` 仅依赖 `lean` / `lake` / `jq` / `sha256sum`。

## 许可证与说明

本项目当前用于学习与研究展示，核心设计原则为：最小化 TCB、显式 fail-fast 边界、零 `sorry` 与可复现的哈希绑定校验。
