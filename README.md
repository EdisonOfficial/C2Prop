# C2Prop（Schema v3.2）

**确定性地表达问题，非确定性地解决问题，确定性地验证结果。**

C2Prop 是一个面向 Agent 时代的轻量级 **C11 / C++17** 形式化验证框架（C++20 + Lean 4.37.1 + Shell，无 Python 运行时依赖、无 Mathlib 依赖），当前聚焦于 **程序正确性验证** 与 **双实现语义等价验证**：

- 证明 `obligation` → **`VERIFIED`**（对所有合法输入安全终止并满足规约，或两份实现语义等价）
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

## 核心能力与已建模语义（`lean/C2Prop/`）

- **数据类型与位宽**：`u32` / `i32`（`BitVec 32`）、`u64` / `i64`（`BitVec 64`）、`f64`（IEEE-754 位模式 `BitVec 64`）、`void` / `unit`，以及数组/`std::vector` 容器 `arrU32` / `arrI32` / `arrU64` / `arrI64` / `arrF64`（不同数组参数默认构造上互不相交）。
- **显式错误 / UB (`ExecError`)**：`unboundVar`、`arityMismatch`、`typeMismatch`、`divByZero`、`signedOverflow`、`shiftOutOfRange`、`outOfBounds`、`notAnArray`、`unsupportedCast`。
- **表达式与语句**：字面量、变量、`cast`、四则/取模/位运算/比较、短路 `&&`/`||` 与三目 `?:`、下标读写、`decl`、`assign`、`if`/`else`、`while`/`do-while`/`for`、`break`/`continue`/`return`。
- **C++17 OI/CP 扩展 (`C2Prop.CppCall`)**：多函数程序 `CProg`、互归纳大步语义 `EvalProgExpr` / `EvalProgArgs` / `ExecProgStmt`（支持**直接递归与互递归，无需 `fuel`**）、`std::min` / `std::max` / `std::abs`、`std::swap`、`std::vector` 的 `[]` / `size()` / `push_back` / `pop_back` / `std::reverse`。
- **双实现语义等价验证（`c2prop opt-prepare`）**：对两份同签名的 C11 实现生成等价性命题。有返回值的函数要求两次执行得到相同的返回值，`void` 函数比较两个输出环境中名为 `a` 的变量。两次执行的步数分别记录为 `c1` 和 `c2`，可相等或各自取不同的值。
- **明确排除范围**：复杂模板/SFINAE/`concept`、异常、虚函数与多继承、任意裸指针别名、`cin`/`cout` 流式 I/O。

## 项目结构

```text
C2Prop/
├── CMakeLists.txt
├── src/main.cpp                   # CLI 入口（prepare / opt-prepare / check）
├── frontend/                      # Clang AST 前端与统一 IR（Ast.hpp / Json.hpp）
│   ├── ClangFrontend.{hpp,cpp}    # C11 前端
│   └── CppFrontend.cpp            # C++17 OI/CP 多函数前端
├── compiler/PropCompiler.{hpp,cpp} # Lean 4 命题编译器与 Schema 3.2 manifest
├── verifier/
│   ├── Verifier.{hpp,cpp}         # C++ 验证器封装
│   ├── verify_proof.sh            # 隔离 Lean 内核校验脚本
│   ├── run_benchmark.sh           # C11 / C++17 / OI / 等价性回归（41 个用例）
│   └── run_cpp_unit_tests.sh      # C++20 代码生成单元测试脚本
├── tests/
│   ├── run_tests.sh               # 端到端测试脚本
│   └── test_cpp_codegen.cpp       # 零外部依赖 C++20 单元测试（5 组套件）
├── lean/                          # Lean 4.37.1 语义库（零 Mathlib）
│   └── C2Prop/                    # Integer / Int64 / Float / FloatError / Syntax / Semantics / ProofLib / CppCall
└── benchmarks/                    # 36 个顶层基准目录（含 OI 10 题 + C++17/递归 5 题 + 等价性对比）
```

## 当前验证状态

测试环境为 Debian 13（x86_64）、GCC 14.2.0、Clang 19.1.7 和 Lean 4.37.1。

- **C++20 代码生成单元测试**通过 5/5 组，覆盖多函数入口选择与 `opt-prepare` 的语义等价命题。编译选项为 `-Wall -Wextra -Wpedantic -Werror`。
- **端到端测试**通过 38/38 项，覆盖规约匹配、入口歧义、向量区间、临时对象、验证结果、退出码、生成结果的可复现性和证明包完整性。
- **完整回归**的 41/41 个用例均符合预期，其中 34 个 `VERIFIED`、6 个 `REFUTED`、1 个 `UNSUPPORTED`。用例覆盖 C11、5 个 C++17 样例、10 个 OI 经典算法以及 `proofopt/sum_i32` 的正例和反例。

### C++17 回归样例

以下 5 个样例已纳入默认回归。单独运行 `bash verifier/run_benchmark.sh --cpp` 可以逐项查看 Lean 的判定和公理审计结果。

| 样例 | 验证入口 | 验证内容 | 实测状态 |
| --- | --- | --- | --- |
| [递归阶乘](benchmarks/cpp_rec_fact/) | `fact` | 在 0 到 12 的输入范围内，递归结果等于数学阶乘 | `VERIFIED` |
| [递归最大公约数](benchmarks/cpp_rec_gcd/) | `rec_gcd` | 非负整数上的欧几里得递归结果等于 `Nat.gcd` | `VERIFIED` |
| [奇偶互递归](benchmarks/cpp_mutual_rec/) | `is_even` | 在 0 到 1000 的输入范围内，偶数返回 1，奇数返回 0 | `VERIFIED` |
| [向量交换与追加](benchmarks/cpp_vec_ops/) | `vec_minmax_swap` | 交换元素并追加最大值与最小值之差后，返回原长度加 1 | `VERIFIED` |
| [向量反转与绝对值](benchmarks/cpp_vec_reverse_abs/) | `vec_reverse_abs` | 反转并移除末项后，返回原末项的绝对值与新长度之和 | `VERIFIED` |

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
bash tests/run_tests.sh
bash verifier/run_benchmark.sh   # 端到端 prepare 需要环境安装 clang / clang++
```

### 验证多函数 C++17 程序

`prepare` 对 `.cpp`、`.cc` 和 `.cxx` 文件使用 Clang 的 C++17 前端。单函数程序直接使用该函数。多函数程序按 `Spec.lean` 中以 `def` 或 `abbrev` 声明的 `<函数名>Spec` 匹配入口。匹配唯一时自动选择，存在多个候选时用 `--entry` 指定。对应的 `<函数名>Pre` 会成为验证前提。

例如，`mutual.cpp` 中的 `is_even` 和 `is_odd` 互相调用。`is_evenSpec` 选中 `is_even`，下面的命令显式指定同一入口。

```bash
example=benchmarks/cpp_mutual_rec
build/c2prop prepare "$example/mutual.cpp" --spec "$example/Spec.lean" \
  --entry is_even --out build/mutual
build/c2prop check "$example/Proof_ok.lean" --bundle build/mutual
```

前端按函数名解析调用，向量反转支持同一容器的完整区间 `std::reverse(v.begin(), v.end())`。`prepare` 对同名重载定义、带析构副作用的临时对象语句以及部分区间反转返回 `UNSUPPORTED`。

> 说明：`c2prop prepare` / `opt-prepare` 依赖 `clang` / `clang++` 导出 AST JSON；`c2prop check` 仅依赖 `lean` / `lake` / `jq` / `sha256sum`。底层 Lean 操作语义保留 `cost` 字段以兼容既有证明与后续扩展，但命题编译器当前仅生成正确性与语义等价性义务。
