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
        SOLVER["人 / c2prop prove / AI Agent"]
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

- **数据类型与位宽**：`u32` / `i32`（`BitVec 32`）、`u64` / `i64`（`BitVec 64`）、`f64`（IEEE-754 位模式 `BitVec 64`）、`void` / `unit`，以及数组/`std::vector` 容器 `arrU32` / `arrI32` / `arrU64` / `arrI64` / `arrF64`（C11 的数组参数各自独立，C++17 的引用可共享同一对象）。
- **显式错误 / UB (`ExecError`)**：`unboundVar`、`arityMismatch`、`typeMismatch`、`divByZero`、`signedOverflow`、`shiftOutOfRange`、`outOfBounds`、`notAnArray`、`unsupportedCast`。
- **表达式与语句**：字面量、变量、`cast`、四则/取模/位运算/比较、短路 `&&`/`||` 与三目 `?:`、下标读写、`decl`、`assign`、`if`/`else`、`while`/`do-while`/`for`、`break`/`continue`/`return`。
- **C++17 OI/CP 扩展 (`C2Prop.CppCall`)**：多函数程序 `CProg`、互归纳大步语义 `EvalProgExpr` / `EvalProgArgs` / `ExecProgStmt`（支持**直接递归与互递归，无需 `fuel`**）、`std::min` / `std::max` / `std::abs`、`std::swap`、`std::vector` 的 `[]` / `size()` / `push_back` / `pop_back` / `std::reverse`。
- **双实现语义等价验证（`c2prop opt-prepare`）**：对两份同签名的 C11 实现生成等价性命题。有返回值的函数要求两次执行得到相同的返回值，`void` 函数比较两个输出环境中名为 `a` 的变量。两次执行的步数分别记录为 `c1` 和 `c2`，可相等或各自取不同的值。
- **明确排除范围**：复杂模板/SFINAE/`concept`、异常、虚函数与多继承、任意裸指针别名、`cin`/`cout` 流式 I/O。

## 项目结构

```text
C2Prop/
├── CMakeLists.txt
├── src/main.cpp                   # CLI 入口（prepare / opt-prepare / prove / check）
├── frontend/                      # Clang AST 前端与统一 IR（Ast.hpp / Json.hpp）
│   ├── ClangFrontend.{hpp,cpp}    # C11 前端
│   └── CppFrontend.cpp            # C++17 OI/CP 多函数前端
├── compiler/PropCompiler.{hpp,cpp} # Lean 4 命题编译器与 Schema 3.2 manifest
├── prover/                        # 可选的 API 证明生成模块
│   ├── ApiClient.{hpp,cpp}        # libcurl 请求与响应解析
│   ├── Prover.{hpp,cpp}           # 证明上下文、诊断反馈与逐轮验证
│   ├── ProofText.{hpp,cpp}        # 提取 Lean 源码、按行号应用修正
│   └── check_candidate.sh         # 隔离模型代码后运行独立验证器
├── verifier/
│   ├── Verifier.{hpp,cpp}         # C++ 验证器封装
│   ├── verify_proof.sh            # 隔离 Lean 内核校验脚本
│   ├── run_benchmark.sh           # C11 / C++17 / OI / 等价性回归（48 个用例）
│   └── run_cpp_unit_tests.sh      # C++20 代码生成单元测试脚本
├── tests/
│   ├── run_tests.sh               # 端到端测试脚本
│   ├── SpecChecks.lean            # 算法规约的正例、反例与边界性质
│   ├── ArraySpecChecks.lean       # 查找与最大值规约的独立性质证明
│   ├── test_prover.mjs            # 可选模块的本地 HTTP 集成测试
│   ├── test_cpp_codegen.cpp       # C++20 代码生成单元测试（6 组套件）
│   └── test_cpp_runtime.cpp       # 原生 C++17 引用与容器行为对照
├── lean/                          # Lean 4.37.1 语义库（零 Mathlib）
│   └── C2Prop/                    # Integer / Int64 / Float / FloatError / Syntax / Semantics / ProofLib / CppCall
└── benchmarks/                    # 42 个顶层基准目录（含 OI 10 题、C++17 用例与等价性对比）
```

## 当前验证状态

测试环境为 Debian 13（x86_64）、GCC 14.2.0、Clang 19.1.7 和 Lean 4.37.1。

- **C++20 代码生成单元测试**通过 6/6 组，覆盖布尔转换、引用别名、后置条件、多函数入口选择与 `opt-prepare` 的语义等价命题。编译选项为 `-Wall -Wextra -Wpedantic -Werror`。
- **端到端测试**通过 56/56 项，覆盖算法规约正反例、原生 C++17 行为、规约匹配、声明解析、求值顺序、向量区间、临时对象、验证结果、退出码、生成结果的可复现性和证明包完整性。
- **可选 API 模块**通过 50/50 项本地集成测试，覆盖纠错次数与提前停止、逐轮诊断反馈、行号替换、完整文件修正、流式输出、C++ 入口选择、证明与反证、错误响应和超时。模拟服务提供候选代码，Lean 实际验证证明。
- **全仓回归**的 48/48 个用例均符合预期，其中 40 个 `VERIFIED`、7 个 `REFUTED`、1 个 `UNSUPPORTED`。用例覆盖 C11、12 个 C++17 样例、10 个 OI 经典算法以及 `proofopt/sum_i32` 的正例和反例。

### 算法规约与反例

[Dijkstra 的规约](benchmarks/oi_dijkstra/Spec.lean) 将邻接矩阵中小于 `INF` 的非负权重视为有向边，`INF` 表示缺边。对每个顶点，结果等于源点到它的最短路长度与 `INF` 中的较小值。不可达点的结果为 `INF`。

[Lean 证明](benchmarks/oi_dijkstra/Proof_ok.lean) 从源点的空路径开始，每次成功松弛都沿一条实际边延长路径。因此，每个小于 `INF` 的距离都有等长路径作为见证（`Realized`）。再沿任意路径归纳，证明输出距离小于等于该路径的代价（`Optimal`）。这两条性质与距离上限共同确定输出。访问标记为 1 当且仅当距离小于 `INF`。

[规约测试](tests/SpecChecks.lean) 直接将候选输出送入规约，由 `bash tests/run_tests.sh` 运行。下表中的图均以 0 为源点，`INF = 10`。

| 输入 | 满足规约的输出 | 检查要点 |
| --- | --- | --- |
| 仅有边 `0 → 1`，权重 5 | `dist = [0, 5]` | 从 0 到 1 的路径代价为 5，Dijkstra 和 Bellman–Ford 均排除 `[0, 0]` |
| 仅有边 `0 → 1`，权重 0 | `dist = [0, 0]` | 与上一行对照，零权边本身就是见证 |
| 顶点 1 不可达 | `dist = [0, 10]`，`vis = [1, 0]` | `INF` 同时用于不可达点和最短路代价达到上限的点 |
| `0 → 2` 代价 8，经顶点 1 的代价为 `2 + 3` | `dist = [0, 2, 5]` | 直达路径真实存在，`[0, 2, 8]` 仍违反最优性 |
| [前缀和](benchmarks/prefix_sum/Spec.lean) 输入 `[2, 3]` | `[2, 5]` | 逐项检查前缀和，并保留有效区间外的原值 |
| [KMP](benchmarks/oi_kmp/Spec.lean) 输入 `[7, 7]` | `[0, 1]` | 最长匹配长度是 1，`[0, 0]` 只匹配了空串 |
| [最小堆下沉](benchmarks/oi_heap/Spec.lean) 数组 `[2, 1]`，堆长 1 | `[2, 1]` | `[1, 2]` 将堆外元素换进了有效区间 |

[数组规约检查](tests/ArraySpecChecks.lean) 还证明了三个递归参考函数的结果性质。线性查找返回目标首次出现的位置，二分查找在有序区间内返回一个匹配下标。目标缺失时，两者都返回 `-1`。数组最大值既是有效区间中的一个元素，又大于等于区间内的每个元素。

### C++17 回归样例

以下 12 个样例已纳入默认回归，其中 11 个正例和 1 个反例。单独运行 `bash verifier/run_benchmark.sh --cpp` 可以逐项查看 Lean 的判定和公理审计结果。

| 样例 | 验证入口 | 验证内容 | 实测状态 |
| --- | --- | --- | --- |
| [递归阶乘](benchmarks/cpp_rec_fact/) | `fact` | 在 0 到 12 的输入范围内，递归结果等于数学阶乘 | `VERIFIED` |
| [递归最大公约数](benchmarks/cpp_rec_gcd/) | `rec_gcd` | 非负整数上的欧几里得递归结果等于 `Nat.gcd` | `VERIFIED` |
| [奇偶互递归](benchmarks/cpp_mutual_rec/) | `is_even` | 在 0 到 1000 的输入范围内，偶数返回 1，奇数返回 0 | `VERIFIED` |
| [向量交换与追加](benchmarks/cpp_vec_ops/) | `vec_minmax_swap` | 前两项互换，其余元素保持原值，末尾追加差值，返回原长度加 1 | `VERIFIED` |
| [向量反转与绝对值](benchmarks/cpp_vec_reverse_abs/) | `vec_reverse_abs` | 最终向量等于输入反转后去掉末项，返回原末项的绝对值与新长度之和 | `VERIFIED` |
| [引用与多层调用](benchmarks/cpp_ref_alias/) | `alias_sum` | 别名共享更新，提前返回后保留修改，调用者能读取新值 | `VERIFIED` |
| [临时值与只读引用](benchmarks/cpp_ref_temp/) | `with_temp` | `+x` 产生的临时值保留自增前的值 | `VERIFIED` |
| [共享或独立的入口参数](benchmarks/cpp_ref_pair/) | `clear_pair` | 两个引用在所有有效的别名关系下都指向值为零的对象 | `VERIFIED` |
| [循环与同名函数](benchmarks/cpp_continue/) | `count_two` | 两次 `continue` 后退出，将布尔值提升为 1，调用自定义 `max` 得到 3 | `VERIFIED` |
| [布尔短路与写回](benchmarks/cpp_bool_effect/) | `gated` | 开关关闭时保留原值，开启时取反并返回新值 | `VERIFIED` |
| [向量跨函数写回](benchmarks/cpp_vec_append/append.cpp) | `append_size` | 写回追加 7 的向量，并以 `size_t` 返回长度 | `VERIFIED` |
| [向量内容反例](benchmarks/cpp_vec_append/append_buggy.cpp) | `append_size` | 空向量追加 0 时长度正确，元素值违反后置条件 | `REFUTED` |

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

### 使用 API 生成证明与自动纠错

`prove` 复用 `prepare` 的 C11 / C++17 前端和 `--entry` 入口选择。首次生成后，独立验证器逐轮检查完整的 `Proof.lean`。验证通过即停止，包括证明成立的 `VERIFIED` 和反证成立的 `REFUTED`。

**默认最多纠错 2 次**，加上首次生成，最多调用 3 次 API。用 `--max-repairs N` 指定本次纠错上限，取值为非负整数。设为 `0` 时只生成一次。命令行优先于环境变量 `C2PROP_MAX_REPAIRS`。

默认构建保留原有依赖。启用此功能需要 libcurl 开发文件。自动验证在 Linux 上使用 Bubblewrap 隔离模型生成的代码，运行环境需允许创建用户命名空间。以 Debian 为例，额外安装 `libcurl4-openssl-dev` 和 `bubblewrap`，并预先安装项目指定的 Lean 工具链。

```bash
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DC2PROP_ENABLE_PROVER=ON
cmake --build build -j

export C2PROP_BASE_URL="https://api.example.com/v1"
export C2PROP_MODEL="your-model"
read -rsp 'API key ' C2PROP_API_KEY
echo
export C2PROP_API_KEY
build/c2prop prove benchmarks/add_u32/add_ok.c \
  --spec benchmarks/add_u32/Spec.lean --out build/add-proof --max-repairs 2
unset C2PROP_API_KEY
```

将示例地址和模型名替换为服务商提供的值。使用 Responses 协议时，在运行前加上 `export C2PROP_API_FORMAT=responses`。密钥使用 Bearer 认证。基础地址支持 HTTPS，本地测试可用回环地址的 HTTP 服务。

| 环境变量 | 用途 |
| --- | --- |
| `C2PROP_BASE_URL` | 必填，填入含版本前缀的 API 基础地址 |
| `C2PROP_API_KEY` | 必填，进程从环境读取，随后从子进程环境移除 |
| `C2PROP_MODEL` | 必填，服务商提供的模型 ID |
| `C2PROP_API_FORMAT` | 默认 `chat`，调用 `/chat/completions`。设为 `responses` 则调用 `/responses`，请求流式返回并等待完成事件 |
| `C2PROP_MAX_REPAIRS` | 首次生成后的最大纠错次数，默认 2 |
| `C2PROP_TIMEOUT_SECONDS` | 单次请求超时，默认 180 秒，范围为 1 至 600 秒。Dijkstra 等较长证明可设为 600 秒 |

**发送内容**包括 `Generated.lean`（含文件名和程序表示）、`Spec.lean` 全文、Lean 版本、相关语义定义和基础引理。纠错时还会发送上一轮带行号的证明和验证诊断（最多 64 KiB）。使用外部服务前请确认这些内容适合共享。每轮请求均可能计费。

**纠错流程**只在验证器指出候选证明的问题且仍有剩余次数时继续。模型可返回完整 Lean 文件，或用 `<<<REPLACE FIRST LAST>>>` 和 `<<<END>>>` 包住替换内容。每个范围使用上一轮证明从 1 开始的行号，包含首尾两行。程序先检查所有范围，再一起应用到证明副本。每轮都使用相同的命题、规约和独立验证器，在只读输入、私有临时目录和隔离网络中验证，单轮限时 300 秒。

**输出**默认保存到 `c2prop_bundle/`，也可用 `--out` 指定新目录或空目录。根目录中的 `Proof.lean` 是最近一次交给验证器的候选，`diagnostics.txt` 记录最终检查结果或出错原因。发起纠错前会将当轮证明和完整日志归档到 `attempts/0/`（首次生成）、`attempts/1/`（第一次纠错）等目录。`REPAIR: 1/2` 表示正在请求两次纠错中的第一次，最终判定由唯一的 `STATUS` 行给出。

接口错误、超时、响应中断、修改范围无效或输入完整性检查失败时，程序停止并返回 `UNKNOWN`。Responses 协议允许最多 16 MiB 的传输数据以容纳流式事件，模型正文和每份证明各限 2 MiB。

| 结果 | 退出码 |
| --- | --- |
| `VERIFIED` 或 `REFUTED` | 0 |
| `UNKNOWN`，包括接口错误、超时和候选验证失败 | 1 |
| 命令参数或环境配置错误 | 2 |
| `UNSUPPORTED`，前端遇到尚未建模的特性 | 3 |

可用 `node tests/test_prover.mjs` 运行本地模拟服务测试。测试使用 Node.js 18 或更高版本的内置模块，配合实际的 Lean 验证器，凭据和模型响应都由测试提供。

### 验证多函数 C++17 程序

`prepare` 对 `.cpp`、`.cc` 和 `.cxx` 文件使用 Clang 的 C++17 前端。单函数程序直接使用该函数。多函数程序按 `Spec.lean` 中以 `def` 或 `abbrev` 声明的 `<函数名>Spec` 匹配入口。匹配唯一时自动选择，存在多个候选时用 `--entry` 指定。对应的 `<函数名>Pre` 会成为验证前提。

例如，`mutual.cpp` 中的 `is_even` 和 `is_odd` 互相调用。`is_evenSpec` 选中 `is_even`，下面的命令显式指定同一入口。

```bash
example=benchmarks/cpp_mutual_rec
build/c2prop prepare "$example/mutual.cpp" --spec "$example/Spec.lean" \
  --entry is_even --out build/mutual
build/c2prop check "$example/Proof_ok.lean" --bundle build/mutual
```

### C++17 引用和返回后的状态

对于具名的标量和向量，`T&` 与 `const T&` 保留对象身份。把同一个对象传给多个引用时，所有引用都能读到最新写入的值。把相同的值存进不同对象时，各自的修改相互独立。示例 [alias.cpp](benchmarks/cpp_ref_alias/alias.cpp) 将同一对象转发两次，[temp.cpp](benchmarks/cpp_ref_temp/temp.cpp) 则用 `+x` 为只读引用创建临时值。

- 入口有多个同类型引用时，证明覆盖共享对象和独立对象的情形。`validRefs` 要求指向同一对象的形参具有一致的初值。
- `ExecProgCall` 记录返回值和最终的 `ProgFrame`。表达式、短路判断、循环条件和提前返回都会传递最新状态。`do-while` 执行 `continue` 后先判断条件。
- `bool` 在入口规约中使用 Lean 的 `Bool`。执行时标量到布尔值的转换产生 0 或 1。目标平台为 x86_64 Linux，`vector::size()` 产生 64 位无符号数，转成 `int` 时保留低 32 位。

有返回值的入口用 `<函数名>Spec` 描述结果。在 `Spec.lean` 中再定义 `<函数名>Post`，生成的命题会同时检查返回值和最终环境。两个条件共用同一次执行。以 [追加向量元素](benchmarks/cpp_vec_append/) 为例，返回长度和完整向量分别满足以下规约。

```lean
def append_sizeSpec (a : List C2Prop.I32) : Nat := a.length + 1

def append_sizePost (a : List C2Prop.I32) (env : C2Prop.Env) : Prop :=
  env.lookup "a" = some (.arrI32 (a ++ [7]))
```

`manifest.json` 的 `has_postcondition` 标明是否生成了附加的 `Post` 条件。对于 `void` 入口，`Spec` 直接接收原始参数和最终环境，见 [clear_pairSpec](benchmarks/cpp_ref_pair/Spec.lean)。迁移旧版 C++ 证明时，请重新运行 `prepare`，并在证明中为表达式和函数调用提供执行后的状态。

前端按 Clang 选中的声明区分用户函数和标准库函数。向量反转覆盖同一容器的完整区间 `std::reverse(v.begin(), v.end())`。对于元素引用、返回引用、同名重载定义、带析构副作用的临时对象、部分区间反转以及可能依赖操作数求值顺序的写入，`prepare` 返回 `UNSUPPORTED`。将有副作用的调用拆成独立语句，可以明确执行顺序。

> 说明：`c2prop prepare` / `opt-prepare` 依赖 `clang` / `clang++` 导出 AST JSON；`c2prop check` 仅依赖 `lean` / `lake` / `jq` / `sha256sum`。底层 Lean 操作语义保留 `cost` 字段以兼容既有证明与后续扩展，但命题编译器当前仅生成正确性与语义等价性义务。
