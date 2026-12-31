#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
C2PROP="$REPO_ROOT/build/c2prop"
BENCH="$REPO_ROOT/benchmarks"
TMP_TEST="$(mktemp -d /tmp/c2prop_tests_XXXXXX)"
trap 'rm -rf "$TMP_TEST"' EXIT

PASS=0
FAIL=0

assert_eq() {
  local label="$1"
  local actual="$2"
  local expected="$3"
  if [[ "$actual" == "$expected" ]]; then
    echo "[PASS] $label"
    PASS=$((PASS + 1))
  else
    echo "[FAIL] $label (expected '$expected', got '$actual')"
    FAIL=$((FAIL + 1))
  fi
}

run_case() {
  local name="$1"
  local cfile="$2"
  local specfile="$3"
  local prooffile="$4"
  local expected="$5"
  local bundle="$TMP_TEST/bundle_$name"

  echo ""
  echo "=== Case: $name (expect $expected) ==="
  "$C2PROP" prepare "$cfile" --spec "$specfile" --out "$bundle" >/dev/null
  set +e
  local out
  out="$("$C2PROP" check "$prooffile" --bundle "$bundle" 2>&1)"
  local rc=$?
  set -e
  local status
  status="$(printf '%s\n' "$out" | awk '/^STATUS:/{print $2}' | tail -n 1)"
  if [[ "$status" != "$expected" ]]; then
    echo "$out"
  else
    printf '%s\n' "$out" | grep -E '^(AXIOMS|TOOLCHAIN|STATUS):' || true
  fi
  assert_eq "$name verdict" "$status" "$expected"
  if [[ "$expected" == "VERIFIED" || "$expected" == "REFUTED" ]]; then
    assert_eq "$name exit code 0" "$rc" "0"
  else
    assert_eq "$name non-zero exit" "$((rc != 0))" "1"
  fi
}

# Check the benchmark specifications on known good and bad outputs.
# Keep Lake products out of the repository and use the pinned toolchain.
echo ""
echo "=== Case: Algorithm specification checks ==="
(
  export PATH="$HOME/.elan/bin:$PATH"
  specs="$TMP_TEST/specs"
  mkdir -p "$specs"
  cp -r "$REPO_ROOT"/lean/{lean-toolchain,lakefile.toml,C2Prop.lean,C2Prop} "$specs/"
  cp "$REPO_ROOT"/tests/{SpecChecks,ArraySpecChecks}.lean "$specs/"
  cd "$specs"
  lake build C2Prop
  export LEAN_PATH="$specs/.lake/build/lib/lean:$specs"
  for bench in array_max bellman_ford binary_search linear_search \
               oi_dijkstra oi_heap oi_kmp prefix_sum; do
    mkdir -p "benchmarks/$bench"
    cp "$BENCH/$bench/Spec.lean" "benchmarks/$bench/"
    lean -o "benchmarks/$bench/Spec.olean" "benchmarks/$bench/Spec.lean"
  done
  lean -DwarningAsError=true SpecChecks.lean
  lean -DwarningAsError=true ArraySpecChecks.lean
)
echo "[PASS] Algorithm specification checks"
PASS=$((PASS + 1))

# Phase 1 regression tests
run_case "add_ok"     "$BENCH/add_u32/add_ok.c"    "$BENCH/add_u32/Spec.lean" "$BENCH/add_u32/Proof_ok.lean"     "VERIFIED"
run_case "add_buggy"  "$BENCH/add_u32/add_buggy.c" "$BENCH/add_u32/Spec.lean" "$BENCH/add_u32/Proof_refute.lean" "REFUTED"

# Phase 2 branch & local variable tests
run_case "max2"       "$BENCH/max2/max2.c"         "$BENCH/max2/Spec.lean"    "$BENCH/max2/Proof_ok.lean"        "VERIFIED"
run_case "max3"       "$BENCH/max3/max3.c"         "$BENCH/max3/Spec.lean"    "$BENCH/max3/Proof_ok.lean"        "VERIFIED"

# Phase 2 signed UB tests
run_case "abs_safe"   "$BENCH/abs_i32/abs_i32.c"   "$BENCH/abs_i32/Spec_safe.lean" "$BENCH/abs_i32/Proof_safe.lean"      "VERIFIED"
run_case "abs_ub"     "$BENCH/abs_i32/abs_i32.c"   "$BENCH/abs_i32/Spec_ub.lean"   "$BENCH/abs_i32/Proof_ub_refute.lean" "REFUTED"
run_case "div_ub"     "$BENCH/div_i32/div_i32.c"   "$BENCH/div_i32/Spec.lean"      "$BENCH/div_i32/Proof_ub_refute.lean" "REFUTED"

# Phase 2 loop invariant & termination tests
run_case "sum_to_n"   "$BENCH/sum_to_n/sum_to_n.c" "$BENCH/sum_to_n/Spec.lean" "$BENCH/sum_to_n/Proof_ok.lean"   "VERIFIED"
run_case "mul_loop"   "$BENCH/mul_loop/mul_loop.c" "$BENCH/mul_loop/Spec.lean" "$BENCH/mul_loop/Proof_ok.lean"   "VERIFIED"
run_case "gcd"        "$BENCH/gcd/gcd.c"           "$BENCH/gcd/Spec.lean"      "$BENCH/gcd/Proof_ok.lean"        "VERIFIED"

# Deterministic reproducibility
echo ""
echo "=== Case: Determinism ==="
"$C2PROP" prepare "$BENCH/gcd/gcd.c" --spec "$BENCH/gcd/Spec.lean" --out "$TMP_TEST/bundle_gcd_2" >/dev/null
if cmp -s "$TMP_TEST/bundle_gcd/Generated.lean" "$TMP_TEST/bundle_gcd_2/Generated.lean" && \
   cmp -s "$TMP_TEST/bundle_gcd/manifest.json" "$TMP_TEST/bundle_gcd_2/manifest.json"; then
  echo "[PASS] Deterministic Generated.lean and manifest.json for gcd"
  PASS=$((PASS + 1))
else
  echo "[FAIL] Non-deterministic output detected"
  FAIL=$((FAIL + 1))
fi

# Unsupported construct rejection (pointer)
echo ""
echo "=== Case: unsupported_ptr (expect UNSUPPORTED) ==="
set +e
OUT_PTR="$("$C2PROP" prepare "$BENCH/unsupported_ptr.c" --spec "$BENCH/max2/Spec.lean" --out "$TMP_TEST/bundle_ptr" 2>&1)"
RC_PTR=$?
set -e
STATUS_PTR="$(printf '%s\n' "$OUT_PTR" | awk '/^STATUS:/{print $2}')"
assert_eq "pointer status" "$STATUS_PTR" "UNSUPPORTED"
assert_eq "pointer exit code 3" "$RC_PTR" "3"

echo ""
echo "=== Case: C++17 entry selection ==="
MUTUAL="$BENCH/cpp_mutual_rec/mutual.cpp"
CPP_SPEC="$TMP_TEST/MutualSpec.lean"
CPP_BUNDLE="$TMP_TEST/bundle_mutual"
cp "$BENCH/cpp_mutual_rec/Spec.lean" "$CPP_SPEC"
cat >> "$CPP_SPEC" <<'EOF'

-- def is_oddSpec (n : C2Prop.I32) := 0
/- /- nested comment -/ abbrev is_oddSpec := is_evenSpec -/
def exampleText := "def is_oddSpec := is_evenSpec"
EOF
"$C2PROP" prepare "$MUTUAL" --spec "$CPP_SPEC" --out "$CPP_BUNDLE" >/dev/null
assert_eq "inferred C++ entry" "$(jq -r .function_name "$CPP_BUNDLE/manifest.json")" "is_even"
assert_eq "inferred precondition" "$(jq -r .has_precondition "$CPP_BUNDLE/manifest.json")" "true"
assert_eq "entry in generated call" "$(grep -c 'ExecProgCall compiledProg "is_even"' "$CPP_BUNDLE/Generated.lean")" "1"

assert_prepare_error() {
  local label="$1" expected="$2" rc=0
  shift 2
  "$C2PROP" prepare "$@" --out "$TMP_TEST/rejected" >"$TMP_TEST/prepare.log" 2>&1 || rc=$?
  assert_eq "$label" "$rc" "$expected"
  if [[ "$rc" != "$expected" ]]; then cat "$TMP_TEST/prepare.log"; fi
}

echo 'abbrev is_oddSpec (n : C2Prop.I32) : Int := 1 - is_evenSpec n' >> "$CPP_SPEC"
assert_prepare_error "ambiguous entry" 1 "$MUTUAL" --spec "$CPP_SPEC"
assert_prepare_error "unknown entry" 1 "$MUTUAL" --spec "$CPP_SPEC" --entry bad_name
assert_prepare_error "C11 rejects --entry" 2 "$BENCH/max2/max2.c" --spec "$BENCH/max2/Spec.lean" --entry max2
"$C2PROP" prepare "$MUTUAL" --spec "$CPP_SPEC" --entry is_odd --out "$CPP_BUNDLE" >/dev/null
assert_eq "explicit C++ entry" "$(jq -r .function_name "$CPP_BUNDLE/manifest.json")" "is_odd"
assert_eq "precondition belongs to selected entry" "$(jq -r .has_precondition "$CPP_BUNDLE/manifest.json")" "false"
assert_eq "explicit specification" "$(grep -c ' = is_oddSpec n' "$CPP_BUNDLE/Generated.lean")" "1"

cat > "$TMP_TEST/overloads.cpp" <<'EOF'
int f(int x) { return x; }
unsigned f(unsigned x) { return x; }
EOF
assert_prepare_error "overloaded names" 3 "$TMP_TEST/overloads.cpp" --spec "$CPP_SPEC"

cat > "$TMP_TEST/cleanup.cpp" <<'EOF'
struct Guard { ~Guard(); };
void use(Guard);
int f(int x) { use(Guard{}); return x; }
EOF
assert_prepare_error "temporary with destructor" 3 "$TMP_TEST/cleanup.cpp" --spec "$CPP_SPEC"

cat > "$TMP_TEST/partial_reverse.cpp" <<'EOF'
#include <algorithm>
#include <vector>
int first(std::vector<int>& a) {
    std::reverse(a.begin(), a.begin());
    return a[0];
}
EOF
assert_prepare_error "partial reverse" 3 "$TMP_TEST/partial_reverse.cpp" --spec "$CPP_SPEC"

echo ""
echo "=== Case: C++17 object identity and conversions ==="
clang++ -std=c++17 -Wall -Wextra -Wpedantic -Werror \
  "$REPO_ROOT/tests/test_cpp_runtime.cpp" \
  "$BENCH/cpp_ref_alias/alias.cpp" "$BENCH/cpp_ref_temp/temp.cpp" "$BENCH/cpp_ref_pair/pair.cpp" \
  "$BENCH/cpp_continue/loop.cpp" "$BENCH/cpp_vec_append/append.cpp" \
  "$BENCH/cpp_vec_ops/vec_ops.cpp" "$BENCH/cpp_vec_reverse_abs/vec_reverse_abs.cpp" \
  -o "$TMP_TEST/cpp_runtime"
rc=0
"$TMP_TEST/cpp_runtime" || rc=$?
assert_eq "native C++17 postconditions" "$rc" "0"

cat > "$TMP_TEST/typed.cpp" <<'EOF'
#include <vector>
using namespace std;
int min(int x, int y) { return x + y; }
void swap(int& x, int& y) { x = y; }
bool truth(double x) { return x; }
bool check(bool flag, int x, vector<int>& a) {
    int y = 1;
    swap(x, y);
    flag |= x;
    a[0] = min(x, y);
    return flag && truth(1.0) && a.size();
}
EOF
"$C2PROP" prepare "$TMP_TEST/typed.cpp" --entry check --spec "$CPP_SPEC" --out "$CPP_BUNDLE" >/dev/null
generated="$CPP_BUNDLE/Generated.lean"
assert_eq "boolean inputs" "$(grep -Fc '(flag : Bool)' "$generated")" "1"
assert_eq "compound boolean conversion" "$(grep -Fc '(.toBool (.bin .bitOr (.var "flag") (.var "x")))' "$generated")" "1"
assert_eq "boolean result" "$(grep -Fc "out' = C2Prop.boolToI32 (checkSpec" "$generated")" "1"
assert_eq "floating conversion to bool" "$(grep -Fc '(.toBool (.var "x"))' "$generated")" "1"
assert_eq "size_t conversion to bool" "$(grep -Fc '(.toBool (.vecSize "a"))' "$generated")" "1"
assert_eq "custom min" "$(grep -Fc '(.call "min"' "$generated")" "1"
assert_eq "custom swap" "$(grep -Fc '(.callVoid "swap"' "$generated")" "1"

cat > "$TMP_TEST/unknown_function.cpp" <<'EOF'
namespace local { int max(int a, int b) { return a + b; } }
int f(int x) { return local::max(x, 2); }
EOF
assert_prepare_error "unresolved namespaced max" 3 "$TMP_TEST/unknown_function.cpp" --spec "$CPP_SPEC"

cat > "$TMP_TEST/float_abs.cpp" <<'EOF'
#include <cstdlib>
double magnitude(double x) { return std::abs(x); }
EOF
assert_prepare_error "floating abs kept separate from integer abs" 3 "$TMP_TEST/float_abs.cpp" --spec "$CPP_SPEC"

cat > "$TMP_TEST/bad_ref.cpp" <<'EOF'
void bump(int& x) { x++; }
int f(int* a) { bump(a[0]); return a[0]; }
EOF
assert_prepare_error "element reference requires a modeled lifetime" 3 "$TMP_TEST/bad_ref.cpp" --spec "$CPP_SPEC"

cat > "$TMP_TEST/unsequenced.cpp" <<'EOF'
int bump(int& x) { ++x; return x; }
int f(int x) { return bump(x) + x; }
EOF
assert_prepare_error "order-sensitive expression" 3 "$TMP_TEST/unsequenced.cpp" --spec "$CPP_SPEC"

cat > "$TMP_TEST/ref_result.cpp" <<'EOF'
int& identity(int& x) { return x; }
EOF
assert_prepare_error "reference return" 3 "$TMP_TEST/ref_result.cpp" --spec "$CPP_SPEC"

append="$BENCH/cpp_vec_append"
"$C2PROP" prepare "$append/append.cpp" --spec "$append/Spec.lean" --out "$CPP_BUNDLE" >/dev/null
assert_eq "postcondition recorded" "$(jq -r .has_postcondition "$CPP_BUNDLE/manifest.json")" "true"
assert_eq "postcondition in obligation" "$(grep -Fc "append_sizePost a frame'.snapshot" "$generated")" "1"
assert_eq "size_t result" "$(grep -Fc "out'.toBitVec64.toNat = append_sizeSpec" "$generated")" "1"
assert_eq "64-bit semantics covered" "$(jq -r '.semantic_lib_hashes | has("C2Prop/Int64.lean")' "$CPP_BUNDLE/manifest.json")" "true"

# Integrity & soundness adversarial tests
echo ""
echo "=== Case: Reject sorry / custom axiom / tampered Generated.lean ==="
cat > "$TMP_TEST/Proof_sorry.lean" << 'EOF'
import C2Prop
import Spec
import Generated
theorem verified : C2Prop.Generated.obligation := by sorry
EOF
set +e
OUT_SORRY="$("$C2PROP" check "$TMP_TEST/Proof_sorry.lean" --bundle "$TMP_TEST/bundle_add_ok" 2>&1)"
set -e
assert_eq "sorry rejected" "$(printf '%s\n' "$OUT_SORRY" | awk '/^STATUS:/{print $2}' | tail -n 1)" "UNKNOWN"

cat > "$TMP_TEST/Proof_axiom.lean" << 'EOF'
import C2Prop
import Spec
import Generated
axiom magic : C2Prop.Generated.obligation
theorem verified : C2Prop.Generated.obligation := magic
EOF
set +e
OUT_AXIOM="$("$C2PROP" check "$TMP_TEST/Proof_axiom.lean" --bundle "$TMP_TEST/bundle_add_ok" 2>&1)"
set -e
assert_eq "custom axiom rejected" "$(printf '%s\n' "$OUT_AXIOM" | awk '/^STATUS:/{print $2}' | tail -n 1)" "UNKNOWN"

cp -r "$TMP_TEST/bundle_add_ok" "$TMP_TEST/bundle_tampered"
echo "-- tampered" >> "$TMP_TEST/bundle_tampered/Generated.lean"
set +e
OUT_TAMPER="$("$C2PROP" check "$BENCH/add_u32/Proof_ok.lean" --bundle "$TMP_TEST/bundle_tampered" 2>&1)"
set -e
assert_eq "tampered bundle rejected" "$(printf '%s\n' "$OUT_TAMPER" | awk '/^STATUS:/{print $2}' | tail -n 1)" "UNKNOWN"

echo ""
echo "========================================"
echo "Tests passed: $PASS, failed: $FAIL"
echo "========================================"
exit "$FAIL"
