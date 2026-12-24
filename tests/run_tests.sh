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
