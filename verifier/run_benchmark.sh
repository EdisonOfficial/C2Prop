#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
CLI="$ROOT/build/c2prop"
WORK="$(mktemp -d /tmp/c2prop_bench_XXXXXX)"
trap 'rm -rf "$WORK"' EXIT

if [[ ! -x "$CLI" ]]; then
  echo "ERROR: $CLI not found. Build with cmake first." >&2
  exit 2
fi

TOTAL=0
VERIFIED=0
REFUTED=0
UNKNOWN=0
UNSUPPORTED=0
FAIL=0
TOTAL_MS=0

now_ms() {
  date +%s%3N
}

run_case() {
  local phase="$1"
  local name="$2"
  local cfile="$3"
  local spec="$4"
  local proof="$5"
  local expected="$6"

  local bdir="$WORK/$name"
  local t0 t1 elapsed out status axioms

  TOTAL=$((TOTAL + 1))
  t0="$(now_ms)"

  if [[ "$expected" == "UNSUPPORTED" ]]; then
    set +e
    out="$("$CLI" prepare "$ROOT/$cfile" --spec "$ROOT/$spec" --out "$bdir" 2>&1)"
    local rc=$?
    set -e
    t1="$(now_ms)"
    elapsed=$((t1 - t0))
    TOTAL_MS=$((TOTAL_MS + elapsed))
    if [[ $rc -eq 3 ]] && grep -q "STATUS: UNSUPPORTED" <<<"$out"; then
      status="UNSUPPORTED"
      UNSUPPORTED=$((UNSUPPORTED + 1))
      axioms="-"
    else
      status="FAIL(rc=$rc)"
      FAIL=$((FAIL + 1))
      axioms="-"
    fi
    run_opt_case() {
  local phase="$1"
  local name="$2"
  local orig="$3"
  local opt="$4"
  local spec="$5"
  local proof="$6"
  local expected="$7"

  local bdir="$WORK/$name"
  local t0 t1 elapsed out status axioms

  TOTAL=$((TOTAL + 1))
  t0="$(now_ms)"

  "$CLI" opt-prepare "$ROOT/$orig" "$ROOT/$opt" --spec "$ROOT/$spec" --out "$bdir" >/dev/null
  set +e
  out="$("$CLI" check "$ROOT/$proof" --bundle "$bdir" 2>&1)"
  set -e
  t1="$(now_ms)"
  elapsed=$((t1 - t0))
  TOTAL_MS=$((TOTAL_MS + elapsed))

  status="$(grep -oE '^STATUS: [A-Z]+' <<<"$out" | tail -n1 | awk '{print $2}' || true)"
  axioms="$(grep -E '^AXIOMS: ' <<<"$out" | tail -n1 | sed 's/^AXIOMS: //' || true)"
  [[ -z "$status" ]] && status="UNKNOWN"
  [[ -z "$axioms" ]] && axioms="-"

  case "$status" in
    VERIFIED) VERIFIED=$((VERIFIED + 1)) ;;
    REFUTED)  REFUTED=$((REFUTED + 1)) ;;
    *)        UNKNOWN=$((UNKNOWN + 1)) ;;
  esac
  if [[ "$status" != "$expected" ]]; then
    FAIL=$((FAIL + 1))
  fi

  printf "%-6s %-22s %-12s %-12s %6dms  %s\n" "$phase" "$name" "$expected" "$status" "$elapsed" "$axioms"
}

printf "%-6s %-22s %-12s %-12s %6dms  %s\n" "$phase" "$name" "$expected" "$status" "$elapsed" "$axioms"
    return
  fi

  "$CLI" prepare "$ROOT/$cfile" --spec "$ROOT/$spec" --out "$bdir" >/dev/null
  set +e
  out="$("$CLI" check "$ROOT/$proof" --bundle "$bdir" 2>&1)"
  set -e
  t1="$(now_ms)"
  elapsed=$((t1 - t0))
  TOTAL_MS=$((TOTAL_MS + elapsed))

  status="$(grep -oE '^STATUS: [A-Z]+' <<<"$out" | tail -n1 | awk '{print $2}' || true)"
  axioms="$(grep -E '^AXIOMS: ' <<<"$out" | tail -n1 | sed 's/^AXIOMS: //' || true)"
  [[ -z "$status" ]] && status="UNKNOWN"
  [[ -z "$axioms" ]] && axioms="-"

  case "$status" in
    VERIFIED) VERIFIED=$((VERIFIED + 1)) ;;
    REFUTED)  REFUTED=$((REFUTED + 1)) ;;
    *)        UNKNOWN=$((UNKNOWN + 1)) ;;
  esac
  if [[ "$status" != "$expected" ]]; then
    FAIL=$((FAIL + 1))
  fi

  printf "%-6s %-22s %-12s %-12s %6dms  %s\n" "$phase" "$name" "$expected" "$status" "$elapsed" "$axioms"
}

printf "%-6s %-22s %-12s %-12s %8s  %s\n" "Phase" "Benchmark" "Expected" "Verdict" "Time" "Axioms"
printf "%-6s %-22s %-12s %-12s %8s  %s\n" "------" "----------------------" "------------" "------------" "--------" "----------------------------------------"

# Phase 1
run_case "P1" "add_u32_ok"    "benchmarks/add_u32/add_ok.c"      "benchmarks/add_u32/Spec.lean" "benchmarks/add_u32/Proof_ok.lean"         "VERIFIED"
run_case "P1" "add_u32_buggy" "benchmarks/add_u32/add_buggy.c"   "benchmarks/add_u32/Spec.lean" "benchmarks/add_u32/Proof_refute.lean" "REFUTED"

# Phase 2
run_case "P2" "max2"          "benchmarks/max2/max2.c"           "benchmarks/max2/Spec.lean"    "benchmarks/max2/Proof_ok.lean"            "VERIFIED"
run_case "P2" "max3"          "benchmarks/max3/max3.c"           "benchmarks/max3/Spec.lean"    "benchmarks/max3/Proof_ok.lean"            "VERIFIED"
run_case "P2" "abs_safe"      "benchmarks/abs_i32/abs_i32.c"     "benchmarks/abs_i32/Spec_safe.lean" "benchmarks/abs_i32/Proof_safe.lean"  "VERIFIED"
run_case "P2" "abs_ub"        "benchmarks/abs_i32/abs_i32.c"     "benchmarks/abs_i32/Spec_ub.lean" "benchmarks/abs_i32/Proof_ub_refute.lean" "REFUTED"
run_case "P2" "div_ub"        "benchmarks/div_i32/div_i32.c"     "benchmarks/div_i32/Spec.lean" "benchmarks/div_i32/Proof_ub_refute.lean"  "REFUTED"
run_case "P2" "sum_to_n"      "benchmarks/sum_to_n/sum_to_n.c"   "benchmarks/sum_to_n/Spec.lean" "benchmarks/sum_to_n/Proof_ok.lean"       "VERIFIED"
run_case "P2" "mul_loop"      "benchmarks/mul_loop/mul_loop.c"   "benchmarks/mul_loop/Spec.lean" "benchmarks/mul_loop/Proof_ok.lean"       "VERIFIED"
run_case "P2" "gcd"           "benchmarks/gcd/gcd.c"             "benchmarks/gcd/Spec.lean"     "benchmarks/gcd/Proof_ok.lean"             "VERIFIED"

# Phase 3
run_case "P3" "linear_search_ok"  "benchmarks/linear_search/linear_search_ok.c"  "benchmarks/linear_search/Spec.lean" "benchmarks/linear_search/Proof_ok.lean"         "VERIFIED"
run_case "P3" "linear_search_oob" "benchmarks/linear_search/linear_search_oob.c" "benchmarks/linear_search/Spec.lean" "benchmarks/linear_search/Proof_oob_refute.lean" "REFUTED"
run_case "P3" "array_max"         "benchmarks/array_max/array_max.c"             "benchmarks/array_max/Spec.lean"     "benchmarks/array_max/Proof_ok.lean"             "VERIFIED"
run_case "P3" "binary_search"     "benchmarks/binary_search/binary_search.c"     "benchmarks/binary_search/Spec.lean" "benchmarks/binary_search/Proof_ok.lean"         "VERIFIED"
run_case "P3" "prefix_sum"        "benchmarks/prefix_sum/prefix_sum.c"           "benchmarks/prefix_sum/Spec.lean"    "benchmarks/prefix_sum/Proof_ok.lean"            "VERIFIED"
run_case "P3" "insertion_sort"    "benchmarks/insertion_sort/insertion_sort.c"   "benchmarks/insertion_sort/Spec.lean" "benchmarks/insertion_sort/Proof_ok.lean"       "VERIFIED"

# Unsupported syntax
run_case "P3" "unsupported_ptr"   "benchmarks/unsupported_ptr.c"                 "benchmarks/add_u32/Spec.lean"       "-"                                              "UNSUPPORTED"

# Direction 1: Complexity Verification
run_case "D1" "linear_search_cost"  "benchmarks/linear_search/linear_search_ok.c"  "benchmarks/complexity/linear_search_cost/Spec.lean"  "benchmarks/complexity/linear_search_cost/Proof_ok.lean"  "VERIFIED"
run_case "D1" "binary_search_cost"  "benchmarks/binary_search/binary_search.c"     "benchmarks/complexity/binary_search_cost/Spec.lean"  "benchmarks/complexity/binary_search_cost/Proof_ok.lean"  "VERIFIED"
run_case "D1" "insertion_sort_cost" "benchmarks/insertion_sort/insertion_sort.c"   "benchmarks/complexity/insertion_sort_cost/Spec.lean" "benchmarks/complexity/insertion_sort_cost/Proof_ok.lean" "VERIFIED"
run_case "D1" "bellman_ford"        "benchmarks/bellman_ford/bellman_ford.c"       "benchmarks/bellman_ford/Spec.lean"                   "benchmarks/bellman_ford/Proof_ok.lean"                   "VERIFIED"
run_case "S4" "shift_u32_ub"        "benchmarks/shift_ub/shift_u32.c"              "benchmarks/shift_ub/Spec.lean"                       "benchmarks/shift_ub/Proof_refute.lean"                   "REFUTED"
run_case "S5" "sum_i64"             "benchmarks/sum_i64/sum_i64.c"                 "benchmarks/sum_i64/Spec.lean"                        "benchmarks/sum_i64/Proof_ok.lean"                        "VERIFIED"
run_case "S5" "double_add"          "benchmarks/double_add/add_pair.c"             "benchmarks/double_add/Spec.lean"                     "benchmarks/double_add/Proof_ok.lean"                     "VERIFIED"
run_case "S6" "clamp_ternary"       "benchmarks/clamp_ternary/clamp.c"           "benchmarks/clamp_ternary/Spec.lean"                  "benchmarks/clamp_ternary/Proof_ok.lean"                  "VERIFIED"
run_case "S6" "do_while_count"      "benchmarks/do_while_count/count_down.c"     "benchmarks/do_while_count/Spec.lean"                 "benchmarks/do_while_count/Proof_ok.lean"                 "VERIFIED"
run_case "S6" "for_continue"        "benchmarks/for_continue/sum_odd.c"          "benchmarks/for_continue/Spec.lean"                   "benchmarks/for_continue/Proof_ok.lean"                   "VERIFIED"
# OI Classics
run_case "OI" "oi_fast_pow"         "benchmarks/oi_fast_pow/fast_pow.c"            "benchmarks/oi_fast_pow/Spec.lean"                    "benchmarks/oi_fast_pow/Proof_ok.lean"                    "VERIFIED"
run_case "OI" "oi_is_prime"         "benchmarks/oi_is_prime/is_prime.c"            "benchmarks/oi_is_prime/Spec.lean"                    "benchmarks/oi_is_prime/Proof_ok.lean"                    "VERIFIED"
run_case "OI" "oi_reverse_array"    "benchmarks/oi_reverse_array/reverse_array.c"  "benchmarks/oi_reverse_array/Spec.lean"               "benchmarks/oi_reverse_array/Proof_ok.lean"               "VERIFIED"
run_case "OI" "oi_kadane"           "benchmarks/oi_kadane/kadane.c"                "benchmarks/oi_kadane/Spec.lean"                      "benchmarks/oi_kadane/Proof_ok.lean"                      "VERIFIED"
run_case "OI" "oi_dsu"              "benchmarks/oi_dsu/dsu.c"                      "benchmarks/oi_dsu/Spec.lean"                         "benchmarks/oi_dsu/Proof_ok.lean"                         "VERIFIED"
run_case "OI" "oi_heap"             "benchmarks/oi_heap/heap.c"                    "benchmarks/oi_heap/Spec.lean"                        "benchmarks/oi_heap/Proof_ok.lean"                        "VERIFIED"
run_case "OI" "oi_kmp"              "benchmarks/oi_kmp/kmp.c"                      "benchmarks/oi_kmp/Spec.lean"                         "benchmarks/oi_kmp/Proof_ok.lean"                         "VERIFIED"
run_case "OI" "oi_knapsack01"       "benchmarks/oi_knapsack01/knapsack01.c"        "benchmarks/oi_knapsack01/Spec.lean"                  "benchmarks/oi_knapsack01/Proof_ok.lean"                  "VERIFIED"
run_case "OI" "oi_sieve"            "benchmarks/oi_sieve/sieve.c"                  "benchmarks/oi_sieve/Spec.lean"                       "benchmarks/oi_sieve/Proof_ok.lean"                       "VERIFIED"
run_case "OI" "oi_dijkstra"         "benchmarks/oi_dijkstra/dijkstra.c"            "benchmarks/oi_dijkstra/Spec.lean"                    "benchmarks/oi_dijkstra/Proof_ok.lean"                    "VERIFIED"

# Direction 2: Provably Correct Optimization (ProofOpt)
run_opt_case "D2" "sum_i32_opt_buggy" "benchmarks/proofopt/sum_i32/orig.c" "benchmarks/proofopt/sum_i32/opt_buggy.c" "benchmarks/proofopt/sum_i32/Spec.lean" "benchmarks/proofopt/sum_i32/Proof_buggy_refute.lean" "REFUTED"
run_opt_case "D2" "sum_i32_opt_safe"  "benchmarks/proofopt/sum_i32/orig.c" "benchmarks/proofopt/sum_i32/opt_safe.c"  "benchmarks/proofopt/sum_i32/Spec.lean" "benchmarks/proofopt/sum_i32/Proof_safe.lean"         "VERIFIED"

PROVABLE=$((VERIFIED + REFUTED + UNKNOWN))
AVG_MS=$((TOTAL_MS / TOTAL))
V_PCT="$(awk -v a="$VERIFIED" -v b="$PROVABLE" 'BEGIN { printf "%.1f", (b>0 ? 100.0*a/b : 0) }')"
R_PCT="$(awk -v a="$REFUTED"  -v b="$PROVABLE" 'BEGIN { printf "%.1f", (b>0 ? 100.0*a/b : 0) }')"
U_PCT="$(awk -v a="$UNKNOWN"  -v b="$PROVABLE" 'BEGIN { printf "%.1f", (b>0 ? 100.0*a/b : 0) }')"

echo ""
echo "================ Summary Statistics ================"
echo "Total benchmarks : $TOTAL ($PROVABLE provable/refutable, $UNSUPPORTED unsupported)"
echo "VERIFIED         : $VERIFIED (${V_PCT}% of provable)"
echo "REFUTED          : $REFUTED (${R_PCT}% of provable)"
echo "UNKNOWN          : $UNKNOWN (${U_PCT}% of provable)"
echo "UNSUPPORTED      : $UNSUPPORTED"
echo "Mismatches       : $FAIL"
echo "Total wall time  : ${TOTAL_MS}ms (avg ${AVG_MS}ms/case)"
echo "===================================================="

[[ $FAIL -eq 0 ]]
