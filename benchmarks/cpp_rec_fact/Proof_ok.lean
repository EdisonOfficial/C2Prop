import C2Prop
import Spec
import Generated

namespace C2Prop.Proof

open C2Prop

private theorem i32_toInt_eq_toNat (x : I32) (h : 0 ≤ x.toInt) : x.toInt = (x.toNat : Int) := by
  have h1 : x.toInt = if (x.toNat : Int) < 2 ^ 31 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  by_cases hlt : (x.toNat : Int) < 2 ^ 31
  · rw [h1, ite_eq_left hlt]
  · rw [h1, ite_eq_right hlt] at h; omega

private theorem ofInt_toInt_eq (z : Int) (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    (BitVec.ofInt 32 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  have hb : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem mathFact_le_max : ∀ k : Nat, k ≤ 12 → mathFact k ≤ 479001600
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | 6, _ => by decide
  | 7, _ => by decide
  | 8, _ => by decide
  | 9, _ => by decide
  | 10, _ => by decide
  | 11, _ => by decide
  | 12, _ => by decide
  | n + 13, h => by omega

private theorem fact_body_exec : ∀ (k : Nat) (n : I32),
    n.toNat = k → 0 ≤ n.toInt → n.toInt ≤ 12 →
    ∃ (out : I32) (cost : Nat),
      ExecProgStmt C2Prop.Generated.compiledProg [("n", .i32 n)]
        (.seq (.ite (.cmp .le (.var "n") (.litI32 (BitVec.ofInt 32 1)))
                    (.ret (.litI32 (BitVec.ofInt 32 1))) .skip)
              (.ret (.bin .mul (.var "n") (.call "fact" [(.bin .sub (.var "n") (.litI32 (BitVec.ofInt 32 1)))]))))
        (.returned (.i32 out)) cost ∧
      out.toInt = (mathFact k : Int) := by
  intro k
  induction k with
  | zero =>
    intro n hNat h0 h12
    have hLe : n.toInt ≤ 1 := by
      have := i32_toInt_eq_toNat n h0; omega
    have hCmp : evalProgCmpOp .le (.i32 n) (.i32 (BitVec.ofInt 32 1)) = .ok (boolToI32 true) := by
      have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
      simp [evalProgCmpOp, evalCmpOpAll, hLe]
    refine ⟨BitVec.ofInt 32 1, _, ExecProgStmt.seqReturn (ExecProgStmt.iteTrue
      (EvalProgExpr.cmp (EvalProgExpr.var (by simp [Env.lookup])) EvalProgExpr.litI32 hCmp)
      (by decide)
      (ExecProgStmt.ret EvalProgExpr.litI32)), ?_⟩
    decide
  | succ m ih =>
    intro n hNat h0 h12
    have hNatEq := i32_toInt_eq_toNat n h0
    by_cases hm0 : m = 0
    · subst hm0
      have hLe : n.toInt ≤ 1 := by omega
      have hCmp : evalProgCmpOp .le (.i32 n) (.i32 (BitVec.ofInt 32 1)) = .ok (boolToI32 true) := by
        have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
        simp [evalProgCmpOp, evalCmpOpAll, hLe]
      refine ⟨BitVec.ofInt 32 1, _, ExecProgStmt.seqReturn (ExecProgStmt.iteTrue
        (EvalProgExpr.cmp (EvalProgExpr.var (by simp [Env.lookup])) EvalProgExpr.litI32 hCmp)
        (by decide)
        (ExecProgStmt.ret EvalProgExpr.litI32)), ?_⟩
      decide
    · have hNotLe : ¬ n.toInt ≤ 1 := by omega
      have hCmp : evalProgCmpOp .le (.i32 n) (.i32 (BitVec.ofInt 32 1)) = .ok (boolToI32 false) := by
        have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
        simp [evalProgCmpOp, evalCmpOpAll, hNotLe]
      let n1 : I32 := BitVec.ofInt 32 (n.toInt - 1)
      have hn1_toInt : n1.toInt = n.toInt - 1 := ofInt_toInt_eq _ (by omega) (by omega)
      have hn1_nat_eq : n1.toNat = m := by
        have := i32_toInt_eq_toNat n1 (by omega); omega
      have hSub : evalProgBinOp .sub (.i32 n) (.i32 (BitVec.ofInt 32 1)) = .ok (.i32 n1) := by
        have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
        simp [evalProgBinOp, evalBinOpAll, i32SubChecked, inI32Range, I32_MIN, I32_MAX, n1]
        omega
      obtain ⟨r, cr, hRec, hrVal⟩ := ih n1 hn1_nat_eq (by omega) (by omega)
      have hFm := mathFact_le_max m (by omega)
      have hProdLe : n.toInt * r.toInt ≤ 479001600 := by
        have h1 : n.toInt * r.toInt = ((m + 1) * mathFact m : Nat) := by
          rw [hrVal, hNatEq, hNat]; push_cast; rfl
        have h2 : (m + 1) * mathFact m = mathFact (m + 1) := rfl
        have h3 := mathFact_le_max (m + 1) (by omega)
        omega
      have hProdGe : 0 ≤ n.toInt * r.toInt := Int.mul_nonneg h0 (by omega)
      let res : I32 := BitVec.ofInt 32 (n.toInt * r.toInt)
      have hRes_toInt : res.toInt = n.toInt * r.toInt := ofInt_toInt_eq _ (by omega) (by omega)
      have hMul : evalProgBinOp .mul (.i32 n) (.i32 r) = .ok (.i32 res) := by
        have hRng : inI32Range (n.toInt * r.toInt) = true := by
          unfold inI32Range I32_MIN I32_MAX
          rw [decide_eq_true_eq]
          omega
        simp [evalProgBinOp, evalBinOpAll, i32MulChecked, hRng, res]
      have hCall : EvalProgExpr C2Prop.Generated.compiledProg [("n", .i32 n)]
          (.call "fact" [(.bin .sub (.var "n") (.litI32 (BitVec.ofInt 32 1)))]) (.i32 r) _ :=
        EvalProgExpr.call
          (EvalProgArgs.cons
            (EvalProgExpr.bin (EvalProgExpr.var (by simp [Env.lookup])) EvalProgExpr.litI32 hSub)
            EvalProgArgs.nil)
          rfl rfl hRec rfl
      refine ⟨res, _, ExecProgStmt.seqNormal
        (ExecProgStmt.iteFalse
          (EvalProgExpr.cmp (EvalProgExpr.var (by simp [Env.lookup])) EvalProgExpr.litI32 hCmp)
          (by decide) ExecProgStmt.skip)
        (ExecProgStmt.ret (EvalProgExpr.bin (EvalProgExpr.var (by simp [Env.lookup])) hCall hMul)), ?_⟩
      rw [hRes_toInt, hrVal, hNatEq, hNat]
      simp [mathFact]

end C2Prop.Proof

theorem verified : C2Prop.Generated.obligation := by
  intro n ⟨h0, h12⟩
  obtain ⟨out, cost, hStmt, hVal⟩ := C2Prop.Proof.fact_body_exec n.toNat n rfl h0 h12
  refine ⟨.i32 out, cost, C2Prop.ExecProgCall.call rfl rfl hStmt rfl, ?_⟩
  simpa [C2Prop.Val.toBitVec, factSpec] using hVal
