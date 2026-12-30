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

private theorem gcd_body_exec : ∀ (m : Nat) (a b : I32),
    b.toNat ≤ m → 0 ≤ a.toInt → 0 ≤ b.toInt →
    ∃ (out : I32) (cost : Nat),
      ExecProgStmt C2Prop.Generated.compiledProg ⟨[("a", .i32 a), ("b", .i32 b)], []⟩
        (.seq (.ite (.cmp .eq (.var "b") (.litI32 (BitVec.ofInt 32 0)))
                    (.ret (.var "a")) .skip)
              (.ret (.call "rec_gcd" [(.var "b"), (.bin .mod (.var "a") (.var "b"))])))
        (.returned (.i32 out) ⟨[("a", .i32 a), ("b", .i32 b)], []⟩) cost ∧
      out.toInt = (Nat.gcd a.toNat b.toNat : Int) := by
  intro m
  induction m with
  | zero =>
    intro a b hbm ha hb
    have hb0 : b.toNat = 0 := by omega
    have hbI : b.toInt = 0 := by rw [i32_toInt_eq_toNat b hb, hb0]; rfl
    have hCmp : evalProgCmpOp .eq (.i32 b) (.i32 (BitVec.ofInt 32 0)) = .ok (boolToI32 true) := by
      simp [evalProgCmpOp, evalCmpOpAll, hbI]
    refine ⟨a, _, ExecProgStmt.seqReturn (ExecProgStmt.iteTrue
      (EvalProgExpr.cmp (EvalProgExpr.var rfl) EvalProgExpr.litI32 hCmp)
      (by decide)
      (ExecProgStmt.ret (EvalProgExpr.var rfl))), ?_⟩
    rw [hb0, Nat.gcd_zero_right, i32_toInt_eq_toNat a ha]
  | succ m ih =>
    intro a b hbm ha hb
    by_cases hb0 : b.toNat = 0
    · have hbI : b.toInt = 0 := by rw [i32_toInt_eq_toNat b hb, hb0]; rfl
      have hCmp : evalProgCmpOp .eq (.i32 b) (.i32 (BitVec.ofInt 32 0)) = .ok (boolToI32 true) := by
        simp [evalProgCmpOp, evalCmpOpAll, hbI]
      refine ⟨a, _, ExecProgStmt.seqReturn (ExecProgStmt.iteTrue
        (EvalProgExpr.cmp (EvalProgExpr.var rfl) EvalProgExpr.litI32 hCmp)
        (by decide)
        (ExecProgStmt.ret (EvalProgExpr.var rfl))), ?_⟩
      rw [hb0, Nat.gcd_zero_right, i32_toInt_eq_toNat a ha]
    · have hbPos : 0 < b.toInt := by
        have := i32_toInt_eq_toNat b hb; omega
      have hCmp : evalProgCmpOp .eq (.i32 b) (.i32 (BitVec.ofInt 32 0)) = .ok (boolToI32 false) := by
        have hBeq : (b.toInt == 0) = false := by
          simp; omega
        simp [evalProgCmpOp, evalCmpOpAll, hBeq]
      let rem : I32 := BitVec.ofInt 32 (a.toInt.tmod b.toInt)
      have hRem0 : 0 ≤ a.toInt.tmod b.toInt := by
        rw [Int.tmod_eq_emod_of_nonneg ha]
        exact Int.emod_nonneg a.toInt (by omega)
      have hRemLt : a.toInt.tmod b.toInt < b.toInt := by
        rw [Int.tmod_eq_emod_of_nonneg ha]
        exact Int.emod_lt_of_pos a.toInt hbPos
      have hbHi : b.toInt ≤ 2147483647 := by
        have hlt : b.toInt < 2 ^ (32 - 1) := BitVec.toInt_lt
        omega
      have hRemToInt : rem.toInt = a.toInt.tmod b.toInt := ofInt_toInt_eq _ (by omega) (by omega)
      have hRemNat : rem.toNat = a.toNat % b.toNat := by
        have h1 := i32_toInt_eq_toNat rem (by omega)
        rw [hRemToInt, Int.tmod_eq_emod_of_nonneg ha,
            i32_toInt_eq_toNat a ha, i32_toInt_eq_toNat b hb] at h1
        have h2 : ((a.toNat % b.toNat : Nat) : Int) = (a.toNat : Int) % (b.toNat : Int) := by
          omega
        omega
      have hMod : evalProgBinOp .mod (.i32 a) (.i32 b) = .ok (.i32 rem) := by
        simp only [evalProgBinOp, evalBinOpAll, i32ModChecked, rem]
        have hBne : ¬ (b.toInt == 0) = true := by
          simp; omega
        have hMin : ¬ ((a.toInt == I32_MIN && b.toInt == -1) = true) := by
          simp [I32_MIN]; omega
        rw [ite_eq_right hBne, ite_eq_right hMin]
      have hRemLeM : rem.toNat ≤ m := by
        have := i32_toInt_eq_toNat rem (by omega)
        have := i32_toInt_eq_toNat b hb
        omega
      obtain ⟨out, cr, hRec, hOutVal⟩ := ih b rem hRemLeM hb (by omega)
      have hArgs : EvalProgArgs C2Prop.Generated.compiledProg ⟨[("a", .i32 a), ("b", .i32 b)], []⟩
          [(.var "b"), (.bin .mod (.var "a") (.var "b"))] [.i32 b, .i32 rem] _ ⟨[("a", .i32 a), ("b", .i32 b)], []⟩ :=
        EvalProgArgs.cons
          (EvalProgExpr.var rfl)
          (EvalProgArgs.cons
            (EvalProgExpr.bin (EvalProgExpr.var rfl) (EvalProgExpr.var rfl) hMod)
            EvalProgArgs.nil)
      have hCall : EvalProgExpr C2Prop.Generated.compiledProg ⟨[("a", .i32 a), ("b", .i32 b)], []⟩
          (.call "rec_gcd" [(.var "b"), (.bin .mod (.var "a") (.var "b"))]) (.i32 out) _ ⟨[("a", .i32 a), ("b", .i32 b)], []⟩ :=
        EvalProgExpr.call hArgs (ExecProgCall.call rfl rfl hRec rfl) rfl
      refine ⟨out, _, ExecProgStmt.seqNormal
        (ExecProgStmt.iteFalse
          (EvalProgExpr.cmp (EvalProgExpr.var rfl) EvalProgExpr.litI32 hCmp)
          (by decide) ExecProgStmt.skip)
        (ExecProgStmt.ret hCall), ?_⟩
      rw [hOutVal, hRemNat, Nat.gcd_comm a.toNat b.toNat, Nat.gcd_rec b.toNat a.toNat, Nat.gcd_comm]

end C2Prop.Proof

theorem verified : C2Prop.Generated.obligation := by
  intro a b ⟨ha, hb⟩
  obtain ⟨out, cost, hStmt, hVal⟩ := C2Prop.Proof.gcd_body_exec b.toNat a b (Nat.le_refl _) ha hb
  refine ⟨.i32 out, _, cost, C2Prop.ExecProgCall.call rfl rfl hStmt rfl, ?_⟩
  simpa [C2Prop.Val.toBitVec, rec_gcdSpec] using hVal
