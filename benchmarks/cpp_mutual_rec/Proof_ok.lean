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

private theorem mutual_exec : ∀ (k : Nat) (n : I32),
    n.toNat = k → 0 ≤ n.toInt → n.toInt ≤ 1000 →
    (∃ (cost : Nat),
      ExecProgCall C2Prop.Generated.compiledProg "is_even" [.i32 n]
        (.i32 (BitVec.ofInt 32 (if k % 2 = 0 then 1 else 0))) cost) ∧
    (∃ (cost : Nat),
      ExecProgCall C2Prop.Generated.compiledProg "is_odd" [.i32 n]
        (.i32 (BitVec.ofInt 32 (if k % 2 = 0 then 0 else 1))) cost) := by
  intro k
  induction k with
  | zero =>
    intro n hNat hLo hHi
    have hInt0 : n.toInt = 0 := by rw [i32_toInt_eq_toNat n hLo, hNat]; rfl
    have hCmp : evalProgCmpOp .eq (.i32 n) (.i32 (BitVec.ofInt 32 0)) = .ok (boolToI32 true) := by
      simp [evalProgCmpOp, evalCmpOpAll, hInt0]
    exact ⟨
      ⟨_, ExecProgCall.call rfl rfl
        (ExecProgStmt.seqReturn (ExecProgStmt.iteTrue
          (EvalProgExpr.cmp (EvalProgExpr.var (by simp [Env.lookup])) EvalProgExpr.litI32 hCmp)
          (by decide)
          (ExecProgStmt.ret EvalProgExpr.litI32)))
        rfl⟩,
      ⟨_, ExecProgCall.call rfl rfl
        (ExecProgStmt.seqReturn (ExecProgStmt.iteTrue
          (EvalProgExpr.cmp (EvalProgExpr.var (by simp [Env.lookup])) EvalProgExpr.litI32 hCmp)
          (by decide)
          (ExecProgStmt.ret EvalProgExpr.litI32)))
        rfl⟩
    ⟩
  | succ k ih =>
    intro n hNat hLo hHi
    have hIntPos : 0 < n.toInt := by have := i32_toInt_eq_toNat n hLo; omega
    have hCmp : evalProgCmpOp .eq (.i32 n) (.i32 (BitVec.ofInt 32 0)) = .ok (boolToI32 false) := by
      have hBeq : (n.toInt == 0) = false := by simp; omega
      simp [evalProgCmpOp, evalCmpOpAll, hBeq]
    let n1 : I32 := BitVec.ofInt 32 (n.toInt - 1)
    have hSub : evalProgBinOp .sub (.i32 n) (.i32 (BitVec.ofInt 32 1)) = .ok (.i32 n1) := by
      have hRng : inI32Range (n.toInt - 1) = true := by
        unfold inI32Range I32_MIN I32_MAX; rw [decide_eq_true_eq]; omega
      simp [evalProgBinOp, evalBinOpAll, i32SubChecked, hRng, n1]
    have hN1Int : n1.toInt = n.toInt - 1 := ofInt_toInt_eq _ (by omega) (by omega)
    have hN1Nat : n1.toNat = k := by
      have := i32_toInt_eq_toNat n1 (by omega)
      have := i32_toInt_eq_toNat n hLo
      omega
    obtain ⟨⟨cEven, hEven⟩, ⟨cOdd, hOdd⟩⟩ := ih n1 hN1Nat (by omega) (by omega)
    have hSubExpr : EvalProgExpr C2Prop.Generated.compiledProg [("n", .i32 n)]
        (.bin .sub (.var "n") (.litI32 (BitVec.ofInt 32 1))) (.i32 n1) _ :=
      EvalProgExpr.bin (EvalProgExpr.var (by simp [Env.lookup])) EvalProgExpr.litI32 hSub
    have hArgs : EvalProgArgs C2Prop.Generated.compiledProg [("n", .i32 n)]
        [(.bin .sub (.var "n") (.litI32 (BitVec.ofInt 32 1)))] [.i32 n1] _ :=
      EvalProgArgs.cons hSubExpr EvalProgArgs.nil
    have hOddVal :
        (if k % 2 = 0 then (0 : Int) else 1) = (if (k + 1) % 2 = 0 then (1 : Int) else 0) := by
      split <;> split <;> omega
    have hEvenVal :
        (if k % 2 = 0 then (1 : Int) else 0) = (if (k + 1) % 2 = 0 then (0 : Int) else 1) := by
      split <;> split <;> omega
    constructor
    · cases hOdd with
      | call hLk hBind hBody hRet =>
        have hCall := EvalProgExpr.call hArgs hLk hBind hBody hRet
        rw [← hOddVal]
        exact ⟨_, ExecProgCall.call rfl rfl
          (ExecProgStmt.seqNormal
            (ExecProgStmt.iteFalse
              (EvalProgExpr.cmp (EvalProgExpr.var (by simp [Env.lookup])) EvalProgExpr.litI32 hCmp)
              (by decide) ExecProgStmt.skip)
            (ExecProgStmt.ret hCall))
          rfl⟩
    · cases hEven with
      | call hLk hBind hBody hRet =>
        have hCall := EvalProgExpr.call hArgs hLk hBind hBody hRet
        rw [← hEvenVal]
        exact ⟨_, ExecProgCall.call rfl rfl
          (ExecProgStmt.seqNormal
            (ExecProgStmt.iteFalse
              (EvalProgExpr.cmp (EvalProgExpr.var (by simp [Env.lookup])) EvalProgExpr.litI32 hCmp)
              (by decide) ExecProgStmt.skip)
            (ExecProgStmt.ret hCall))
          rfl⟩

end C2Prop.Proof

theorem verified : C2Prop.Generated.obligation := by
  intro n ⟨hLo, hHi⟩
  obtain ⟨⟨cost, hCall⟩, _⟩ := C2Prop.Proof.mutual_exec n.toNat n rfl hLo hHi
  refine ⟨.i32 (BitVec.ofInt 32 (if n.toNat % 2 = 0 then 1 else 0)), cost, hCall, ?_⟩
  change (BitVec.ofInt 32 (if n.toNat % 2 = 0 then 1 else 0)).toInt =
    if n.toNat % 2 = 0 then 1 else 0
  split <;> decide
