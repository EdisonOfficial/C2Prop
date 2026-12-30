import C2Prop
import Spec
import Generated

namespace C2Prop.Proof

open C2Prop

private theorem ofInt_toInt_eq (z : Int) (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    (BitVec.ofInt 32 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  have hb : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

end C2Prop.Proof

theorem verified : C2Prop.Generated.obligation := by
  intro a ⟨hLen2, hLenMax, h0lo, h0hi, h1lo, h1hi⟩
  have h0 : 0 < a.length := by omega
  have h1 : 1 < a.length := by omega
  let a1 := a.set 0 a[1]
  let a2 := a1.set 1 a[0]
  have ha1Len : a1.length = a.length := List.length_set
  have ha2Len : a2.length = a.length := by simp [a2, a1]
  have ha2_0 : a2[0]'(by omega) = a[1] := by
    simp [a2, a1, List.getElem_set_ne]
  have ha2_1 : a2[1]'(by omega) = a[0] := by
    simp [a2, List.getElem_set_self]
  have hSwap : C2Prop.ExecProgStmt C2Prop.Generated.compiledProg
      ⟨[("a", .arrI32 a)], []⟩
      (.swapElem "a" (.cast .u64 (.litI32 (BitVec.ofInt 32 0))) (.cast .u64 (.litI32 (BitVec.ofInt 32 1))))
      (.normal ⟨[("a", .arrI32 a2)], []⟩)
      (2 + 2 + 3) :=
    C2Prop.ExecProgStmt.swapElem
      (arrVal := .arrI32 a)
      (vi := .i32 a[0])
      (vj := .i32 a[1])
      (arr1 := .arrI32 a1)
      (arr2 := .arrI32 a2)
      (hArr := by rfl)
      (hI := C2Prop.EvalProgExpr.cast (v' := .u64 0) C2Prop.EvalProgExpr.litI32 rfl)
      (hJ := C2Prop.EvalProgExpr.cast (v' := .u64 1) C2Prop.EvalProgExpr.litI32 rfl)
      (hGetI := by simp [C2Prop.arrayGetChecked, h0])
      (hGetJ := by simp [C2Prop.arrayGetChecked, h1])
      (hSet1 := by simp [C2Prop.arraySetChecked, h0, a1])
      (hSet2 := by simp [C2Prop.arraySetChecked, ha1Len, h1, a2])
      (hUpd := rfl)
  let lo : C2Prop.I32 := if a[1].toInt ≤ a[0].toInt then a[1] else a[0]
  let hi : C2Prop.I32 := if a[1].toInt ≥ a[0].toInt then a[1] else a[0]
  have hLoBound : -1000000 ≤ lo.toInt ∧ lo.toInt ≤ 1000000 := by
    dsimp [lo]; split <;> omega
  have hHiBound : -1000000 ≤ hi.toInt ∧ hi.toInt ≤ 1000000 := by
    dsimp [hi]; split <;> omega
  have hIdx0 : ∀ (env : C2Prop.ProgFrame), env.lookup "a" = some (.arrI32 a2) →
      C2Prop.EvalProgExpr C2Prop.Generated.compiledProg env
        (.index "a" (.cast .u64 (.litI32 (BitVec.ofInt 32 0)))) (.i32 a[1]) _ env :=
    fun _ hL => C2Prop.EvalProgExpr.index
      (C2Prop.EvalProgExpr.cast (v' := .u64 0) C2Prop.EvalProgExpr.litI32 rfl) hL
      (by simp [C2Prop.arrayGetChecked, ha2Len, h0, ha2_0])
  have hIdx1 : ∀ (env : C2Prop.ProgFrame), env.lookup "a" = some (.arrI32 a2) →
      C2Prop.EvalProgExpr C2Prop.Generated.compiledProg env
        (.index "a" (.cast .u64 (.litI32 (BitVec.ofInt 32 1)))) (.i32 a[0]) _ env :=
    fun _ hL => C2Prop.EvalProgExpr.index
      (C2Prop.EvalProgExpr.cast (v' := .u64 1) C2Prop.EvalProgExpr.litI32 rfl) hL
      (by simp [C2Prop.arrayGetChecked, ha2Len, h1, ha2_1])
  have hDeclLo : C2Prop.ExecProgStmt C2Prop.Generated.compiledProg
      ⟨[("a", .arrI32 a2)], []⟩
      (.decl .i32 "lo" (some (.minOp (.index "a" (.cast .u64 (.litI32 (BitVec.ofInt 32 0)))) (.index "a" (.cast .u64 (.litI32 (BitVec.ofInt 32 1)))))))
      (.normal ⟨[("lo", .i32 lo), ("a", .arrI32 a2)], []⟩) _ :=
    C2Prop.ExecProgStmt.declSome
      (C2Prop.EvalProgExpr.minOp
        (hIdx0 _ rfl)
        (hIdx1 _ rfl)
        (by simp [C2Prop.evalMinVal, lo]))
      rfl
  have hDeclHi : C2Prop.ExecProgStmt C2Prop.Generated.compiledProg
      ⟨[("lo", .i32 lo), ("a", .arrI32 a2)], []⟩
      (.decl .i32 "hi" (some (.maxOp (.index "a" (.cast .u64 (.litI32 (BitVec.ofInt 32 0)))) (.index "a" (.cast .u64 (.litI32 (BitVec.ofInt 32 1)))))))
      (.normal ⟨[("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a2)], []⟩) _ :=
    C2Prop.ExecProgStmt.declSome
      (C2Prop.EvalProgExpr.maxOp
        (hIdx0 _ rfl)
        (hIdx1 _ rfl)
        (by simp [C2Prop.evalMaxVal, hi]))
      rfl
  let diff : C2Prop.I32 := BitVec.ofInt 32 (hi.toInt - lo.toInt)
  have hSub : C2Prop.evalProgBinOp .sub (.i32 hi) (.i32 lo) = .ok (.i32 diff) := by
    have hRng : C2Prop.inI32Range (hi.toInt - lo.toInt) = true := by
      unfold C2Prop.inI32Range C2Prop.I32_MIN C2Prop.I32_MAX
      rw [decide_eq_true_eq]; omega
    simp [C2Prop.evalProgBinOp, C2Prop.evalBinOpAll, C2Prop.i32SubChecked, hRng, diff]
  let a3 := a2 ++ [diff]
  have hPush : C2Prop.ExecProgStmt C2Prop.Generated.compiledProg
      ⟨[("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a2)], []⟩
      (.vecPush "a" (.bin .sub (.var "hi") (.var "lo")))
      (.normal ⟨[("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a3)], []⟩) _ :=
    C2Prop.ExecProgStmt.vecPush
      (arrVal := .arrI32 a2)
      (arrVal' := .arrI32 a3)
      (hArr := by rfl)
      (hVal := C2Prop.EvalProgExpr.bin
        (C2Prop.EvalProgExpr.var rfl)
        (C2Prop.EvalProgExpr.var rfl)
        hSub)
      (hPush := by simp [C2Prop.valVecPush, a3])
      (hUpd := rfl)
  have hRet : C2Prop.ExecProgStmt C2Prop.Generated.compiledProg
      ⟨[("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a3)], []⟩
      (.ret (.cast .i32 (.vecSize "a")))
      (.returned (.i32 (BitVec.ofInt 32 (a3.length : Int))) ⟨[("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a3)], []⟩) _ :=
    C2Prop.ExecProgStmt.ret
      (C2Prop.EvalProgExpr.cast
        (C2Prop.EvalProgExpr.vecSize (n := a3.length) (arrVal := .arrI32 a3) rfl rfl)
        (by simp [C2Prop.evalProgCast, BitVec.truncate]))
  have hBounds := C2Prop.ExecProgStmt.seqNormal
    (C2Prop.ExecProgStmt.seqNormal hSwap hDeclLo) hDeclHi
  have hBody := C2Prop.ExecProgStmt.seqNormal
    (C2Prop.ExecProgStmt.seqNormal hBounds hPush) hRet
  refine ⟨.i32 (BitVec.ofInt 32 (a3.length : Int)), _, _,
    C2Prop.ExecProgCall.call rfl rfl hBody rfl, ?_, ?_⟩
  · have hLen3 : (a3.length : Int) = (a.length + 1 : Int) := by
      simp [a3, ha2Len]
    change (BitVec.ofInt 32 (a3.length : Int)).toInt = (a.length + 1 : Int)
    rw [C2Prop.Proof.ofInt_toInt_eq _ (by omega) (by omega), hLen3]
  · change vec_minmax_swapPost a [("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a3)]
    have hDiff : diff = BitVec.ofInt 32
        (max a[0].toInt a[1].toInt - min a[0].toInt a[1].toInt) := by
      unfold diff hi lo
      split <;> split <;> congr 1 <;> omega
    simp only [a3, a2, a1, hDiff]
    cases a with
    | nil => simp at hLen2
    | cons x tail =>
      cases tail with
      | nil => simp at hLen2
      | cons y rest => rfl
