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

open C2Prop in
theorem verified : C2Prop.Generated.obligation := by
  intro a ⟨hLen2, hLenMax, hLastLo, hLastHi⟩
  let aRev := a.reverse
  have hRevLen : aRev.length = a.length := List.length_reverse
  let aPop := aRev.dropLast
  have hPopLen : aPop.length = a.length - 1 := by
    simp [aPop, List.length_dropLast, hRevLen]
  have hPop0 : aPop[0]'(by omega) = a[a.length - 1]'(by omega) := by
    simp [aPop, aRev, List.getElem_reverse]
    congr 1; omega
  have hRevStmt : ExecProgStmt C2Prop.Generated.compiledProg
      [("a", .arrI32 a)]
      (.vecReverse "a")
      (.normal [("a", .arrI32 aRev)]) _ :=
    ExecProgStmt.vecReverse
      (arrVal := .arrI32 a)
      (arrVal' := .arrI32 aRev)
      (hArr := by simp [Env.lookup])
      (hRev := by simp [valVecReverse, aRev])
      (hUpd := by simp [Env.update, Val.type]; rfl)
  have hPopStmt : ExecProgStmt C2Prop.Generated.compiledProg
      [("a", .arrI32 aRev)]
      (.vecPop "a")
      (.normal [("a", .arrI32 aPop)]) _ :=
    ExecProgStmt.vecPop
      (arrVal := .arrI32 aRev)
      (arrVal' := .arrI32 aPop)
      (hArr := by simp [Env.lookup])
      (hPop := by
        cases hEq : aRev with
        | nil =>
          have : aRev.length = 0 := by rw [hEq]; rfl
          omega
        | cons x xs =>
          simp [valVecPop, aPop, hEq])
      (hUpd := by simp [Env.update, Val.type]; rfl)
  let last : I32 := a[a.length - 1]'(by omega)
  have hLastBnd : -1000000 ≤ last.toInt ∧ last.toInt ≤ 1000000 := ⟨hLastLo, hLastHi⟩
  let head : I32 := if last.toInt < 0 then BitVec.ofInt 32 (-last.toInt) else last
  have hAbs : evalAbsVal (.i32 last) = .ok (.i32 head) := by
    by_cases hNeg : last.toInt < 0
    · have hRng : inI32Range (-last.toInt) = true := by
        unfold inI32Range I32_MIN I32_MAX; rw [decide_eq_true_eq]; omega
      simp [evalAbsVal, hNeg, i32NegChecked, hRng, head]
    · simp [evalAbsVal, hNeg, head]
  have hHeadInt : head.toInt = if last.toInt < 0 then -last.toInt else last.toInt := by
    by_cases hNeg : last.toInt < 0
    · simp only [head, hNeg, ↓reduceIte]
      exact C2Prop.Proof.ofInt_toInt_eq (-last.toInt) (by omega) (by omega)
    · simp [head, hNeg]
  have hDeclHead : ExecProgStmt C2Prop.Generated.compiledProg
      [("a", .arrI32 aPop)]
      (.decl .i32 "head" (some (.absOp (.index "a" (.litI32 (BitVec.ofInt 32 0))))))
      (.normal [("head", .i32 head), ("a", .arrI32 aPop)]) _ :=
    ExecProgStmt.declSome
      (EvalProgExpr.absOp
        (EvalProgExpr.index (arrVal := .arrI32 aPop) (by simp [Env.lookup]) EvalProgExpr.litI32
          (by simp [arrayGetChecked, hPopLen, show 0 < a.length - 1 by omega, hPop0, last]))
        hAbs)
      rfl
  let sz : I32 := BitVec.ofInt 32 (aPop.length : Int)
  have hSzInt : sz.toInt = (a.length - 1 : Int) := by
    change (BitVec.ofInt 32 (aPop.length : Int)).toInt = (a.length - 1 : Int)
    rw [C2Prop.Proof.ofInt_toInt_eq _ (by omega) (by omega), hPopLen]
    omega
  let sumVal : I32 := BitVec.ofInt 32 (head.toInt + sz.toInt)
  have hAdd : evalProgBinOp .add (.i32 head) (.i32 sz) = .ok (.i32 sumVal) := by
    have hRng : inI32Range (head.toInt + sz.toInt) = true := by
      unfold inI32Range I32_MIN I32_MAX; rw [decide_eq_true_eq]
      rw [hHeadInt, hSzInt]; split <;> omega
    simp [evalProgBinOp, evalBinOpAll, i32AddChecked, hRng, sumVal]
  have hRet : ExecProgStmt C2Prop.Generated.compiledProg
      [("head", .i32 head), ("a", .arrI32 aPop)]
      (.ret (.bin .add (.var "head") (.vecSize "a")))
      (.returned (.i32 sumVal)) _ :=
    ExecProgStmt.ret
      (EvalProgExpr.bin
        (EvalProgExpr.var (by simp [Env.lookup]))
        (EvalProgExpr.vecSize (arrVal := .arrI32 aPop) (by simp [Env.lookup]) (by simp [valVecLen]))
        hAdd)
  refine ⟨.i32 sumVal, _,
    ExecProgCall.call rfl rfl
      (ExecProgStmt.seqNormal hRevStmt
        (ExecProgStmt.seqNormal hPopStmt
          (ExecProgStmt.seqNormal hDeclHead hRet)))
      rfl, ?_⟩
  change sumVal.toInt = vec_reverse_absSpec a
  simp only [sumVal, vec_reverse_absSpec, hLen2, ↓reduceDIte]
  rw [C2Prop.Proof.ofInt_toInt_eq _ (by rw [hHeadInt, hSzInt]; split <;> omega)
      (by rw [hHeadInt, hSzInt]; split <;> omega), hHeadInt, hSzInt]
