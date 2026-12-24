import C2Prop
import Spec
import Generated

private def lsBody : C2Prop.CStmt :=
  .seq (.ite (.eq (.index "a" (.var "i")) (.var "target")) (.ret (.var "i")) .skip)
       (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))

private def lsLoop : C2Prop.CStmt :=
  .whileLoop (.lt (.var "i") (.var "n")) lsBody

private theorem lsLoop_correct (a : List C2Prop.I32) (n target : C2Prop.I32)
    (hNLo : 0 ≤ n.toInt) (hNHi : n.toInt ≤ a.length)
    (k : Nat) (i : C2Prop.I32)
    (hiLo : 0 ≤ i.toInt)
    (hk : i.toNat + k = n.toNat) :
    let res := linear_searchAux a n.toNat target.toNat i.toNat
    if res = -1 then
      ∃ cost, C2Prop.ExecStmt
        [("i", .i32 i), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]
        lsLoop (.normal [("i", .i32 n), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]) cost ∧
        cost ≤ 14 * k + 4
    else
      ∃ (out : C2Prop.I32) (cost : Nat),
        C2Prop.ExecStmt
          [("i", .i32 i), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]
          lsLoop (.returned (.i32 out)) cost ∧ out.toInt = res ∧ cost ≤ 14 * k + 4 := by
  induction k generalizing i with
  | zero =>
      have hinNat : i.toNat = n.toNat := by omega
      have hin : i = n := BitVec.eq_of_toNat_eq hinNat
      subst hin
      have hres : linear_searchAux a i.toNat target.toNat i.toNat = -1 := by
        unfold linear_searchAux; simp
      simp only [hres, ite_true]
      refine ⟨4, ?_, by omega⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
              C2Prop.boolToI32, bind, Except.bind]
      · decide
  | succ k ih =>
      have hiNatLtN : i.toNat < n.toNat := by omega
      have hNtoNat : n.toInt = (n.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond n; have := n.isLt; omega
      have hItoNat : i.toInt = (i.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond i; have := i.isLt; omega
      have hiIntLtN : i.toInt < n.toInt := by omega
      have hiLtLen : i.toInt.toNat < a.length := by
        have : i.toInt.toNat = i.toNat := by omega
        omega
      have hGet : C2Prop.arrayGetChecked (.arrI32 a) (.i32 i) = .ok (.i32 a[i.toInt.toNat]) := by
        simp [C2Prop.arrayGetChecked, hiLo, hiLtLen]
      let elem := a[i.toInt.toNat]
      have hElemEq : elem.toInt == target.toInt ↔ elem.toNat == target.toNat := by
        constructor
        · intro h
          have : elem.toInt = target.toInt := by simpa using h
          have he : elem = target := BitVec.eq_of_toInt_eq this
          simp [he]
        · intro h
          have : elem.toNat = target.toNat := by simpa using h
          have he : elem = target := BitVec.eq_of_toNat_eq this
          simp [he]
      have h2 : i.toNat < a.length := by omega
      have hAux : linear_searchAux a n.toNat target.toNat i.toNat =
          if (a[i.toNat]'h2).toNat == target.toNat then (i.toNat : Int)
          else linear_searchAux a n.toNat target.toNat (i.toNat + 1) := by
        conv => lhs; unfold linear_searchAux
        simp [hiNatLtN, h2]
      have hIdxEq : i.toInt.toNat = i.toNat := by omega
      by_cases hHit : elem.toInt = target.toInt
      · have hHitNat : (a[i.toNat]'h2).toNat == target.toNat := by
          have : elem.toNat == target.toNat := hElemEq.mp (by simpa using hHit)
          simpa [elem, hIdxEq] using this
        have hRes : linear_searchAux a n.toNat target.toNat i.toNat = (i.toNat : Int) := by
          rw [hAux]; simp [hHitNat]
        have hResNe : linear_searchAux a n.toNat target.toNat i.toNat ≠ -1 := by omega
        simp only [hResNe, ite_false]
        refine ⟨i, 3 + (5 + 2 + 1) + 1, ?_, by omega, by omega⟩
        apply C2Prop.ExecStmt.whileTrueReturn (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 8)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
                C2Prop.boolToI32, hiIntLtN, bind, Except.bind]
        · decide
        · apply C2Prop.ExecStmt.seqReturn
          apply C2Prop.ExecStmt.iteTrue (v := .i32 (1 : BitVec 32)) (c1 := 5) (c2 := 2)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hGet, elem,
                  C2Prop.evalCmpOp, C2Prop.boolToI32, hHit, bind, Except.bind]
          · decide
          · apply C2Prop.ExecStmt.ret
            simp [C2Prop.evalExpr, C2Prop.Env.lookup]
      · have hMissNat : ¬ ((a[i.toNat]'h2).toNat == target.toNat) := by
          intro h
          have : elem.toNat == target.toNat := by simpa [elem, hIdxEq] using h
          exact hHit (by simpa using hElemEq.mpr this)
        have hResEq : linear_searchAux a n.toNat target.toNat i.toNat =
            linear_searchAux a n.toNat target.toNat (i.toNat + 1) := by
          rw [hAux]; simp [hMissNat]
        have hNLe : n.toInt ≤ 2147483647 := C2Prop.i32_toInt_le n
        have hI1Range : C2Prop.inI32Range (i.toInt + 1) = true :=
          C2Prop.inI32Range_of_bounds (by omega) (by omega)
        let i1 : C2Prop.I32 := BitVec.ofInt 32 (i.toInt + 1)
        have hi1Int : i1.toInt = i.toInt + 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
        have hi1Lo : 0 ≤ i1.toInt := by omega
        have hi1Nat : i1.toNat = i.toNat + 1 := by
          have := BitVec.toInt_eq_toNat_cond i1; have := i1.isLt; omega
        have hAdd1 : C2Prop.i32AddChecked i (1#32) = .ok (.i32 i1) := by
          simp [C2Prop.i32AddChecked, hI1Range, i1]
        have hBody : C2Prop.ExecStmt
            [("i", .i32 i), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]
            lsBody
            (.normal [("i", .i32 i1), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]) 10 := by
          apply C2Prop.ExecStmt.seqNormal (c1 := 6) (c2 := 4)
          · apply C2Prop.ExecStmt.iteFalse (v := .i32 (0 : BitVec 32)) (c1 := 5) (c2 := 0)
            · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hGet, elem,
                    C2Prop.evalCmpOp, C2Prop.boolToI32, hHit, bind, Except.bind]
            · decide
            · exact C2Prop.ExecStmt.skip
          · apply C2Prop.ExecStmt.assign (v := .i32 i1) (c := 3)
            · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp, hAdd1, bind, Except.bind]
            · rfl
        have ihStep := ih i1 hi1Lo (by omega)
        simp only [hi1Nat] at ihStep
        simp only [hResEq]
        by_cases hTail : linear_searchAux a n.toNat target.toNat (i.toNat + 1) = -1
        · simp only [hTail, ite_true] at ihStep ⊢
          obtain ⟨costRest, hRest, hCostRest⟩ := ihStep
          refine ⟨3 + 10 + costRest + 1, ?_, by omega⟩
          apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 10)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
                  C2Prop.boolToI32, hiIntLtN, bind, Except.bind]
          · decide
          · exact hBody
          · exact hRest
        · simp only [hTail, ite_false] at ihStep ⊢
          obtain ⟨out, costRest, hRest, hPost, hCostRest⟩ := ihStep
          refine ⟨out, 3 + 10 + costRest + 1, ?_, hPost, by omega⟩
          apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 10)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
                  C2Prop.boolToI32, hiIntLtN, bind, Except.bind]
          · decide
          · exact hBody
          · exact hRest

theorem verified : C2Prop.Generated.obligation := by
  intro a n target hPre
  rcases hPre with ⟨hNLo, hNHi⟩
  have hDecl : C2Prop.ExecStmt [("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]
      (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 0))))
      (.normal [("i", .i32 (BitVec.ofInt 32 0)), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr]
    · rfl
  have hMain := lsLoop_correct a n target hNLo hNHi n.toNat (BitVec.ofInt 32 0) (by decide) (by simp)
  have h0Nat : (BitVec.ofInt 32 0).toNat = 0 := rfl
  simp only [h0Nat] at hMain
  by_cases hRes : linear_searchSpec a n target = -1
  · unfold linear_searchSpec at hRes
    simp only [hRes, ite_true] at hMain
    obtain ⟨cLoop, hLoop, hCost⟩ := hMain
    have hRet : C2Prop.ExecStmt
        [("i", .i32 n), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]
        (.ret (.neg (.litI32 (BitVec.ofInt 32 1))))
        (.returned (.i32 (BitVec.ofInt 32 (-1)))) 3 := by
      apply C2Prop.ExecStmt.ret
      simp [C2Prop.evalExpr, C2Prop.i32NegChecked, C2Prop.inI32Range,
            C2Prop.I32_MIN, C2Prop.I32_MAX, bind, Except.bind]
    refine ⟨.i32 (BitVec.ofInt 32 (-1)), (2 + cLoop) + 3, ?_, ?_, ?_⟩
    · apply C2Prop.Exec.call (env := [("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])
      · rfl
      · exact C2Prop.ExecStmt.seqNormal (C2Prop.ExecStmt.seqNormal hDecl hLoop) hRet
      · rfl
    · simp [C2Prop.Val.toBitVec, linear_searchSpec, hRes]
    · unfold linear_searchCost; omega
  · unfold linear_searchSpec at hRes
    simp only [hRes, ite_false] at hMain
    obtain ⟨out, cLoop, hLoop, hPost, hCost⟩ := hMain
    refine ⟨.i32 out, 2 + cLoop, ?_, ?_, ?_⟩
    · apply C2Prop.Exec.call (env := [("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])
      · rfl
      · exact C2Prop.ExecStmt.seqReturn (C2Prop.ExecStmt.seqNormal hDecl hLoop)
      · rfl
    · simpa [C2Prop.Val.toBitVec, linear_searchSpec] using hPost
    · unfold linear_searchCost; omega
