import C2Prop
import Spec
import Generated

private def sumBody : C2Prop.CStmt :=
  .seq (.assign "s" (.add (.var "s") (.var "i")))
       (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))

private def sumLoop : C2Prop.CStmt :=
  .whileLoop (.lt (.var "i") (.var "n")) sumBody

private theorem sumLoop_correct (n : C2Prop.I32) (hnLo : 4 ≤ n.toInt) (hnHi : n.toInt ≤ 65536)
    (k : Nat) (s i : C2Prop.I32)
    (hiLo : 0 ≤ i.toInt)
    (hsEq : s.toInt = i.toInt * (i.toInt - 1) / 2)
    (hk : i.toNat + k = n.toNat) :
    ∃ (s' : C2Prop.I32) (cLoop : Nat),
      C2Prop.ExecStmt [("i", .i32 i), ("s", .i32 s), ("n", .i32 n)]
        sumLoop (.normal [("i", .i32 n), ("s", .i32 s'), ("n", .i32 n)]) cLoop ∧
      s'.toInt = n.toInt * (n.toInt - 1) / 2 ∧
      cLoop = 12 * k + 4 := by
  induction k generalizing s i with
  | zero =>
      have hin : i = n := BitVec.eq_of_toNat_eq (by omega)
      subst hin
      refine ⟨s, 4, ?_, hsEq, rfl⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
              C2Prop.boolToI32, bind, Except.bind]
      · decide
  | succ k ih =>
      have hNtoNat : n.toInt = (n.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond n; have := n.isLt; omega
      have hItoNat : i.toInt = (i.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond i; have := i.isLt; omega
      have hiLtN : i.toInt < n.toInt := by omega
      have hSumBound : s.toInt + i.toInt = (i.toInt + 1) * i.toInt / 2 := by
        rw [hsEq]
        have hlin : (i.toInt + 1) * i.toInt = i.toInt * (i.toInt - 1) + i.toInt * 2 := by
          rw [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_comm i.toInt 2]
          omega
        rw [hlin, Int.add_mul_ediv_right _ _ (by decide : (2 : Int) ≠ 0)]
      have hNextLeMax : (i.toInt + 1) * i.toInt / 2 ≤ 2147483647 := by
        have hmul : (i.toInt + 1) * i.toInt ≤ 65536 * 65535 := by
          have := Int.mul_le_mul (show i.toInt + 1 ≤ 65536 by omega)
                                 (show i.toInt ≤ 65535 by omega)
                                 (by omega) (by omega)
          exact this
        omega
      have hSRange : C2Prop.inI32Range (s.toInt + i.toInt) = true :=
        C2Prop.inI32Range_of_bounds (by rw [hSumBound]; have := Int.mul_nonneg (show 0 ≤ i.toInt + 1 by omega) hiLo; omega) (by rw [hSumBound]; exact hNextLeMax)
      let s1 : C2Prop.I32 := BitVec.ofInt 32 (s.toInt + i.toInt)
      have hS1Int : s1.toInt = s.toInt + i.toInt := C2Prop.bitVec_ofInt_toInt (by rw [hSumBound]; have := Int.mul_nonneg (show 0 ≤ i.toInt + 1 by omega) hiLo; omega) (by rw [hSumBound]; exact hNextLeMax)
      have hAddS : C2Prop.i32AddChecked s i = .ok (.i32 s1) := by
        simp [C2Prop.i32AddChecked, hSRange, s1]
      have hI1Range : C2Prop.inI32Range (i.toInt + 1) = true :=
        C2Prop.inI32Range_of_bounds (by omega) (by omega)
      let i1 : C2Prop.I32 := BitVec.ofInt 32 (i.toInt + 1)
      have hI1Int : i1.toInt = i.toInt + 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
      have hI1Nat : i1.toNat = i.toNat + 1 := by
        have := BitVec.toInt_eq_toNat_cond i1; have := i1.isLt; omega
      have hAddI : C2Prop.i32AddChecked i (1#32) = .ok (.i32 i1) := by
        simp [C2Prop.i32AddChecked, hI1Range, i1]
      have hStepS : C2Prop.ExecStmt
          [("i", .i32 i), ("s", .i32 s), ("n", .i32 n)]
          (.assign "s" (.add (.var "s") (.var "i")))
          (.normal [("i", .i32 i), ("s", .i32 s1), ("n", .i32 n)]) 4 := by
        apply C2Prop.ExecStmt.assign (v := .i32 s1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp, hAddS, bind, Except.bind]
        · rfl
      have hStepI : C2Prop.ExecStmt
          [("i", .i32 i), ("s", .i32 s1), ("n", .i32 n)]
          (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))
          (.normal [("i", .i32 i1), ("s", .i32 s1), ("n", .i32 n)]) 4 := by
        apply C2Prop.ExecStmt.assign (v := .i32 i1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp, hAddI, bind, Except.bind]
        · rfl
      have hS1Eq : s1.toInt = i1.toInt * (i1.toInt - 1) / 2 := by
        rw [hS1Int, hI1Int]; simpa using hSumBound
      obtain ⟨s', cRest, hRest, hPost, hCostRest⟩ := ih s1 i1 (by omega) hS1Eq (by omega)
      refine ⟨s', 3 + (4 + 4) + cRest + 1, ?_, hPost, by omega⟩
      apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 8)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
              C2Prop.boolToI32, hiLtN, bind, Except.bind]
      · decide
      · exact C2Prop.ExecStmt.seqNormal hStepS hStepI
      · exact hRest

theorem verified : C2Prop.Generated.obligation := by
  intro n hPre
  rcases hPre with ⟨hnLo, hnHi⟩
  have hNtoNat : n.toInt = (n.toNat : Int) := by
    have := BitVec.toInt_eq_toNat_cond n; have := n.isLt; omega
  -- 1. Execute original O(n) loop
  have hD1 : C2Prop.ExecStmt [("n", .i32 n)]
      (.decl .i32 "s" (some (.litI32 (BitVec.ofInt 32 0))))
      (.normal [("s", .i32 (BitVec.ofInt 32 0)), ("n", .i32 n)]) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr]
    · rfl
  have hD2 : C2Prop.ExecStmt [("s", .i32 (BitVec.ofInt 32 0)), ("n", .i32 n)]
      (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 0))))
      (.normal [("i", .i32 (BitVec.ofInt 32 0)), ("s", .i32 (BitVec.ofInt 32 0)), ("n", .i32 n)]) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr]
    · rfl
  obtain ⟨sOut, cLoop, hLoop, hSOut, hCLoop⟩ :=
    sumLoop_correct n hnLo hnHi n.toNat (0#32) (0#32) (by decide) (by decide) (by simp)
  have hRetOrig : C2Prop.ExecStmt [("i", .i32 n), ("s", .i32 sOut), ("n", .i32 n)]
      (.ret (.var "s")) (.returned (.i32 sOut)) 2 := by
    apply C2Prop.ExecStmt.ret
    simp [C2Prop.evalExpr, C2Prop.Env.lookup]
  have hOrigExec : C2Prop.Exec C2Prop.Generated.compiledOrig [(.i32 n)] (.i32 sOut) (((2 + 2) + cLoop) + 2) := by
    apply C2Prop.Exec.call (env := [("n", .i32 n)])
    · rfl
    · exact C2Prop.ExecStmt.seqNormal
        (C2Prop.ExecStmt.seqNormal (C2Prop.ExecStmt.seqNormal hD1 hD2) hLoop) hRetOrig
    · rfl
  -- 2. Execute overflow-safe O(1) parity closed-form
  have hNm1Range : C2Prop.inI32Range (n.toInt - 1) = true :=
    C2Prop.inI32Range_of_bounds (by omega) (by omega)
  let nm1 : C2Prop.I32 := BitVec.ofInt 32 (n.toInt - 1)
  have hNm1Int : nm1.toInt = n.toInt - 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
  have hSubNm1 : C2Prop.i32SubChecked n (1#32) = .ok (.i32 nm1) := by
    simp [C2Prop.i32SubChecked, hNm1Range, nm1]
  have hModEq : Int.tmod n.toInt 2 = n.toInt % 2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hModRange : C2Prop.inI32Range (Int.tmod n.toInt 2) = true :=
    C2Prop.inI32Range_of_bounds (by omega) (by omega)
  let rem : C2Prop.I32 := BitVec.ofInt 32 (Int.tmod n.toInt 2)
  have hRemInt : rem.toInt = n.toInt % 2 := by
    rw [C2Prop.bitVec_ofInt_toInt (by omega) (by omega), hModEq]
  have hMod2 : C2Prop.i32ModChecked n (2#32) = .ok (.i32 rem) := by
    have h2 : (2#32 : C2Prop.I32).toInt = 2 := rfl
    unfold C2Prop.i32ModChecked
    simp [h2, rem]
  by_cases hEven : n.toInt % 2 = 0
  · have hHalfEq : Int.tdiv n.toInt 2 = n.toInt / 2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
    let half : C2Prop.I32 := BitVec.ofInt 32 (Int.tdiv n.toInt 2)
    have hHalfInt : half.toInt = n.toInt / 2 := by
      rw [C2Prop.bitVec_ofInt_toInt (by omega) (by omega), hHalfEq]
    have hDiv2 : C2Prop.i32DivChecked n (2#32) = .ok (.i32 half) := by
      have h2 : (2#32 : C2Prop.I32).toInt = 2 := rfl
      unfold C2Prop.i32DivChecked
      simp [h2, half]
    have hProdEq : half.toInt * nm1.toInt = n.toInt * (n.toInt - 1) / 2 := by
      rw [hHalfInt, hNm1Int]
      have h2k : n.toInt = 2 * (n.toInt / 2) := by omega
      have hAssoc : n.toInt * (n.toInt - 1) = 2 * (n.toInt / 2 * (n.toInt - 1)) := by
        calc n.toInt * (n.toInt - 1) = (2 * (n.toInt / 2)) * (n.toInt - 1) := by rw [← h2k]
        _ = 2 * (n.toInt / 2 * (n.toInt - 1)) := Int.mul_assoc _ _ _
      rw [hAssoc, Int.mul_ediv_cancel_left _ (by decide : (2 : Int) ≠ 0)]
    have hProdNonneg : 0 ≤ half.toInt * nm1.toInt :=
      Int.mul_nonneg (by omega) (by omega)
    have hProdMax : n.toInt * (n.toInt - 1) / 2 ≤ 2147483647 := by
      have := Int.mul_le_mul hnHi (show n.toInt - 1 ≤ 65535 by omega) (by omega) (by omega)
      omega
    have hMulRange : C2Prop.inI32Range (half.toInt * nm1.toInt) = true :=
      C2Prop.inI32Range_of_bounds (by omega) (by omega)
    have hMulEqSOut : BitVec.ofInt 32 (half.toInt * nm1.toInt) = sOut := by
      apply BitVec.eq_of_toInt_eq
      rw [C2Prop.bitVec_ofInt_toInt (by omega) (by omega), hProdEq, hSOut]
    have hMulOk : C2Prop.i32MulChecked half nm1 = .ok (.i32 sOut) := by
      simp [C2Prop.i32MulChecked, hMulRange, hMulEqSOut]
    have hOptExec : C2Prop.Exec C2Prop.Generated.compiledOpt [(.i32 n)] (.i32 sOut) (5 + 8 + 1) := by
      apply C2Prop.Exec.call (env := [("n", .i32 n)])
      · rfl
      · apply C2Prop.ExecStmt.iteTrue (v := .i32 (1 : BitVec 32)) (c1 := 5) (c2 := 8)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp, hMod2,
                C2Prop.evalCmpOp, C2Prop.boolToI32, hRemInt, hEven, bind, Except.bind]
        · decide
        · apply C2Prop.ExecStmt.ret
          simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp,
                hDiv2, hSubNm1, hMulOk, bind, Except.bind]
      · rfl
    refine ⟨.i32 sOut, ((2 + 2) + cLoop) + 2, 14, hOrigExec, hOptExec, by omega⟩
  · have hOdd : n.toInt % 2 = 1 := by omega
    have hHalfEq : Int.tdiv nm1.toInt 2 = nm1.toInt / 2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
    let half : C2Prop.I32 := BitVec.ofInt 32 (Int.tdiv nm1.toInt 2)
    have hHalfInt : half.toInt = (n.toInt - 1) / 2 := by
      rw [C2Prop.bitVec_ofInt_toInt (by omega) (by omega), hHalfEq, hNm1Int]
    have hDiv2 : C2Prop.i32DivChecked nm1 (2#32) = .ok (.i32 half) := by
      have h2 : (2#32 : C2Prop.I32).toInt = 2 := rfl
      unfold C2Prop.i32DivChecked
      simp [h2, half]
    have hProdEq : n.toInt * half.toInt = n.toInt * (n.toInt - 1) / 2 := by
      rw [hHalfInt]
      have h2k : n.toInt - 1 = 2 * ((n.toInt - 1) / 2) := by omega
      conv => rhs; rw [h2k]
      rw [show n.toInt * (2 * ((n.toInt - 1) / 2)) = 2 * (n.toInt * ((n.toInt - 1) / 2)) by
            rw [← Int.mul_assoc, Int.mul_comm n.toInt 2, Int.mul_assoc],
          Int.mul_ediv_cancel_left _ (by decide : (2 : Int) ≠ 0)]
    have hProdNonneg : 0 ≤ n.toInt * half.toInt :=
      Int.mul_nonneg (by omega) (by omega)
    have hProdMax : n.toInt * (n.toInt - 1) / 2 ≤ 2147483647 := by
      have := Int.mul_le_mul hnHi (show n.toInt - 1 ≤ 65535 by omega) (by omega) (by omega)
      omega
    have hMulRange : C2Prop.inI32Range (n.toInt * half.toInt) = true :=
      C2Prop.inI32Range_of_bounds (by omega) (by omega)
    have hMulEqSOut : BitVec.ofInt 32 (n.toInt * half.toInt) = sOut := by
      apply BitVec.eq_of_toInt_eq
      rw [C2Prop.bitVec_ofInt_toInt (by omega) (by omega), hProdEq, hSOut]
    have hMulOk : C2Prop.i32MulChecked n half = .ok (.i32 sOut) := by
      simp [C2Prop.i32MulChecked, hMulRange, hMulEqSOut]
    have hOptExec : C2Prop.Exec C2Prop.Generated.compiledOpt [(.i32 n)] (.i32 sOut) (5 + 8 + 1) := by
      apply C2Prop.Exec.call (env := [("n", .i32 n)])
      · rfl
      · apply C2Prop.ExecStmt.iteFalse (v := .i32 (0 : BitVec 32)) (c1 := 5) (c2 := 8)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp, hMod2,
                C2Prop.evalCmpOp, C2Prop.boolToI32, hRemInt, hEven, bind, Except.bind]
        · decide
        · apply C2Prop.ExecStmt.ret
          simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp,
                hSubNm1, hDiv2, hMulOk, bind, Except.bind]
      · rfl
    refine ⟨.i32 sOut, ((2 + 2) + cLoop) + 2, 14, hOrigExec, hOptExec, by omega⟩
