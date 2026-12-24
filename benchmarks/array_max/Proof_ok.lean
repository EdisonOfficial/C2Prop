import C2Prop
import Spec
import Generated

private def amaxBody : C2Prop.CStmt :=
  .seq (.ite (.gt (.index "a" (.var "i")) (.var "m"))
             (.assign "m" (.index "a" (.var "i")))
             .skip)
       (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))

private def amaxLoop : C2Prop.CStmt :=
  .whileLoop (.lt (.var "i") (.var "n")) amaxBody

private theorem amaxLoop_correct (a : List C2Prop.I32) (n : C2Prop.I32)
    (hNLo : 1 ≤ n.toInt) (hNHi : n.toInt ≤ a.length)
    (k : Nat) (i m : C2Prop.I32)
    (hiLo : 1 ≤ i.toInt)
    (hk : i.toNat + k = n.toNat) :
    ∃ (m' : C2Prop.I32) (cost : Nat),
      C2Prop.ExecStmt [("i", .i32 i), ("m", .i32 m), ("a", .arrI32 a), ("n", .i32 n)]
        amaxLoop (.normal [("i", .i32 n), ("m", .i32 m'), ("a", .arrI32 a), ("n", .i32 n)]) cost ∧
      m'.toInt = array_maxAux a n.toNat i.toNat m.toInt := by
  induction k generalizing i m with
  | zero =>
      have hin : i = n := BitVec.eq_of_toNat_eq (by omega)
      subst hin
      refine ⟨m, 4, ?_, ?_⟩
      · apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
                C2Prop.boolToI32, bind, Except.bind]
        · decide
      · unfold array_maxAux; simp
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
      have hIdxEq : i.toInt.toNat = i.toNat := by omega
      have hiLo0 : 0 ≤ i.toInt := by omega
      have hGet : C2Prop.arrayGetChecked (.arrI32 a) (.i32 i) = .ok (.i32 a[i.toInt.toNat]) := by
        simp [C2Prop.arrayGetChecked, hiLo0, hiLtLen]
      let elem := a[i.toInt.toNat]
      let m1 : C2Prop.I32 := if elem.toInt > m.toInt then elem else m
      have hNLe : n.toInt ≤ 2147483647 := C2Prop.i32_toInt_le n
      have hI1Lo : -2147483648 ≤ i.toInt + 1 := by omega
      have hI1Hi : i.toInt + 1 ≤ 2147483647 := by omega
      have hI1Range : C2Prop.inI32Range (i.toInt + 1) = true :=
        C2Prop.inI32Range_of_bounds hI1Lo hI1Hi
      let i1 : C2Prop.I32 := BitVec.ofInt 32 (i.toInt + 1)
      have hi1Int : i1.toInt = i.toInt + 1 := C2Prop.bitVec_ofInt_toInt hI1Lo hI1Hi
      have hi1Lo : 1 ≤ i1.toInt := by omega
      have hi1Nat : i1.toNat = i.toNat + 1 := by
        have := BitVec.toInt_eq_toNat_cond i1; have := i1.isLt; omega
      have hAdd1 : C2Prop.i32AddChecked i (1#32) = .ok (.i32 i1) := by
        simp [C2Prop.i32AddChecked, hI1Range, i1]
      have hIf : ∃ cIf, C2Prop.ExecStmt
          [("i", .i32 i), ("m", .i32 m), ("a", .arrI32 a), ("n", .i32 n)]
          (.ite (.gt (.index "a" (.var "i")) (.var "m"))
                (.assign "m" (.index "a" (.var "i")))
                .skip)
          (.normal [("i", .i32 i), ("m", .i32 m1), ("a", .arrI32 a), ("n", .i32 n)]) cIf := by
        by_cases hgt : elem.toInt > m.toInt
        · refine ⟨10, ?_⟩
          apply C2Prop.ExecStmt.iteTrue (v := .i32 (1 : BitVec 32)) (c1 := 5) (c2 := 4)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hGet, elem,
                  C2Prop.evalCmpOp, C2Prop.boolToI32, hgt, bind, Except.bind]
          · decide
          · apply C2Prop.ExecStmt.assign (v := .i32 elem) (c := 3)
            · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hGet, elem, bind, Except.bind]
            · simp [C2Prop.Env.update, C2Prop.Val.type, m1, hgt]; rfl
        · refine ⟨6, ?_⟩
          apply C2Prop.ExecStmt.iteFalse (v := .i32 (0 : BitVec 32)) (c1 := 5) (c2 := 0)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hGet, elem,
                  C2Prop.evalCmpOp, C2Prop.boolToI32, hgt, bind, Except.bind]
          · decide
          · simp [m1, hgt]; exact C2Prop.ExecStmt.skip
      obtain ⟨cIf, hIfStmt⟩ := hIf
      have hInc : C2Prop.ExecStmt
          [("i", .i32 i), ("m", .i32 m1), ("a", .arrI32 a), ("n", .i32 n)]
          (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))
          (.normal [("i", .i32 i1), ("m", .i32 m1), ("a", .arrI32 a), ("n", .i32 n)]) 4 := by
        apply C2Prop.ExecStmt.assign (v := .i32 i1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp, hAdd1, bind, Except.bind]
        · rfl
      obtain ⟨m', cRest, hRest, hPost⟩ := ih i1 m1 hi1Lo (by omega)
      refine ⟨m', 3 + (cIf + 4) + cRest + 1, ?_, ?_⟩
      · apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := cIf + 4)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
                C2Prop.boolToI32, hiIntLtN, bind, Except.bind]
        · decide
        · exact C2Prop.ExecStmt.seqNormal hIfStmt hInc
        · exact hRest
      · rw [hPost, hi1Nat]
        conv => rhs; unfold array_maxAux
        have h2 : i.toNat < a.length := by omega
        simp only [hiNatLtN, h2, dite_true, ite_true, m1, elem, hIdxEq]
        by_cases hgt : (a[i.toNat]'h2).toInt > m.toInt <;> simp [hgt]

theorem verified : C2Prop.Generated.obligation := by
  intro a n hPre
  rcases hPre with ⟨hNLo, hNHi⟩
  have hLenPos : 0 < a.length := by omega
  have hGet0 : C2Prop.arrayGetChecked (.arrI32 a) (.i32 (0#32)) = .ok (.i32 a[0]) := by
    simp [C2Prop.arrayGetChecked, hLenPos]
  have hD1 : C2Prop.ExecStmt [("a", .arrI32 a), ("n", .i32 n)]
      (.decl .i32 "m" (some (.index "a" (.litI32 (BitVec.ofInt 32 0)))))
      (.normal [("m", .i32 a[0]), ("a", .arrI32 a), ("n", .i32 n)]) 4 := by
    apply C2Prop.ExecStmt.declSome (v := .i32 a[0]) (c := 3)
    · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hGet0, bind, Except.bind]
    · rfl
  have hD2 : C2Prop.ExecStmt [("m", .i32 a[0]), ("a", .arrI32 a), ("n", .i32 n)]
      (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 1))))
      (.normal [("i", .i32 (BitVec.ofInt 32 1)), ("m", .i32 a[0]), ("a", .arrI32 a), ("n", .i32 n)]) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr]
    · rfl
  have h1Nat : (BitVec.ofInt 32 1).toNat = 1 := rfl
  have hNtoNat : n.toInt = (n.toNat : Int) := by
    have := BitVec.toInt_eq_toNat_cond n; have := n.isLt; omega
  obtain ⟨m', cLoop, hLoop, hPost⟩ :=
    amaxLoop_correct a n hNLo hNHi (n.toNat - 1) (BitVec.ofInt 32 1) a[0] (by decide) (by omega)
  have hRet : C2Prop.ExecStmt [("i", .i32 n), ("m", .i32 m'), ("a", .arrI32 a), ("n", .i32 n)]
      (.ret (.var "m")) (.returned (.i32 m')) 2 := by
    apply C2Prop.ExecStmt.ret
    simp [C2Prop.evalExpr, C2Prop.Env.lookup]
  refine ⟨.i32 m', ((4 + 2) + cLoop) + 2, ?_, ?_⟩
  · apply C2Prop.Exec.call (env := [("a", .arrI32 a), ("n", .i32 n)])
    · rfl
    · exact C2Prop.ExecStmt.seqNormal
        (C2Prop.ExecStmt.seqNormal (C2Prop.ExecStmt.seqNormal hD1 hD2) hLoop) hRet
    · rfl
  · simp [C2Prop.Val.toBitVec, array_maxSpec, hLenPos, hPost, h1Nat]
