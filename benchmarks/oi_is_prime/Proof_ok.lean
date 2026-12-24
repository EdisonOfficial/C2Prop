import C2Prop
import Spec
import Generated

private def primeCond : C2Prop.CExpr :=
  .le (.mul (.var "i") (.var "i")) (.var "n")

private def primeBody : C2Prop.CStmt :=
  .seq
    (.ite (.eq (.mod (.var "n") (.var "i")) (.litI32 0#32))
      (.ret (.litI32 0#32))
      .skip)
    (.assign "i" (.add (.var "i") (.litI32 1#32)))

private theorem i32_ofInt_toInt (x : Int) (hLo : (-2147483648 : Int) ≤ x) (hHi : x ≤ 2147483647) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  simp only [show (2 ^ 32 : Nat) = 4294967296 by decide,
             show ((4294967296 : Nat) : Int) = 4294967296 by rfl]
  split <;> omega

private theorem i32_mul_ok (a b : C2Prop.I32)
    (hLo : (-2147483648 : Int) ≤ a.toInt * b.toInt) (hHi : a.toInt * b.toInt ≤ 2147483647) :
    C2Prop.i32MulChecked a b = .ok (.i32 (BitVec.ofInt 32 (a.toInt * b.toInt))) := by
  have hr : C2Prop.inI32Range (a.toInt * b.toInt) = true := by
    unfold C2Prop.inI32Range C2Prop.I32_MIN C2Prop.I32_MAX
    exact decide_eq_true ⟨hLo, hHi⟩
  simp [C2Prop.i32MulChecked, hr]

private theorem i32_add_ok (a b : C2Prop.I32)
    (hLo : (-2147483648 : Int) ≤ a.toInt + b.toInt) (hHi : a.toInt + b.toInt ≤ 2147483647) :
    C2Prop.i32AddChecked a b = .ok (.i32 (BitVec.ofInt 32 (a.toInt + b.toInt))) := by
  have hr : C2Prop.inI32Range (a.toInt + b.toInt) = true := by
    unfold C2Prop.inI32Range C2Prop.I32_MIN C2Prop.I32_MAX
    exact decide_eq_true ⟨hLo, hHi⟩
  simp [C2Prop.i32AddChecked, hr]

private theorem prime_loop (n : C2Prop.I32) (hNLo : 1 < n.toInt) (hNHi : n.toInt ≤ 1000000000) :
    ∀ (k : Nat) (i : C2Prop.I32),
      2 ≤ i.toInt →
      i.toInt ≤ 31623 →
      31624 - i.toInt.toNat ≤ k →
      (∀ d : Int, 2 ≤ d → d < i.toInt → n.toInt % d ≠ 0) →
      ∃ (cost : Nat),
        (C2Prop.ExecStmt [("i", .i32 i), ("n", .i32 n)]
          (.whileLoop primeCond primeBody)
          (.returned (.i32 0#32)) cost ∧
          ¬ isPrimeProp n.toInt) ∨
        (∃ i', C2Prop.ExecStmt [("i", .i32 i), ("n", .i32 n)]
          (.whileLoop primeCond primeBody)
          (.normal [("i", .i32 i'), ("n", .i32 n)]) cost ∧
          isPrimeProp n.toInt) := by
  have h1Int : (1#32 : C2Prop.I32).toInt = 1 := rfl
  intro k
  induction k with
  | zero =>
    intro i hiLo hiHi hk _
    omega
  | succ k ih =>
    intro i hiLo hiHi hk hNoDiv
    have hSqLo : (-2147483648 : Int) ≤ i.toInt * i.toInt := by
      have := Int.mul_nonneg (show 0 ≤ i.toInt by omega) (show 0 ≤ i.toInt by omega)
      omega
    have hSqHi : i.toInt * i.toInt ≤ 2147483647 := by
      have h1 : i.toInt * i.toInt ≤ 31623 * 31623 :=
        Int.mul_le_mul hiHi hiHi (by omega) (by omega)
      omega
    let sq : C2Prop.I32 := BitVec.ofInt 32 (i.toInt * i.toInt)
    have hSqInt : sq.toInt = i.toInt * i.toInt := i32_ofInt_toInt _ hSqLo hSqHi
    have hMul : C2Prop.i32MulChecked i i = .ok (.i32 sq) := i32_mul_ok i i hSqLo hSqHi
    by_cases hLe : i.toInt * i.toInt ≤ n.toInt
    · have hINe0 : i.toInt ≠ 0 := by omega
      have hTmod : Int.tmod n.toInt i.toInt = n.toInt % i.toInt :=
        Int.tmod_eq_emod_of_nonneg (by omega)
      have hRemLo : (-2147483648 : Int) ≤ n.toInt % i.toInt := by
        have := Int.emod_nonneg n.toInt (show i.toInt ≠ 0 by omega); omega
      have hRemHi : n.toInt % i.toInt ≤ 2147483647 := by
        have := Int.emod_lt_of_pos n.toInt (show 0 < i.toInt by omega); omega
      let rem : C2Prop.I32 := BitVec.ofInt 32 (n.toInt % i.toInt)
      have hRemInt : rem.toInt = n.toInt % i.toInt := i32_ofInt_toInt _ hRemLo hRemHi
      have hModOk : C2Prop.i32ModChecked n i = .ok (.i32 rem) := by
        simp [C2Prop.i32ModChecked, C2Prop.I32_MIN, hINe0, hTmod, rem]
        intro h1 h2; omega
      by_cases hDiv0 : n.toInt % i.toInt = 0
      · have hRem0 : rem.toInt = 0 := by omega
        refine ⟨5 + (5 + (1 + 1) + 1) + 1, Or.inl ⟨?_, ?_⟩⟩
        · apply C2Prop.ExecStmt.whileTrueReturn (vc := .i32 1#32) (c1 := 5) (c2 := 5 + (1 + 1) + 1)
          · simp [primeCond, C2Prop.evalExpr, C2Prop.Env.lookup, hMul, C2Prop.boolToI32,
                  hSqInt, hLe, bind, Except.bind]
          · rfl
          · apply C2Prop.ExecStmt.seqReturn
            apply C2Prop.ExecStmt.iteTrue (v := .i32 1#32) (c1 := 5) (c2 := 1 + 1)
            · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hModOk, C2Prop.boolToI32,
                    hRem0, bind, Except.bind]
            · rfl
            · apply C2Prop.ExecStmt.ret (v := .i32 0#32) (c := 1)
              rfl
        · intro ⟨_, hAll⟩
          exact hAll i.toInt hiLo hLe hDiv0
      · have hRemNe : rem.toInt ≠ 0 := by omega
        have hI1Le : i.toInt + 1 ≤ 31623 := by
          have : i.toInt < 31623 := by
            by_cases hEq : i.toInt = 31623
            · rw [hEq] at hLe; omega
            · omega
          omega
        let i1 : C2Prop.I32 := BitVec.ofInt 32 (i.toInt + 1)
        have hI1Int : i1.toInt = i.toInt + 1 := i32_ofInt_toInt _ (by omega) (by omega)
        have hAdd : C2Prop.i32AddChecked i 1#32 = .ok (.i32 i1) :=
          i32_add_ok i 1#32 (by omega) (by omega)
        have hNoDiv1 : ∀ d : Int, 2 ≤ d → d < i1.toInt → n.toInt % d ≠ 0 := by
          intro d hd1 hd2
          by_cases hdEq : d = i.toInt
          · subst hdEq; exact hDiv0
          · exact hNoDiv d hd1 (by omega)
        have hBody :
            C2Prop.ExecStmt [("i", .i32 i), ("n", .i32 n)] primeBody
              (.normal [("i", .i32 i1), ("n", .i32 n)]) ((5 + 0 + 1) + 4) := by
          apply C2Prop.ExecStmt.seqNormal (env1 := [("i", .i32 i), ("n", .i32 n)])
          · apply C2Prop.ExecStmt.iteFalse (v := .i32 0#32) (c1 := 5) (c2 := 0)
            · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hModOk, C2Prop.boolToI32,
                    hRemNe, bind, Except.bind]
            · rfl
            · exact C2Prop.ExecStmt.skip
          · apply C2Prop.ExecStmt.assign (v := .i32 i1) (c := 3)
            · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hAdd, bind, Except.bind]
            · rfl
        rcases ih i1 (by omega) (by omega) (by omega) hNoDiv1 with ⟨costRest, hRes⟩
        rcases hRes with ⟨hRet, hNotP⟩ | ⟨i', hNorm, hP⟩
        · refine ⟨5 + ((5 + 0 + 1) + 4) + costRest + 1, Or.inl ⟨?_, hNotP⟩⟩
          apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 1#32)
            (env1 := [("i", .i32 i1), ("n", .i32 n)])
          · simp [primeCond, C2Prop.evalExpr, C2Prop.Env.lookup, hMul, C2Prop.boolToI32,
                  hSqInt, hLe, bind, Except.bind]
          · rfl
          · exact hBody
          · exact hRet
        · refine ⟨5 + ((5 + 0 + 1) + 4) + costRest + 1, Or.inr ⟨i', ?_, hP⟩⟩
          apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 1#32)
            (env1 := [("i", .i32 i1), ("n", .i32 n)])
          · simp [primeCond, C2Prop.evalExpr, C2Prop.Env.lookup, hMul, C2Prop.boolToI32,
                  hSqInt, hLe, bind, Except.bind]
          · rfl
          · exact hBody
          · exact hNorm
    · have hPrime : isPrimeProp n.toInt := by
        refine ⟨hNLo, fun d hd1 hd2 => ?_⟩
        have hdLt : d < i.toInt := by
          by_cases hGe : i.toInt ≤ d
          · have : i.toInt * i.toInt ≤ d * d := Int.mul_le_mul hGe hGe (by omega) (by omega)
            omega
          · omega
        exact hNoDiv d hd1 hdLt
      refine ⟨6, Or.inr ⟨i, ?_, hPrime⟩⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 5)
      · simp [primeCond, C2Prop.evalExpr, C2Prop.Env.lookup, hMul, C2Prop.boolToI32,
              hSqInt, hLe, bind, Except.bind]
      · rfl

theorem verified : C2Prop.Generated.obligation := by
  intro n hNHi
  by_cases hLe1 : n.toInt ≤ 1
  · refine ⟨.i32 0#32, (3 + (1 + 1) + 1), ?_, ?_⟩
    · apply C2Prop.Exec.call (env := [("n", .i32 n)])
      · rfl
      · apply C2Prop.ExecStmt.seqReturn
        apply C2Prop.ExecStmt.seqReturn
        apply C2Prop.ExecStmt.seqReturn
        apply C2Prop.ExecStmt.iteTrue (v := .i32 1#32) (c1 := 3) (c2 := 1 + 1)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, hLe1, bind, Except.bind]
        · rfl
        · apply C2Prop.ExecStmt.ret (v := .i32 0#32) (c := 1)
          rfl
      · rfl
    · have hNotP : ¬ isPrimeProp n.toInt := by intro ⟨h1, _⟩; omega
      simp [C2Prop.Val.toBitVec, is_primeSpec, hNotP]
  · have hGt1 : 1 < n.toInt := by omega
    have hIfFalse :
        C2Prop.ExecStmt [("n", .i32 n)]
          (.ite (.le (.var "n") (.litI32 1#32)) (.ret (.litI32 0#32)) .skip)
          (.normal [("n", .i32 n)]) (3 + 0 + 1) := by
      apply C2Prop.ExecStmt.iteFalse (v := .i32 0#32) (c1 := 3) (c2 := 0)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, hLe1, bind, Except.bind]
      · rfl
      · exact C2Prop.ExecStmt.skip
    have h2Int : (2#32 : C2Prop.I32).toInt = 2 := rfl
    have hNoDiv0 : ∀ d : Int, 2 ≤ d → d < (2#32 : C2Prop.I32).toInt → n.toInt % d ≠ 0 := by
      intro d h1 h2; omega
    rcases prime_loop n hGt1 hNHi 31624 2#32 (by omega) (by omega) (by omega) hNoDiv0 with
      ⟨cost, hRes⟩
    rcases hRes with ⟨hRet, hNotP⟩ | ⟨i', hNorm, hP⟩
    · refine ⟨.i32 0#32, (((3 + 0 + 1) + (1 + 1)) + cost), ?_, ?_⟩
      · apply C2Prop.Exec.call (env := [("n", .i32 n)])
        · rfl
        · apply C2Prop.ExecStmt.seqReturn
          apply C2Prop.ExecStmt.seqNormal (env1 := [("i", .i32 2#32), ("n", .i32 n)])
          · apply C2Prop.ExecStmt.seqNormal (env1 := [("n", .i32 n)])
            · exact hIfFalse
            · apply C2Prop.ExecStmt.declSome (v := .i32 2#32) (c := 1)
              · rfl
              · rfl
          · exact hRet
        · rfl
      · simp [C2Prop.Val.toBitVec, is_primeSpec, hNotP]
    · refine ⟨.i32 1#32, ((((3 + 0 + 1) + (1 + 1)) + cost) + (1 + 1)), ?_, ?_⟩
      · apply C2Prop.Exec.call (env := [("n", .i32 n)])
        · rfl
        · apply C2Prop.ExecStmt.seqNormal (env1 := [("i", .i32 i'), ("n", .i32 n)])
          · apply C2Prop.ExecStmt.seqNormal (env1 := [("i", .i32 2#32), ("n", .i32 n)])
            · apply C2Prop.ExecStmt.seqNormal (env1 := [("n", .i32 n)])
              · exact hIfFalse
              · apply C2Prop.ExecStmt.declSome (v := .i32 2#32) (c := 1)
                · rfl
                · rfl
            · exact hNorm
          · apply C2Prop.ExecStmt.ret (v := .i32 1#32) (c := 1)
            rfl
        · rfl
      · simp [C2Prop.Val.toBitVec, is_primeSpec, hP]
