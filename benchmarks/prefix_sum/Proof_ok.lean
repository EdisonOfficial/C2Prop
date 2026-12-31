import C2Prop
import Spec
import Generated

private def psBody : C2Prop.CStmt :=
  .seq (.seq (.assign "acc" (.add (.var "acc") (.index "a" (.var "i"))))
             (.arrayAssign "out" (.var "i") (.var "acc")))
       (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))

private def psLoop : C2Prop.CStmt :=
  .whileLoop (.lt (.var "i") (.var "n")) psBody

private theorem psLoop_correct (a : List C2Prop.I32) (n : C2Prop.I32)
    (hNLo : 0 ≤ n.toInt) (hN1000 : n.toInt ≤ 1000)
    (hNLeA : n.toInt ≤ a.length)
    (hBound : ∀ (idx : Nat) (h : idx < a.length), -1000 ≤ a[idx].toInt ∧ a[idx].toInt ≤ 1000)
    (k : Nat) (i acc : C2Prop.I32) (out : List C2Prop.I32)
    (hiLo : 0 ≤ i.toInt)
    (hOutLen : n.toInt ≤ out.length)
    (hAccLo : -(i.toInt * 1000) ≤ acc.toInt)
    (hAccHi : acc.toInt ≤ i.toInt * 1000)
    (hk : i.toNat + k = n.toNat)
    (hAcc : acc.toInt = prefixTotal a i.toNat)
    (hPrefix : prefixValues a out i.toNat) :
    ∃ (acc' : C2Prop.I32) (out' : List C2Prop.I32) (cost : Nat),
      out'.length = out.length ∧
      prefixValues a out' n.toNat ∧
      out'.drop n.toNat = out.drop n.toNat ∧
      C2Prop.ExecStmt
        [("acc", .i32 acc), ("i", .i32 i), ("a", .arrI32 a), ("out", .arrI32 out), ("n", .i32 n)]
        psLoop
        (.normal [("acc", .i32 acc'), ("i", .i32 n), ("a", .arrI32 a), ("out", .arrI32 out'), ("n", .i32 n)]) cost := by
  induction k generalizing i acc out with
  | zero =>
      have hin : i = n := BitVec.eq_of_toNat_eq (by omega)
      subst hin
      refine ⟨acc, out, 4, rfl, hPrefix, rfl, ?_⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
              C2Prop.boolToI32, bind, Except.bind]
      · decide
  | succ k ih =>
      have hNtoNat : n.toInt = (n.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond n; have := n.isLt; omega
      have hItoNat : i.toInt = (i.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond i; have := i.isLt; omega
      have hiIntLtN : i.toInt < n.toInt := by omega
      have hiLtA : i.toInt.toNat < a.length := by
        have : i.toInt.toNat = i.toNat := by omega
        omega
      have hiLtO : i.toInt.toNat < out.length := by
        have : i.toInt.toNat = i.toNat := by omega
        omega
      have hElemB := hBound i.toInt.toNat hiLtA
      have hAcc1Lo : -2147483648 ≤ acc.toInt + a[i.toInt.toNat].toInt := by omega
      have hAcc1Hi : acc.toInt + a[i.toInt.toNat].toInt ≤ 2147483647 := by omega
      have hAcc1Range : C2Prop.inI32Range (acc.toInt + a[i.toInt.toNat].toInt) = true :=
        C2Prop.inI32Range_of_bounds hAcc1Lo hAcc1Hi
      let acc1 : C2Prop.I32 := BitVec.ofInt 32 (acc.toInt + a[i.toInt.toNat].toInt)
      have hacc1Int : acc1.toInt = acc.toInt + a[i.toInt.toNat].toInt :=
        C2Prop.bitVec_ofInt_toInt hAcc1Lo hAcc1Hi
      have hI1Lo : -2147483648 ≤ i.toInt + 1 := by omega
      have hI1Hi : i.toInt + 1 ≤ 2147483647 := by omega
      have hI1Range : C2Prop.inI32Range (i.toInt + 1) = true :=
        C2Prop.inI32Range_of_bounds hI1Lo hI1Hi
      let i1 : C2Prop.I32 := BitVec.ofInt 32 (i.toInt + 1)
      have hi1Int : i1.toInt = i.toInt + 1 := C2Prop.bitVec_ofInt_toInt hI1Lo hI1Hi
      have hi1Nat : i1.toNat = i.toNat + 1 := by
        have := BitVec.toInt_eq_toNat_cond i1; have := i1.isLt; omega
      let out1 : List C2Prop.I32 := out.set i.toInt.toNat acc1
      have hOut1Len : out1.length = out.length := List.length_set
      have hGetA : C2Prop.arrayGetChecked (.arrI32 a) (.i32 i) = .ok (.i32 a[i.toInt.toNat]) := by
        simp [C2Prop.arrayGetChecked, hiLo, hiLtA]
      have hSetO : C2Prop.arraySetChecked (.arrI32 out) (.i32 i) (.i32 acc1) = .ok (.arrI32 out1) := by
        simp [C2Prop.arraySetChecked, hiLo, hiLtO, out1]
      have hS1 : C2Prop.ExecStmt
          [("acc", .i32 acc), ("i", .i32 i), ("a", .arrI32 a), ("out", .arrI32 out), ("n", .i32 n)]
          (.assign "acc" (.add (.var "acc") (.index "a" (.var "i"))))
          (.normal [("acc", .i32 acc1), ("i", .i32 i), ("a", .arrI32 a), ("out", .arrI32 out), ("n", .i32 n)]) 6 := by
        apply C2Prop.ExecStmt.assign (v := .i32 acc1) (c := 5)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hGetA, C2Prop.evalBinOp,
                C2Prop.i32AddChecked, hAcc1Range, acc1, bind, Except.bind]
        · rfl
      have hS2 : C2Prop.ExecStmt
          [("acc", .i32 acc1), ("i", .i32 i), ("a", .arrI32 a), ("out", .arrI32 out), ("n", .i32 n)]
          (.arrayAssign "out" (.var "i") (.var "acc"))
          (.normal [("acc", .i32 acc1), ("i", .i32 i), ("a", .arrI32 a), ("out", .arrI32 out1), ("n", .i32 n)]) 4 := by
        apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 out) (arrVal' := .arrI32 out1)
          (idxVal := .i32 i) (rhsVal := .i32 acc1) (ci := 1) (cr := 1)
        · simp [C2Prop.Env.lookup]
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup]
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup]
        · exact hSetO
        · rfl
      have hS3 : C2Prop.ExecStmt
          [("acc", .i32 acc1), ("i", .i32 i), ("a", .arrI32 a), ("out", .arrI32 out1), ("n", .i32 n)]
          (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))
          (.normal [("acc", .i32 acc1), ("i", .i32 i1), ("a", .arrI32 a), ("out", .arrI32 out1), ("n", .i32 n)]) 4 := by
        have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
        apply C2Prop.ExecStmt.assign (v := .i32 i1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp,
                C2Prop.i32AddChecked, h1, hI1Range, i1, bind, Except.bind]
        · rfl
      have hiEq : i.toInt.toNat = i.toNat := by omega
      have hAcc1 : acc1.toInt = prefixTotal a i1.toNat := by
        rw [hi1Nat, hacc1Int, hAcc]
        unfold prefixTotal
        rw [List.take_succ_eq_append_getElem (show i.toNat < a.length by omega)]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_singleton, hiEq]
      have hPrefix1 : prefixValues a out1 i1.toNat := by
        intro j hj hlt
        by_cases h : i.toInt.toNat = j
        · subst j
          rw [show out1[i.toInt.toNat] = acc1 from List.getElem_set_self hj]
          rw [hAcc1, hi1Nat, hiEq]
        · have hj' : j < out.length := by omega
          rw [show out1[j] = out[j] from List.getElem_set_ne h _]
          exact hPrefix j hj' (by omega)
      obtain ⟨acc', out', cRest, hLen', hValues, hTail, hRest⟩ :=
        ih i1 acc1 out1 (by omega) (by omega) (by omega) (by omega) (by omega) hAcc1 hPrefix1
      refine ⟨acc', out', 3 + ((6 + 4) + 4) + cRest + 1, by omega,
        hValues, hTail.trans (List.drop_set_of_lt (by omega)), ?_⟩
      apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 14)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
              C2Prop.boolToI32, hiIntLtN, bind, Except.bind]
      · decide
      · exact C2Prop.ExecStmt.seqNormal (C2Prop.ExecStmt.seqNormal hS1 hS2) hS3
      · exact hRest

theorem verified : C2Prop.Generated.obligation := by
  intro a out n hPre
  rcases hPre with ⟨hNLo, hN1000, hNLeA, hNLeO, hBound⟩
  have hD1 : C2Prop.ExecStmt [("a", .arrI32 a), ("out", .arrI32 out), ("n", .i32 n)]
      (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 0))))
      (.normal [("i", .i32 (BitVec.ofInt 32 0)), ("a", .arrI32 a), ("out", .arrI32 out), ("n", .i32 n)]) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr]
    · rfl
  have hD2 : C2Prop.ExecStmt
      [("i", .i32 (BitVec.ofInt 32 0)), ("a", .arrI32 a), ("out", .arrI32 out), ("n", .i32 n)]
      (.decl .i32 "acc" (some (.litI32 (BitVec.ofInt 32 0))))
      (.normal [("acc", .i32 (BitVec.ofInt 32 0)), ("i", .i32 (BitVec.ofInt 32 0)),
                ("a", .arrI32 a), ("out", .arrI32 out), ("n", .i32 n)]) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr]
    · rfl
  obtain ⟨acc', out', cLoop, hOutLen', hValues, hTail, hLoop⟩ :=
    psLoop_correct a n hNLo hN1000 hNLeA hBound n.toNat
      (BitVec.ofInt 32 0) (BitVec.ofInt 32 0) out
      (by decide) hNLeO (by decide) (by decide) (by simp)
      (by simp [prefixTotal]) (by intro j _ h; exact False.elim (Nat.not_lt_zero j h))
  refine ⟨[("acc", .i32 acc'), ("i", .i32 n), ("a", .arrI32 a), ("out", .arrI32 out'), ("n", .i32 n)],
          (2 + 2) + cLoop, ?_, ?_⟩
  · apply C2Prop.ExecVoid.normalEnd rfl rfl
    exact C2Prop.ExecStmt.seqNormal (C2Prop.ExecStmt.seqNormal hD1 hD2) hLoop
  · simp [prefix_sumSpec, C2Prop.Env.lookup, hOutLen', hNLeO, hValues, hTail]
