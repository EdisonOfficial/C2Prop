import C2Prop
import Spec
import Generated

private def loopCond : C2Prop.CExpr :=
  .lt (.var "i") (.var "n")

private def loopBody : C2Prop.CStmt :=
  .seq
    (.ite (.eq (.bitAnd (.var "i") (.litU32 1#32)) (.litU32 0#32))
      .cont
      .skip)
    (.assign "acc" (.add (.var "acc") (.var "i")))

private def loopStep : C2Prop.CStmt :=
  .assign "i" (.add (.var "i") (.litU32 1#32))

private theorem for_sum_odd (n : C2Prop.U32) (k : Nat) :
    ∀ (i acc : C2Prop.U32),
      i.toNat + k = n.toNat →
      acc.toNat = sumOddNat i.toNat % 4294967296 →
      ∃ acc' cost,
        C2Prop.ExecStmt [("i", .u32 i), ("acc", .u32 acc), ("n", .u32 n)]
          (.forLoop loopCond loopBody loopStep)
          (.normal [("i", .u32 n), ("acc", .u32 acc'), ("n", .u32 n)])
          cost ∧
        acc'.toNat = sumOddNat n.toNat % 4294967296 := by
  induction k with
  | zero =>
    intro i acc hi hacc
    have hieq : i = n := BitVec.eq_of_toNat_eq (by omega)
    subst hieq
    refine ⟨acc, 4, ?_, hacc⟩
    apply C2Prop.ExecStmt.forFalse (v := .i32 0#32) (c1 := 3)
    · simp [loopCond, C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, bind, Except.bind]
    · rfl
  | succ k ih =>
    intro i acc hi hacc
    have hltNat : i.toNat < n.toNat := by omega
    have hlt : i < n := hltNat
    let i1 : C2Prop.U32 := i + 1#32
    have hi1_nat : i1.toNat = i.toNat + 1 := by
      have h1 : i.toNat + 1 < 4294967296 := by have := n.isLt; omega
      simp [i1, BitVec.toNat_add, Nat.mod_eq_of_lt h1]
    have hStep :
        C2Prop.ExecStmt [("i", .u32 i), ("acc", .u32 acc), ("n", .u32 n)]
          loopStep
          (.normal [("i", .u32 i1), ("acc", .u32 acc), ("n", .u32 n)]) 4 := by
      apply C2Prop.ExecStmt.assign (v := .u32 i1) (c := 3)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.u32Add, i1, bind, Except.bind]
      · rfl
    have hAndEq : (i &&& 1#32).toNat = i.toNat % 2 := by
      rw [BitVec.toNat_and]
      change i.toNat &&& 1 = i.toNat % 2
      exact Nat.and_one_is_mod i.toNat
    by_cases hEven : i.toNat % 2 = 0
    · have hAnd0 : (i &&& 1#32) = 0#32 :=
        BitVec.eq_of_toNat_eq (by rw [hAndEq, hEven]; rfl)
      have hacc1 : acc.toNat = sumOddNat i1.toNat % 4294967296 := by
        rw [hi1_nat, sumOddNat]
        have hNotOdd : i.toNat % 2 ≠ 1 := by omega
        simp [hNotOdd, hacc]
      rcases ih i1 acc (by omega) hacc1 with ⟨acc', costRest, hRest, hPost⟩
      refine ⟨acc', 3 + (5 + 1 + 1) + 4 + costRest + 1, ?_, hPost⟩
      apply C2Prop.ExecStmt.forTrueContinued (vc := .i32 1#32)
        (env1 := [("i", .u32 i), ("acc", .u32 acc), ("n", .u32 n)])
        (env2 := [("i", .u32 i1), ("acc", .u32 acc), ("n", .u32 n)])
      · simp [loopCond, C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, hlt, bind, Except.bind]
      · rfl
      · apply C2Prop.ExecStmt.seqContinued
        apply C2Prop.ExecStmt.iteTrue (v := .i32 1#32) (c1 := 5) (c2 := 1)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, hAnd0, bind, Except.bind]
        · rfl
        · exact C2Prop.ExecStmt.cont
      · exact hStep
      · exact hRest
    · have hOdd : i.toNat % 2 = 1 := by omega
      have hAndNe : (i &&& 1#32) ≠ 0#32 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [hAndEq, hOdd] at this
        change 1 = 0 at this
        exact absurd this (by decide)
      let acc1 : C2Prop.U32 := acc + i
      have hacc1 : acc1.toNat = sumOddNat i1.toNat % 4294967296 := by
        rw [hi1_nat, sumOddNat]
        simp only [hOdd, ↓reduceIte]
        have : acc1.toNat = (acc.toNat + i.toNat) % 4294967296 := by
          simp [acc1, BitVec.toNat_add]
        rw [this, hacc]
        omega
      have hStepAcc :
          C2Prop.ExecStmt [("i", .u32 i), ("acc", .u32 acc1), ("n", .u32 n)]
            loopStep
            (.normal [("i", .u32 i1), ("acc", .u32 acc1), ("n", .u32 n)]) 4 := by
        apply C2Prop.ExecStmt.assign (v := .u32 i1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.u32Add, i1, bind, Except.bind]
        · rfl
      rcases ih i1 acc1 (by omega) hacc1 with ⟨acc', costRest, hRest, hPost⟩
      refine ⟨acc', 3 + ((5 + 0 + 1) + 4) + 4 + costRest + 1, ?_, hPost⟩
      apply C2Prop.ExecStmt.forTrueNormal (vc := .i32 1#32)
        (env1 := [("i", .u32 i), ("acc", .u32 acc1), ("n", .u32 n)])
        (env2 := [("i", .u32 i1), ("acc", .u32 acc1), ("n", .u32 n)])
      · simp [loopCond, C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, hlt, bind, Except.bind]
      · rfl
      · apply C2Prop.ExecStmt.seqNormal (env1 := [("i", .u32 i), ("acc", .u32 acc), ("n", .u32 n)])
        · apply C2Prop.ExecStmt.iteFalse (v := .i32 0#32) (c1 := 5) (c2 := 0)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, hAndNe, bind, Except.bind]
          · rfl
          · exact C2Prop.ExecStmt.skip
        · apply C2Prop.ExecStmt.assign (v := .u32 acc1) (c := 3)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.u32Add, acc1, bind, Except.bind]
          · rfl
      · exact hStepAcc
      · exact hRest

theorem verified : C2Prop.Generated.obligation := by
  intro n
  have h0 : (0#32 : C2Prop.U32).toNat = 0 := rfl
  rcases for_sum_odd n n.toNat 0#32 0#32 (by omega) rfl with ⟨acc', cost, hLoop, hPost⟩
  refine ⟨.u32 acc', (2 + (2 + cost)) + 2, ?_, ?_⟩
  · apply C2Prop.Exec.call (env := [("n", .u32 n)])
    · rfl
    · apply C2Prop.ExecStmt.seqNormal (env1 := [("i", .u32 n), ("acc", .u32 acc'), ("n", .u32 n)])
      · apply C2Prop.ExecStmt.seqNormal (env1 := [("acc", .u32 0#32), ("n", .u32 n)])
        · apply C2Prop.ExecStmt.declSome (v := .u32 0#32) (c := 1)
          · rfl
          · rfl
        · apply C2Prop.ExecStmt.seqNormal (env1 := [("i", .u32 0#32), ("acc", .u32 0#32), ("n", .u32 n)])
          · apply C2Prop.ExecStmt.declSome (v := .u32 0#32) (c := 1)
            · rfl
            · rfl
          · exact hLoop
      · apply C2Prop.ExecStmt.ret (v := .u32 acc') (c := 1)
        rfl
    · rfl
  · simp [C2Prop.Val.toBitVec, sum_oddSpec, hPost]
