import C2Prop
import Spec
import Generated

private def mulBody : C2Prop.CStmt :=
  .seq (.assign "acc" (.add (.var "acc") (.var "a")))
       (.assign "i" (.add (.var "i") (.litU32 (1 : BitVec 32))))

private def mulLoop : C2Prop.CStmt :=
  .whileLoop (.lt (.var "i") (.var "b")) mulBody

private theorem mulLoop_correct (a b : C2Prop.U32) (k : Nat) (i acc : C2Prop.U32)
    (hi : i.toNat + k = b.toNat)
    (hacc : acc.toNat = (a.toNat * i.toNat) % 4294967296) :
    ∃ (acc' : C2Prop.U32) (cost : Nat),
      C2Prop.ExecStmt [("i", .u32 i), ("acc", .u32 acc), ("a", .u32 a), ("b", .u32 b)] mulLoop
        (.normal [("i", .u32 b), ("acc", .u32 acc'), ("a", .u32 a), ("b", .u32 b)]) cost ∧
      acc'.toNat = (a.toNat * b.toNat) % 4294967296 := by
  induction k generalizing i acc with
  | zero =>
      have hib : i = b := BitVec.eq_of_toNat_eq (by omega)
      subst hib
      refine ⟨acc, 4, ?_, hacc⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
              C2Prop.boolToI32, bind, Except.bind]
      · decide
  | succ k ih =>
      have hltNat : i.toNat < b.toNat := by omega
      have hlt : i < b := BitVec.lt_def.mpr hltNat
      let acc1 : C2Prop.U32 := acc + a
      let i1 : C2Prop.U32 := i + (1 : BitVec 32)
      have hi1_nat : i1.toNat = i.toNat + 1 := by
        simp only [i1, BitVec.toNat_add]
        have := b.isLt
        have : (1 : BitVec 32).toNat = 1 := rfl
        rw [this]
        exact Nat.mod_eq_of_lt (by omega)
      have hacc1_nat : acc1.toNat = (a.toNat * i1.toNat) % 4294967296 := by
        simp only [acc1, BitVec.toNat_add]
        rw [hacc, hi1_nat, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_succ]
      have hStep1 : C2Prop.ExecStmt [("i", .u32 i), ("acc", .u32 acc), ("a", .u32 a), ("b", .u32 b)]
          (.assign "acc" (.add (.var "acc") (.var "a")))
          (.normal [("i", .u32 i), ("acc", .u32 acc1), ("a", .u32 a), ("b", .u32 b)]) 4 := by
        apply C2Prop.ExecStmt.assign (v := .u32 acc1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp,
                C2Prop.u32Add, acc1, bind, Except.bind]
        · rfl
      have hStep2 : C2Prop.ExecStmt [("i", .u32 i), ("acc", .u32 acc1), ("a", .u32 a), ("b", .u32 b)]
          (.assign "i" (.add (.var "i") (.litU32 (1 : BitVec 32))))
          (.normal [("i", .u32 i1), ("acc", .u32 acc1), ("a", .u32 a), ("b", .u32 b)]) 4 := by
        apply C2Prop.ExecStmt.assign (v := .u32 i1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp,
                C2Prop.u32Add, i1, bind, Except.bind]
        · rfl
      obtain ⟨acc', costRest, hRest, hPost⟩ := ih i1 acc1 (by omega) hacc1_nat
      refine ⟨acc', 3 + 8 + costRest + 1, ?_, hPost⟩
      apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 8)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
              C2Prop.boolToI32, hlt, bind, Except.bind]
      · decide
      · exact C2Prop.ExecStmt.seqNormal hStep1 hStep2
      · exact hRest

theorem verified : C2Prop.Generated.obligation := by
  intro a b
  obtain ⟨acc', cLoop, hLoop, hPost⟩ :=
    mulLoop_correct a b b.toNat (0 : BitVec 32) (0 : BitVec 32) (by simp) (by simp)
  have hD1 : C2Prop.ExecStmt [("a", .u32 a), ("b", .u32 b)]
      (.decl .u32 "acc" (some (.litU32 (0 : BitVec 32))))
      (.normal [("acc", .u32 (0 : BitVec 32)), ("a", .u32 a), ("b", .u32 b)]) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr]
    · rfl
  have hD2 : C2Prop.ExecStmt [("acc", .u32 (0 : BitVec 32)), ("a", .u32 a), ("b", .u32 b)]
      (.decl .u32 "i" (some (.litU32 (0 : BitVec 32))))
      (.normal [("i", .u32 (0 : BitVec 32)), ("acc", .u32 (0 : BitVec 32)), ("a", .u32 a), ("b", .u32 b)]) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr]
    · rfl
  have hRet : C2Prop.ExecStmt [("i", .u32 b), ("acc", .u32 acc'), ("a", .u32 a), ("b", .u32 b)]
      (.ret (.var "acc")) (.returned (.u32 acc')) 2 := by
    apply C2Prop.ExecStmt.ret
    simp [C2Prop.evalExpr, C2Prop.Env.lookup]
  refine ⟨.u32 acc', ((2 + 2) + cLoop) + 2, ?_, hPost⟩
  apply C2Prop.Exec.call (env := [("a", .u32 a), ("b", .u32 b)])
  · rfl
  · exact C2Prop.ExecStmt.seqNormal
      (C2Prop.ExecStmt.seqNormal (C2Prop.ExecStmt.seqNormal hD1 hD2) hLoop) hRet
  · rfl
