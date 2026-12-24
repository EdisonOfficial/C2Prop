import C2Prop
import Spec
import Generated

private def sumBody : C2Prop.CStmt :=
  .seq (.assign "i" (.add (.var "i") (.litU32 (1 : BitVec 32))))
       (.assign "acc" (.add (.var "acc") (.var "i")))

private def sumLoop : C2Prop.CStmt :=
  .whileLoop (.lt (.var "i") (.var "n")) sumBody

private theorem tri_step (k : Nat) :
    k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
  have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
    rw [Nat.mul_add, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem sumLoop_correct (n : C2Prop.U32) (k : Nat) (i acc : C2Prop.U32)
    (hi : i.toNat + k = n.toNat)
    (hacc : acc.toNat = (i.toNat * (i.toNat + 1) / 2) % 4294967296) :
    ∃ (acc' : C2Prop.U32) (cost : Nat),
      C2Prop.ExecStmt [("i", .u32 i), ("acc", .u32 acc), ("n", .u32 n)] sumLoop
        (.normal [("i", .u32 n), ("acc", .u32 acc'), ("n", .u32 n)]) cost ∧
      acc'.toNat = (n.toNat * (n.toNat + 1) / 2) % 4294967296 := by
  induction k generalizing i acc with
  | zero =>
      have hin : i = n := BitVec.eq_of_toNat_eq (by omega)
      subst hin
      refine ⟨acc, 4, ?_, hacc⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
              C2Prop.boolToI32, bind, Except.bind]
      · decide
  | succ k ih =>
      have hltNat : i.toNat < n.toNat := by omega
      have hlt : i < n := BitVec.lt_def.mpr hltNat
      let i1 : C2Prop.U32 := i + (1 : BitVec 32)
      let acc1 : C2Prop.U32 := acc + i1
      have hi1_nat : i1.toNat = i.toNat + 1 := by
        simp only [i1, BitVec.toNat_add]
        have := n.isLt
        have : (1 : BitVec 32).toNat = 1 := rfl
        rw [this]
        exact Nat.mod_eq_of_lt (by omega)
      have hacc1_nat : acc1.toNat = (i1.toNat * (i1.toNat + 1) / 2) % 4294967296 := by
        simp only [acc1, BitVec.toNat_add]
        rw [hacc, hi1_nat, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, tri_step]
      have hStep1 : C2Prop.ExecStmt [("i", .u32 i), ("acc", .u32 acc), ("n", .u32 n)]
          (.assign "i" (.add (.var "i") (.litU32 (1 : BitVec 32))))
          (.normal [("i", .u32 i1), ("acc", .u32 acc), ("n", .u32 n)]) 4 := by
        apply C2Prop.ExecStmt.assign (v := .u32 i1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp,
                C2Prop.u32Add, i1, bind, Except.bind]
        · rfl
      have hStep2 : C2Prop.ExecStmt [("i", .u32 i1), ("acc", .u32 acc), ("n", .u32 n)]
          (.assign "acc" (.add (.var "acc") (.var "i")))
          (.normal [("i", .u32 i1), ("acc", .u32 acc1), ("n", .u32 n)]) 4 := by
        apply C2Prop.ExecStmt.assign (v := .u32 acc1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp,
                C2Prop.u32Add, acc1, bind, Except.bind]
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
  intro n
  obtain ⟨acc', cLoop, hLoop, hPost⟩ :=
    sumLoop_correct n n.toNat (0 : BitVec 32) (0 : BitVec 32) (by simp) (by simp)
  have hD1 : C2Prop.ExecStmt [("n", .u32 n)]
      (.decl .u32 "acc" (some (.litU32 (0 : BitVec 32))))
      (.normal [("acc", .u32 (0 : BitVec 32)), ("n", .u32 n)]) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr]
    · rfl
  have hD2 : C2Prop.ExecStmt [("acc", .u32 (0 : BitVec 32)), ("n", .u32 n)]
      (.decl .u32 "i" (some (.litU32 (0 : BitVec 32))))
      (.normal [("i", .u32 (0 : BitVec 32)), ("acc", .u32 (0 : BitVec 32)), ("n", .u32 n)]) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr]
    · rfl
  have hRet : C2Prop.ExecStmt [("i", .u32 n), ("acc", .u32 acc'), ("n", .u32 n)]
      (.ret (.var "acc")) (.returned (.u32 acc')) 2 := by
    apply C2Prop.ExecStmt.ret
    simp [C2Prop.evalExpr, C2Prop.Env.lookup]
  refine ⟨.u32 acc', ((2 + 2) + cLoop) + 2, ?_, hPost⟩
  apply C2Prop.Exec.call (env := [("n", .u32 n)])
  · rfl
  · exact C2Prop.ExecStmt.seqNormal
      (C2Prop.ExecStmt.seqNormal (C2Prop.ExecStmt.seqNormal hD1 hD2) hLoop) hRet
  · rfl
