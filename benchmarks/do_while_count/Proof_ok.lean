import C2Prop
import Spec
import Generated

private def loopBody : C2Prop.CStmt :=
  .seq (.assign "n" (.div (.var "n") (.litU32 2#32)))
       (.assign "cnt" (.add (.var "cnt") (.litU32 1#32)))

private def loopCond : C2Prop.CExpr :=
  .gt (.var "n") (.litU32 0#32)

private theorem bitLenSpec_le (m : Nat) : bitLenSpec m ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    cases m with
    | zero => simp [bitLenSpec]
    | succ r =>
      unfold bitLenSpec
      split
      · omega
      · have := ihm ((r + 1) / 2) (by omega)
        omega

private theorem doWhile_step (k : Nat) :
    ∀ (n cnt : C2Prop.U32), n.toNat ≤ k →
      ∃ cnt' cost,
        C2Prop.ExecStmt [("cnt", .u32 cnt), ("n", .u32 n)]
          (.doWhile loopBody loopCond)
          (.normal [("cnt", .u32 cnt'), ("n", .u32 0#32)])
          cost ∧
        cnt'.toNat = (cnt.toNat + count_down_doSpec n) % 4294967296 := by
  induction k with
  | zero =>
    intro n cnt hn
    have h0 : (0#32 : C2Prop.U32).toNat = 0 := rfl
    have hn0 : n = 0#32 := BitVec.eq_of_toNat_eq (by omega)
    subst hn0
    let cnt1 : C2Prop.U32 := cnt + 1#32
    have hcnt1 : cnt1.toNat = (cnt.toNat + 1) % 4294967296 := by
      simp [cnt1, BitVec.toNat_add]
    refine ⟨cnt1, (4 + 4) + 3 + 1, ?_, ?_⟩
    · apply C2Prop.ExecStmt.doWhileNormalFalse (vc := .i32 0#32) (c1 := 4 + 4) (c2 := 3)
        (env1 := [("cnt", .u32 cnt1), ("n", .u32 0#32)])
      · apply C2Prop.ExecStmt.seqNormal (env1 := [("cnt", .u32 cnt), ("n", .u32 0#32)])
        · apply C2Prop.ExecStmt.assign (v := .u32 0#32) (c := 3)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.u32DivChecked, bind, Except.bind]
          · rfl
        · apply C2Prop.ExecStmt.assign (v := .u32 cnt1) (c := 3)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.u32Add, cnt1, bind, Except.bind]
          · rfl
      · simp [loopCond, C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, bind, Except.bind]
      · rfl
    · simp [count_down_doSpec, hcnt1]
  | succ k ih =>
    intro n cnt hn
    let n1 : C2Prop.U32 := n / 2#32
    let cnt1 : C2Prop.U32 := cnt + 1#32
    have hn1_nat : n1.toNat = n.toNat / 2 := by
      simp [n1, BitVec.toNat_udiv]
    have hStepBody :
        C2Prop.ExecStmt [("cnt", .u32 cnt), ("n", .u32 n)] loopBody
          (.normal [("cnt", .u32 cnt1), ("n", .u32 n1)]) (4 + 4) := by
      apply C2Prop.ExecStmt.seqNormal (env1 := [("cnt", .u32 cnt), ("n", .u32 n1)])
      · apply C2Prop.ExecStmt.assign (v := .u32 n1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.u32DivChecked, n1, bind, Except.bind]
        · rfl
      · apply C2Prop.ExecStmt.assign (v := .u32 cnt1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.u32Add, cnt1, bind, Except.bind]
        · rfl
    by_cases hZero : n1.toNat = 0
    · have h0 : (0#32 : C2Prop.U32).toNat = 0 := rfl
      have hn1_eq : n1 = 0#32 := BitVec.eq_of_toNat_eq (by omega)
      refine ⟨cnt1, (4 + 4) + 3 + 1, ?_, ?_⟩
      · apply C2Prop.ExecStmt.doWhileNormalFalse (vc := .i32 0#32) (c1 := 4 + 4) (c2 := 3)
          (env1 := [("cnt", .u32 cnt1), ("n", .u32 0#32)])
        · rw [← hn1_eq]; exact hStepBody
        · simp [loopCond, C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, bind, Except.bind]
        · rfl
      · have hSpec : count_down_doSpec n = 1 := by
          unfold count_down_doSpec
          by_cases h : n.toNat = 0
          · simp [h]
          · simp [h]
            cases hEq : n.toNat with
            | zero => contradiction
            | succ m =>
              unfold bitLenSpec
              simp [← hEq, ← hn1_nat, hZero]
        rw [hSpec]
        simp [cnt1, BitVec.toNat_add]
    · have hGt : (0#32 : C2Prop.U32) < n1 := by
        show (0#32 : C2Prop.U32).toNat < n1.toNat
        have : (0#32 : C2Prop.U32).toNat = 0 := rfl
        omega
      have hn1_le : n1.toNat ≤ k := by omega
      rcases ih n1 cnt1 hn1_le with ⟨cnt', costRest, hRest, hPost⟩
      refine ⟨cnt', (4 + 4) + 3 + costRest + 1, ?_, ?_⟩
      · apply C2Prop.ExecStmt.doWhileNormalTrue (vc := .i32 1#32)
          (env1 := [("cnt", .u32 cnt1), ("n", .u32 n1)])
        · exact hStepBody
        · simp [loopCond, C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, hGt, bind, Except.bind]
        · rfl
        · exact hRest
      · have hSpec : count_down_doSpec n = 1 + count_down_doSpec n1 := by
          have hnNe : n.toNat ≠ 0 := by omega
          have hn1Ne : n1.toNat ≠ 0 := hZero
          unfold count_down_doSpec
          simp only [hnNe, hn1Ne, ↓reduceIte]
          cases hEq : n.toNat with
          | zero => contradiction
          | succ m =>
            rw [bitLenSpec]
            have : (m + 1) / 2 = n1.toNat := by rw [← hEq, hn1_nat]
            simp [this, hn1Ne]
        rw [hPost, hSpec]
        have hc1 : cnt1.toNat = (cnt.toNat + 1) % 4294967296 := by
          simp [cnt1, BitVec.toNat_add]
        rw [hc1]
        omega

theorem verified : C2Prop.Generated.obligation := by
  intro n
  rcases doWhile_step n.toNat n 0#32 (Nat.le_refl _) with ⟨cnt', cost, hLoop, hPost⟩
  refine ⟨.u32 cnt', (2 + cost) + 2, ?_, ?_⟩
  · apply C2Prop.Exec.call (env := [("n", .u32 n)])
    · rfl
    · apply C2Prop.ExecStmt.seqNormal (env1 := [("cnt", .u32 cnt'), ("n", .u32 0#32)])
      · apply C2Prop.ExecStmt.seqNormal (env1 := [("cnt", .u32 0#32), ("n", .u32 n)])
        · apply C2Prop.ExecStmt.declSome (v := .u32 0#32) (c := 1)
          · rfl
          · rfl
        · exact hLoop
      · apply C2Prop.ExecStmt.ret (v := .u32 cnt') (c := 1)
        rfl
    · rfl
  · have hBound : count_down_doSpec n < 4294967296 := by
      unfold count_down_doSpec
      split
      · decide
      · have hlt := n.isLt
        have := bitLenSpec_le n.toNat
        omega
    simp only [C2Prop.Val.toBitVec]
    rw [hPost]
    simp only [show (0#32 : C2Prop.U32).toNat = 0 from rfl, Nat.zero_add]
    exact Nat.mod_eq_of_lt hBound
