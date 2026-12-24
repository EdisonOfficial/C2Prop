import C2Prop
import Spec
import Generated

private def gcdBody : C2Prop.CStmt :=
  .seq (.seq (.decl .u32 "t" (some (.mod (.var "a") (.var "b"))))
             (.assign "a" (.var "b")))
       (.assign "b" (.var "t"))

private def gcdLoop : C2Prop.CStmt :=
  .whileLoop (.ne (.var "b") (.litU32 (0 : BitVec 32))) gcdBody

private def noAB : C2Prop.Env → Prop
  | [] => True
  | (k, _) :: rest => k ≠ "a" ∧ k ≠ "b" ∧ noAB rest

private theorem lookup_a_append {extra : C2Prop.Env} (h : noAB extra) (a b : C2Prop.U32) :
    C2Prop.Env.lookup (extra ++ [("a", .u32 a), ("b", .u32 b)]) "a" = some (.u32 a) := by
  induction extra with
  | nil => simp [C2Prop.Env.lookup]
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      rcases h with ⟨hka, _, htl⟩
      simp [C2Prop.Env.lookup, hka, ih htl]

private theorem lookup_b_append {extra : C2Prop.Env} (h : noAB extra) (a b : C2Prop.U32) :
    C2Prop.Env.lookup (extra ++ [("a", .u32 a), ("b", .u32 b)]) "b" = some (.u32 b) := by
  induction extra with
  | nil => simp [C2Prop.Env.lookup]
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      rcases h with ⟨_, hkb, htl⟩
      simp [C2Prop.Env.lookup, hkb, ih htl]

private theorem update_a_append {extra : C2Prop.Env} (h : noAB extra) (a b a' : C2Prop.U32) :
    C2Prop.Env.update (extra ++ [("a", .u32 a), ("b", .u32 b)]) "a" (.u32 a') =
      .ok (extra ++ [("a", .u32 a'), ("b", .u32 b)]) := by
  induction extra with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      rcases h with ⟨hka, _, htl⟩
      simp [C2Prop.Env.update, hka, ih htl, bind, Except.bind]

private theorem update_b_append {extra : C2Prop.Env} (h : noAB extra) (a b b' : C2Prop.U32) :
    C2Prop.Env.update (extra ++ [("a", .u32 a), ("b", .u32 b)]) "b" (.u32 b') =
      .ok (extra ++ [("a", .u32 a), ("b", .u32 b')]) := by
  induction extra with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      rcases h with ⟨_, hkb, htl⟩
      simp [C2Prop.Env.update, hkb, ih htl, bind, Except.bind]

private theorem gcdLoop_correct (n : Nat) (extra : C2Prop.Env) (hNo : noAB extra)
    (a b : C2Prop.U32) (hBound : b.toNat ≤ n) :
    ∃ (extra' : C2Prop.Env) (out : C2Prop.U32) (cost : Nat),
      noAB extra' ∧
      C2Prop.ExecStmt (extra ++ [("a", .u32 a), ("b", .u32 b)]) gcdLoop
        (.normal (extra' ++ [("a", .u32 out), ("b", .u32 (0 : BitVec 32))])) cost ∧
      out.toNat = Nat.gcd a.toNat b.toNat := by
  induction n generalizing extra a b with
  | zero =>
      have hb0 : b = (0 : BitVec 32) := by
        apply BitVec.eq_of_toNat_eq
        have h0 : (0 : BitVec 32).toNat = 0 := rfl
        omega
      subst hb0
      refine ⟨extra, a, 4, hNo, ?_, by simp⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
      · simp [C2Prop.evalExpr, lookup_b_append hNo, C2Prop.evalCmpOp,
              C2Prop.boolToI32, bind, Except.bind]
      · decide
  | succ n ih =>
      by_cases hb0 : b = (0 : BitVec 32)
      · subst hb0
        refine ⟨extra, a, 4, hNo, ?_, by simp⟩
        apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
        · simp [C2Prop.evalExpr, lookup_b_append hNo, C2Prop.evalCmpOp,
                C2Prop.boolToI32, bind, Except.bind]
        · decide
      · have hbPos : 0 < b.toNat := by
          apply Nat.pos_of_ne_zero
          intro hz
          exact hb0 (BitVec.eq_of_toNat_eq hz)
        let t : C2Prop.U32 := a % b
        have htNat : t.toNat = a.toNat % b.toNat := BitVec.toNat_umod (x := a) (y := b)
        have htLt : t.toNat < b.toNat := by rw [htNat]; exact Nat.mod_lt a.toNat hbPos
        have hbNe0 : ¬ (b = (0#32 : BitVec 32)) := hb0
        let extra1 : C2Prop.Env := ("t", .u32 t) :: extra
        have hNo1 : noAB extra1 := ⟨by decide, by decide, hNo⟩
        have hStep1 : C2Prop.ExecStmt (extra ++ [("a", .u32 a), ("b", .u32 b)])
            (.decl .u32 "t" (some (.mod (.var "a") (.var "b"))))
            (.normal (extra1 ++ [("a", .u32 a), ("b", .u32 b)])) 4 := by
          apply C2Prop.ExecStmt.declSome (v := .u32 t) (c := 3)
          · simp [C2Prop.evalExpr, lookup_a_append hNo, lookup_b_append hNo,
                  C2Prop.evalBinOp, C2Prop.u32ModChecked, hbNe0, t, bind, Except.bind]
          · rfl
        have hStep2 : C2Prop.ExecStmt (extra1 ++ [("a", .u32 a), ("b", .u32 b)])
            (.assign "a" (.var "b"))
            (.normal (extra1 ++ [("a", .u32 b), ("b", .u32 b)])) 2 := by
          apply C2Prop.ExecStmt.assign (v := .u32 b) (c := 1)
          · simp [C2Prop.evalExpr, lookup_b_append hNo1]
          · exact update_a_append hNo1 a b b
        have hStep3 : C2Prop.ExecStmt (extra1 ++ [("a", .u32 b), ("b", .u32 b)])
            (.assign "b" (.var "t"))
            (.normal (extra1 ++ [("a", .u32 b), ("b", .u32 t)])) 2 := by
          apply C2Prop.ExecStmt.assign (v := .u32 t) (c := 1)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, extra1]
          · exact update_b_append hNo1 b b t
        obtain ⟨extra', out, costRest, hNo', hRest, hPost⟩ := ih extra1 hNo1 b t (by omega)
        refine ⟨extra', out, 3 + 8 + costRest + 1, hNo', ?_, ?_⟩
        · apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 8)
          · simp [C2Prop.evalExpr, lookup_b_append hNo, C2Prop.evalCmpOp,
                  C2Prop.boolToI32, hbNe0, bind, Except.bind]
          · decide
          · exact C2Prop.ExecStmt.seqNormal (C2Prop.ExecStmt.seqNormal hStep1 hStep2) hStep3
          · exact hRest
        · rw [hPost, htNat, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

theorem verified : C2Prop.Generated.obligation := by
  intro a b
  obtain ⟨extra', out, cLoop, hNo', hLoop, hPost⟩ :=
    gcdLoop_correct b.toNat [] trivial a b (Nat.le_refl _)
  refine ⟨.u32 out, cLoop + 2, ?_, hPost⟩
  apply C2Prop.Exec.call (env := [("a", .u32 a), ("b", .u32 b)])
  · rfl
  · refine C2Prop.ExecStmt.seqNormal hLoop ?_
    apply C2Prop.ExecStmt.ret
    simp [C2Prop.evalExpr, lookup_a_append hNo']
  · rfl
