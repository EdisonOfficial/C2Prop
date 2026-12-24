import C2Prop
import Spec
import Generated

private def powCond : C2Prop.CExpr :=
  .gt (.var "exp") (.litU32 0#32)

private def powBody : C2Prop.CStmt :=
  .seq
    (.seq
      (.ite (.ne (.bitAnd (.var "exp") (.litU32 1#32)) (.litU32 0#32))
        (.assign "res" (.mod (.mul (.var "res") (.var "b")) (.var "mod")))
        .skip)
      (.assign "b" (.mod (.mul (.var "b") (.var "b")) (.var "mod"))))
    (.assign "exp" (.shr (.var "exp") (.litU32 1#32)))

private theorem pow_loop (base mod : C2Prop.U32) (target : Nat)
    (hModPos : 0 < mod.toNat) (hModMax : mod.toNat ≤ 65535) :
    ∀ (k : Nat) (exp res b : C2Prop.U32),
      exp.toNat ≤ k →
      res.toNat < mod.toNat →
      b.toNat < mod.toNat →
      (res.toNat * (b.toNat ^ exp.toNat)) % mod.toNat = target →
      ∃ (res' b' : C2Prop.U32) (cost : Nat),
        C2Prop.ExecStmt
          [("b", .u32 b), ("res", .u32 res), ("base", .u32 base), ("exp", .u32 exp), ("mod", .u32 mod)]
          (.whileLoop powCond powBody)
          (.normal [("b", .u32 b'), ("res", .u32 res'), ("base", .u32 base), ("exp", .u32 0#32), ("mod", .u32 mod)])
          cost ∧
        res'.toNat = target := by
  intro k
  induction k with
  | zero =>
    intro exp res b hexp hres _ hinv
    have h0 : (0#32 : C2Prop.U32).toNat = 0 := rfl
    have hexp0 : exp = 0#32 := BitVec.eq_of_toNat_eq (by omega)
    subst hexp0
    refine ⟨res, b, 4, ?_, ?_⟩
    · apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 3)
      · simp [powCond, C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, bind, Except.bind]
      · rfl
    · have : res.toNat % mod.toNat = res.toNat := Nat.mod_eq_of_lt hres
      simpa [this] using hinv
  | succ k ih =>
    intro exp res b hexp hres hb hinv
    by_cases hZero : exp = 0#32
    · subst hZero
      refine ⟨res, b, 4, ?_, ?_⟩
      · apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 3)
        · simp [powCond, C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, bind, Except.bind]
        · rfl
      · have : res.toNat % mod.toNat = res.toNat := Nat.mod_eq_of_lt hres
        simpa [this] using hinv
    · have hExpPos : 0 < exp.toNat := by
        have : exp.toNat ≠ 0 := by intro h; exact hZero (BitVec.eq_of_toNat_eq h)
        omega
      have hGt : (0#32 : C2Prop.U32) < exp := by
        show (0#32 : C2Prop.U32).toNat < exp.toNat
        change 0 < exp.toNat; exact hExpPos
      have hModNe : mod ≠ 0#32 := by
        intro h; have := congrArg BitVec.toNat h; change mod.toNat = 0 at this; omega
      let res1 : C2Prop.U32 := if (exp &&& 1#32) ≠ 0#32 then (res * b) % mod else res
      let b1 : C2Prop.U32 := (b * b) % mod
      let exp1 : C2Prop.U32 := exp >>> 1#32
      have hShiftOk : C2Prop.u32ShrChecked exp 1#32 = .ok (.u32 exp1) := by
        simp [C2Prop.u32ShrChecked, exp1]
      have hExp1Nat : exp1.toNat = exp.toNat / 2 := by
        simp [exp1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hExp1Le : exp1.toNat ≤ k := by omega
      have hBB : (b * b).toNat = b.toNat * b.toNat := by
        have hlt : b.toNat * b.toNat < 4294967296 := by
          have : b.toNat * b.toNat ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
          omega
        simp [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]
      have hB1Nat : b1.toNat = (b.toNat * b.toNat) % mod.toNat := by
        simp [b1, BitVec.toNat_umod, hBB]
      have hB1Lt : b1.toNat < mod.toNat := by
        rw [hB1Nat]; exact Nat.mod_lt _ hModPos
      have hRB : (res * b).toNat = res.toNat * b.toNat := by
        have hlt : res.toNat * b.toNat < 4294967296 := by
          have : res.toNat * b.toNat ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
          omega
        simp [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]
      have hRes1Lt : res1.toNat < mod.toNat := by
        dsimp only [res1]
        split
        · simp [BitVec.toNat_umod, hRB]; exact Nat.mod_lt _ hModPos
        · exact hres
      have hAndEq : (exp &&& 1#32).toNat = exp.toNat % 2 := by
        rw [BitVec.toNat_and]
        change exp.toNat &&& 1 = exp.toNat % 2
        exact Nat.and_one_is_mod exp.toNat
      have hInv1 : (res1.toNat * (b1.toNat ^ exp1.toNat)) % mod.toNat = target := by
        have hPowSplit : b.toNat ^ exp.toNat =
            (b.toNat ^ (exp.toNat % 2)) * ((b.toNat * b.toNat) ^ (exp.toNat / 2)) := by
          conv => lhs; rw [show exp.toNat = exp.toNat % 2 + 2 * (exp.toNat / 2) by omega]
          rw [Nat.pow_add, Nat.pow_mul, Nat.pow_two]
        have hB1PowMod : (b1.toNat ^ exp1.toNat) % mod.toNat =
            ((b.toNat * b.toNat) ^ (exp.toNat / 2)) % mod.toNat := by
          rw [hB1Nat, hExp1Nat, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
        rw [← hinv]
        dsimp only [res1]
        by_cases hOdd : (exp &&& 1#32) ≠ 0#32
        · have hMod2 : exp.toNat % 2 = 1 := by
            have : (exp &&& 1#32).toNat ≠ 0 := by intro h; exact hOdd (BitVec.eq_of_toNat_eq h)
            omega
          rw [if_pos hOdd, BitVec.toNat_umod, hRB]
          rw [Nat.mul_mod, Nat.mod_mod, hB1PowMod, ← Nat.mul_mod]
          rw [hPowSplit, hMod2, Nat.pow_one, Nat.mul_assoc]
        · have hOddEq : (exp &&& 1#32) = 0#32 := Classical.not_not.mp hOdd
          have hMod2 : exp.toNat % 2 = 0 := by
            have := congrArg BitVec.toNat hOddEq
            rw [hAndEq] at this; exact this
          simp only [hOddEq, ne_eq, not_true_eq_false, ↓reduceIte]
          rw [Nat.mul_mod, hB1PowMod, ← Nat.mul_mod]
          rw [hPowSplit, hMod2, Nat.pow_zero, Nat.one_mul]
      rcases ih exp1 res1 b1 hExp1Le hRes1Lt hB1Lt hInv1 with ⟨res', b', costRest, hRest, hPost⟩
      have hIf :
          C2Prop.ExecStmt
            [("b", .u32 b), ("res", .u32 res), ("base", .u32 base), ("exp", .u32 exp), ("mod", .u32 mod)]
            (.ite (.ne (.bitAnd (.var "exp") (.litU32 1#32)) (.litU32 0#32))
              (.assign "res" (.mod (.mul (.var "res") (.var "b")) (.var "mod")))
              .skip)
            (.normal [("b", .u32 b), ("res", .u32 res1), ("base", .u32 base), ("exp", .u32 exp), ("mod", .u32 mod)])
            (if (exp &&& 1#32) ≠ 0#32 then 5 + 6 + 1 else 5 + 0 + 1) := by
        by_cases hOdd : (exp &&& 1#32) ≠ 0#32
        · dsimp only [res1]; rw [if_pos hOdd, if_pos hOdd]
          apply C2Prop.ExecStmt.iteTrue (v := .i32 1#32) (c1 := 5) (c2 := 6)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, hOdd, bind, Except.bind]
          · rfl
          · apply C2Prop.ExecStmt.assign (v := .u32 ((res * b) % mod)) (c := 5)
            · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.u32Mul, C2Prop.u32ModChecked,
                    hModNe, bind, Except.bind]
            · rfl
        · have hOddEq : (exp &&& 1#32) = 0#32 := Classical.not_not.mp hOdd
          simp only [hOddEq, ne_eq, not_true_eq_false, ↓reduceIte, res1]
          apply C2Prop.ExecStmt.iteFalse (v := .i32 0#32) (c1 := 5) (c2 := 0)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, hOddEq, bind, Except.bind]
          · rfl
          · exact C2Prop.ExecStmt.skip
      have hBAssign :
          C2Prop.ExecStmt
            [("b", .u32 b), ("res", .u32 res1), ("base", .u32 base), ("exp", .u32 exp), ("mod", .u32 mod)]
            (.assign "b" (.mod (.mul (.var "b") (.var "b")) (.var "mod")))
            (.normal [("b", .u32 b1), ("res", .u32 res1), ("base", .u32 base), ("exp", .u32 exp), ("mod", .u32 mod)])
            6 := by
        apply C2Prop.ExecStmt.assign (v := .u32 b1) (c := 5)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.u32Mul, C2Prop.u32ModChecked,
                hModNe, b1, bind, Except.bind]
        · rfl
      have hExpAssign :
          C2Prop.ExecStmt
            [("b", .u32 b1), ("res", .u32 res1), ("base", .u32 base), ("exp", .u32 exp), ("mod", .u32 mod)]
            (.assign "exp" (.shr (.var "exp") (.litU32 1#32)))
            (.normal [("b", .u32 b1), ("res", .u32 res1), ("base", .u32 base), ("exp", .u32 exp1), ("mod", .u32 mod)])
            4 := by
        apply C2Prop.ExecStmt.assign (v := .u32 exp1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hShiftOk, bind, Except.bind]
        · rfl
      refine ⟨res', b',
        3 + (((if (exp &&& 1#32) ≠ 0#32 then 5 + 6 + 1 else 5 + 0 + 1) + 6) + 4) + costRest + 1,
        ?_, hPost⟩
      apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 1#32)
        (env1 := [("b", .u32 b1), ("res", .u32 res1), ("base", .u32 base), ("exp", .u32 exp1), ("mod", .u32 mod)])
      · simp [powCond, C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, hGt, bind, Except.bind]
      · rfl
      · apply C2Prop.ExecStmt.seqNormal
          (env1 := [("b", .u32 b1), ("res", .u32 res1), ("base", .u32 base), ("exp", .u32 exp), ("mod", .u32 mod)])
        · apply C2Prop.ExecStmt.seqNormal
            (env1 := [("b", .u32 b), ("res", .u32 res1), ("base", .u32 base), ("exp", .u32 exp), ("mod", .u32 mod)])
          · exact hIf
          · exact hBAssign
        · exact hExpAssign
      · exact hRest

theorem verified : C2Prop.Generated.obligation := by
  intro base exp mod hPre
  rcases hPre with ⟨hModPos, hModMax⟩
  have hModNe : mod ≠ 0#32 := by
    intro h; have := congrArg BitVec.toNat h; change mod.toNat = 0 at this; omega
  let res0 : C2Prop.U32 := 1#32 % mod
  let b0 : C2Prop.U32 := base % mod
  have hRes0Lt : res0.toNat < mod.toNat := by
    simp [res0, BitVec.toNat_umod]; exact Nat.mod_lt _ hModPos
  have hB0Lt : b0.toNat < mod.toNat := by
    simp [b0, BitVec.toNat_umod]; exact Nat.mod_lt _ hModPos
  have hInv0 : (res0.toNat * (b0.toNat ^ exp.toNat)) % mod.toNat = (base.toNat ^ exp.toNat) % mod.toNat := by
    simp only [res0, b0, BitVec.toNat_umod, show (1#32 : C2Prop.U32).toNat = 1 from rfl]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul, ← Nat.pow_mod]
  rcases pow_loop base mod ((base.toNat ^ exp.toNat) % mod.toNat) hModPos hModMax
      exp.toNat exp res0 b0 (Nat.le_refl _) hRes0Lt hB0Lt hInv0 with
    ⟨res', b', cost, hLoop, hPost⟩
  refine ⟨.u32 res', ((4 + 4) + cost) + 2, ?_, ?_⟩
  · apply C2Prop.Exec.call (env := [("base", .u32 base), ("exp", .u32 exp), ("mod", .u32 mod)])
    · rfl
    · apply C2Prop.ExecStmt.seqNormal
        (env1 := [("b", .u32 b'), ("res", .u32 res'), ("base", .u32 base), ("exp", .u32 0#32), ("mod", .u32 mod)])
      · apply C2Prop.ExecStmt.seqNormal
          (env1 := [("b", .u32 b0), ("res", .u32 res0), ("base", .u32 base), ("exp", .u32 exp), ("mod", .u32 mod)])
        · apply C2Prop.ExecStmt.seqNormal
            (env1 := [("res", .u32 res0), ("base", .u32 base), ("exp", .u32 exp), ("mod", .u32 mod)])
          · apply C2Prop.ExecStmt.declSome (v := .u32 res0) (c := 3)
            · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.u32ModChecked, hModNe, res0, bind, Except.bind]
            · rfl
          · apply C2Prop.ExecStmt.declSome (v := .u32 b0) (c := 3)
            · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.u32ModChecked, hModNe, b0, bind, Except.bind]
            · rfl
        · exact hLoop
      · apply C2Prop.ExecStmt.ret (v := .u32 res') (c := 1)
        rfl
    · rfl
  · simp [C2Prop.Val.toBitVec, fast_pow_modSpec, powModSpec, hPost]
