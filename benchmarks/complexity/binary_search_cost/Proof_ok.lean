import C2Prop
import Spec
import Generated

private def bsBody : C2Prop.CStmt :=
  .seq
    (.decl .i32 "mid" (some (.add (.var "lo") (.div (.sub (.var "hi") (.var "lo")) (.litI32 (BitVec.ofInt 32 2))))))
    (.ite (.eq (.index "a" (.var "mid")) (.var "target"))
      (.ret (.var "mid"))
      (.ite (.lt (.index "a" (.var "mid")) (.var "target"))
        (.assign "lo" (.add (.var "mid") (.litI32 (BitVec.ofInt 32 1))))
        (.assign "hi" (.sub (.var "mid") (.litI32 (BitVec.ofInt 32 1))))))

private def bsLoop : C2Prop.CStmt :=
  .whileLoop (.le (.var "lo") (.var "hi")) bsBody

private def onlyMid (p : C2Prop.Env) : Prop :=
  ∀ kv ∈ p, kv.1 = "mid"

private theorem lookup_append_of_onlyMid {p : C2Prop.Env} {k : String}
    (hp : onlyMid p) (hk : k ≠ "mid") (rest : C2Prop.Env) :
    C2Prop.Env.lookup (p ++ rest) k = C2Prop.Env.lookup rest k := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
      have hne : (kv.1 == k) = false := by
        have hkv : kv.1 = "mid" := hp kv (by simp)
        rw [hkv]; exact beq_false_of_ne (Ne.symm hk)
      simp [C2Prop.Env.lookup, hne]
      exact ih (fun x hx => hp x (by simp [hx]))

private theorem update_append_of_onlyMid {p : C2Prop.Env} {k : String} {v : C2Prop.Val}
    (hp : onlyMid p) (hk : k ≠ "mid") (rest rest' : C2Prop.Env)
    (h : C2Prop.Env.update rest k v = .ok rest') :
    C2Prop.Env.update (p ++ rest) k v = .ok (p ++ rest') := by
  induction p with
  | nil => exact h
  | cons kv tl ih =>
      have hkv : kv.1 = "mid" := hp kv (by simp)
      have hne : (kv.1 == k) = false := by
        rw [hkv]; exact beq_false_of_ne (Ne.symm hk)
      simp only [List.cons_append, C2Prop.Env.update, hne, Bool.false_eq_true, ite_false]
      rw [ih (fun x hx => hp x (by simp [hx]))]
      rfl

/-! ## Pure Nat.log2 halving lemma -/

private theorem log2_half_lt {m : Nat} (hm : 2 ≤ m) :
    Nat.log2 (m / 2) + 1 = Nat.log2 m := by
  conv => rhs; rw [Nat.log2_def]
  simp [show m ≥ 2 by omega]

private theorem log2_mono : ∀ {a b : Nat}, a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
  intro a b hab
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases ha : a ≥ 2
    · have hb : b ≥ 2 := by omega
      rw [← log2_half_lt ha, ← log2_half_lt hb]
      exact Nat.add_le_add_right (ih (b / 2) (by omega) (Nat.div_le_div_right hab)) 1
    · rw [Nat.log2_def]; simp [ha]

private theorem bsLoop_correct (a : List C2Prop.I32) (n target : C2Prop.I32)
    (hNLo : 0 ≤ n.toInt) (hNHi : n.toInt ≤ a.length)
    (k : Nat) (lo hi : C2Prop.I32) (p : C2Prop.Env)
    (hp : onlyMid p)
    (hLo0 : 0 ≤ lo.toInt)
    (hHiLt : hi.toInt < n.toInt)
    (hk : (hi.toInt - lo.toInt + 1).toNat = 0 ∧ k = 0 ∨
          (1 ≤ (hi.toInt - lo.toInt + 1).toNat ∧ Nat.log2 (hi.toInt - lo.toInt + 1).toNat + 1 ≤ k)) :
    let res := binary_searchAux a target.toInt lo.toInt hi.toInt
    if res = -1 then
      ∃ (p' : C2Prop.Env) (lo' hi' : C2Prop.I32) (cost : Nat),
        C2Prop.ExecStmt
          (p ++ [("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])
          bsLoop
          (.normal (p' ++ [("hi", .i32 hi'), ("lo", .i32 lo'), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]))
          cost ∧
        cost ≤ 28 * k + 4
    else
      ∃ (out : C2Prop.I32) (cost : Nat),
        C2Prop.ExecStmt
          (p ++ [("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])
          bsLoop (.returned (.i32 out)) cost ∧ out.toInt = res ∧ cost ≤ 28 * k + 4 := by
  induction k generalizing lo hi p with
  | zero =>
      have hGt : ¬ (lo.toInt ≤ hi.toInt) := by
        rcases hk with ⟨h0, _⟩ | ⟨_, hle⟩ <;> omega
      have hRes : binary_searchAux a target.toInt lo.toInt hi.toInt = -1 := by
        unfold binary_searchAux; simp [hGt]
      simp only [hRes, ite_true]
      refine ⟨p, lo, hi, 4, ?_, by omega⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
      · simp [C2Prop.evalExpr, lookup_append_of_onlyMid hp (by decide : "lo" ≠ "mid"),
              lookup_append_of_onlyMid hp (by decide : "hi" ≠ "mid"),
              C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hGt, bind, Except.bind]
      · decide
  | succ k ih =>
      by_cases hLe : lo.toInt ≤ hi.toInt
      · have hNLe : n.toInt ≤ 2147483647 := C2Prop.i32_toInt_le n
        have hDiffHi : hi.toInt - lo.toInt ≤ 2147483647 := by omega
        have hDiffRange : C2Prop.inI32Range (hi.toInt - lo.toInt) = true :=
          C2Prop.inI32Range_of_bounds (by omega) hDiffHi
        let diff : C2Prop.I32 := BitVec.ofInt 32 (hi.toInt - lo.toInt)
        have hDiffInt : diff.toInt = hi.toInt - lo.toInt :=
          C2Prop.bitVec_ofInt_toInt (by omega) hDiffHi
        have hSubDiff : C2Prop.i32SubChecked hi lo = .ok (.i32 diff) := by
          simp [C2Prop.i32SubChecked, hDiffRange, diff]
        have hDivEq : Int.tdiv diff.toInt 2 = diff.toInt / 2 :=
          Int.tdiv_eq_ediv_of_nonneg (by omega)
        have hHalfLo : 0 ≤ Int.tdiv diff.toInt 2 := by omega
        have hHalfHi : Int.tdiv diff.toInt 2 ≤ diff.toInt := by omega
        let half : C2Prop.I32 := BitVec.ofInt 32 (Int.tdiv diff.toInt 2)
        have hHalfInt : half.toInt = Int.tdiv (hi.toInt - lo.toInt) 2 := by
          have h := C2Prop.bitVec_ofInt_toInt (n := Int.tdiv diff.toInt 2) (by omega) (by omega)
          change (BitVec.ofInt 32 (Int.tdiv diff.toInt 2)).toInt = _
          rw [h, hDiffInt]
        have hDiv2 : C2Prop.i32DivChecked diff (2#32) = .ok (.i32 half) := by
          have h2 : (2#32 : C2Prop.I32).toInt = 2 := rfl
          unfold C2Prop.i32DivChecked
          simp [h2, half]
        have hMidValLo : lo.toInt ≤ lo.toInt + half.toInt := by
          rw [hHalfInt, Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
        have hMidValHi : lo.toInt + half.toInt ≤ hi.toInt := by
          rw [hHalfInt, Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
        have hMidRange : C2Prop.inI32Range (lo.toInt + half.toInt) = true :=
          C2Prop.inI32Range_of_bounds (by omega) (by omega)
        let mid : C2Prop.I32 := BitVec.ofInt 32 (lo.toInt + half.toInt)
        have hMidInt : mid.toInt = lo.toInt + Int.tdiv (hi.toInt - lo.toInt) 2 := by
          rw [C2Prop.bitVec_ofInt_toInt (by omega) (by omega), hHalfInt]
        have hAddMid : C2Prop.i32AddChecked lo half = .ok (.i32 mid) := by
          simp [C2Prop.i32AddChecked, hMidRange, mid]
        have hMidLo0 : 0 ≤ mid.toInt := by omega
        have hMidLtLen : mid.toInt.toNat < a.length := by omega
        have hGet : C2Prop.arrayGetChecked (.arrI32 a) (.i32 mid) = .ok (.i32 a[mid.toInt.toNat]) := by
          simp [C2Prop.arrayGetChecked, hMidLo0, hMidLtLen]
        let v := a[mid.toInt.toNat]
        let p1 : C2Prop.Env := ("mid", .i32 mid) :: p
        have hp1 : onlyMid p1 := fun kv hkv => by
          simp [p1] at hkv
          rcases hkv with rfl | h
          · rfl
          · exact hp kv h
        have hDeclMid : C2Prop.ExecStmt
            (p ++ [("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])
            (.decl .i32 "mid" (some (.add (.var "lo") (.div (.sub (.var "hi") (.var "lo")) (.litI32 (BitVec.ofInt 32 2))))))
            (.normal (p1 ++ [("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])) 8 := by
          apply C2Prop.ExecStmt.declSome (v := .i32 mid) (c := 7)
          · simp [C2Prop.evalExpr,
                  lookup_append_of_onlyMid hp (by decide : "lo" ≠ "mid"),
                  lookup_append_of_onlyMid hp (by decide : "hi" ≠ "mid"),
                  C2Prop.Env.lookup, C2Prop.evalBinOp, hSubDiff, hDiv2, hAddMid, bind, Except.bind]
          · rfl
        have hAux : binary_searchAux a target.toInt lo.toInt hi.toInt =
            if v.toInt == target.toInt then mid.toInt
            else if v.toInt < target.toInt then binary_searchAux a target.toInt (mid.toInt + 1) hi.toInt
            else binary_searchAux a target.toInt lo.toInt (mid.toInt - 1) := by
          conv => lhs; unfold binary_searchAux
          simp only [hLe, ← hMidInt, hMidLo0, hMidLtLen, and_self, dite_true, v]
        -- Helper: both sub-intervals have size ≤ (hi - lo + 1) / 2
        have hSzPos : 1 ≤ (hi.toInt - lo.toInt + 1).toNat := by omega
        have hKLog : Nat.log2 (hi.toInt - lo.toInt + 1).toNat ≤ k := by
          rcases hk with ⟨h0, _⟩ | ⟨_, hle⟩ <;> omega
        have hDivHalf : Int.tdiv (hi.toInt - lo.toInt) 2 = (hi.toInt - lo.toInt) / 2 :=
          Int.tdiv_eq_ediv_of_nonneg (by omega)
        have hSubBound : ∀ m' : Nat, m' ≤ (hi.toInt - lo.toInt + 1).toNat / 2 →
            m' = 0 ∧ k = 0 ∨ (1 ≤ m' ∧ Nat.log2 m' + 1 ≤ k) ∨ m' = 0 := by
          intro m' hm'
          by_cases hm0 : m' = 0
          · right; right; exact hm0
          · right; left
            have hmPos : 1 ≤ m' := by omega
            have hGe2 : 2 ≤ (hi.toInt - lo.toInt + 1).toNat := by omega
            have hMono : Nat.log2 m' ≤ Nat.log2 ((hi.toInt - lo.toInt + 1).toNat / 2) :=
              log2_mono hm'
            have hHalve := log2_half_lt hGe2
            exact ⟨hmPos, by omega⟩
        by_cases hEq : v.toInt = target.toInt
        · have hRes : binary_searchAux a target.toInt lo.toInt hi.toInt = mid.toInt := by
            rw [hAux]; simp [hEq]
          have hResNe : binary_searchAux a target.toInt lo.toInt hi.toInt ≠ -1 := by omega
          simp only [hResNe, ite_false]
          refine ⟨mid, 3 + (8 + (5 + 2 + 1)) + 1, ?_, by omega, by omega⟩
          apply C2Prop.ExecStmt.whileTrueReturn (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 16)
          · simp [C2Prop.evalExpr,
                  lookup_append_of_onlyMid hp (by decide : "lo" ≠ "mid"),
                  lookup_append_of_onlyMid hp (by decide : "hi" ≠ "mid"),
                  C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hLe, bind, Except.bind]
          · decide
          · exact C2Prop.ExecStmt.seqNormal hDeclMid
              (C2Prop.ExecStmt.iteTrue (v := .i32 (1 : BitVec 32)) (c1 := 5) (c2 := 2)
                (by simp [C2Prop.evalExpr, p1,
                      lookup_append_of_onlyMid hp (by decide : "a" ≠ "mid"),
                      lookup_append_of_onlyMid hp (by decide : "target" ≠ "mid"),
                      C2Prop.Env.lookup, hGet, v, C2Prop.evalCmpOp, C2Prop.boolToI32, hEq, bind, Except.bind])
                (by decide)
                (C2Prop.ExecStmt.ret (by simp [C2Prop.evalExpr, p1, C2Prop.Env.lookup])))
        · by_cases hLt : v.toInt < target.toInt
          · have hResEq : binary_searchAux a target.toInt lo.toInt hi.toInt =
                binary_searchAux a target.toInt (mid.toInt + 1) hi.toInt := by
              rw [hAux]; simp [hEq, hLt]
            have hM1Range : C2Prop.inI32Range (mid.toInt + 1) = true :=
              C2Prop.inI32Range_of_bounds (by omega) (by omega)
            let lo1 : C2Prop.I32 := BitVec.ofInt 32 (mid.toInt + 1)
            have hLo1Int : lo1.toInt = mid.toInt + 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
            have hAdd1 : C2Prop.i32AddChecked mid (1#32) = .ok (.i32 lo1) := by
              simp [C2Prop.i32AddChecked, hM1Range, lo1]
            have hUpdLo : C2Prop.Env.update
                (p1 ++ [("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])
                "lo" (.i32 lo1) =
                .ok (p1 ++ [("hi", .i32 hi), ("lo", .i32 lo1), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]) :=
              update_append_of_onlyMid hp1 (by decide : "lo" ≠ "mid") _ _ rfl
            have hBody : C2Prop.ExecStmt
                (p ++ [("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])
                bsBody
                (.normal (p1 ++ [("hi", .i32 hi), ("lo", .i32 lo1), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]))
                (8 + 16) := by
              apply C2Prop.ExecStmt.seqNormal hDeclMid
              apply C2Prop.ExecStmt.iteFalse (v := .i32 (0 : BitVec 32)) (c1 := 5) (c2 := 10)
              · simp [C2Prop.evalExpr, p1,
                      lookup_append_of_onlyMid hp (by decide : "a" ≠ "mid"),
                      lookup_append_of_onlyMid hp (by decide : "target" ≠ "mid"),
                      C2Prop.Env.lookup, hGet, v, C2Prop.evalCmpOp, C2Prop.boolToI32, hEq, bind, Except.bind]
              · decide
              · apply C2Prop.ExecStmt.iteTrue (v := .i32 (1 : BitVec 32)) (c1 := 5) (c2 := 4)
                · simp [C2Prop.evalExpr, p1,
                        lookup_append_of_onlyMid hp (by decide : "a" ≠ "mid"),
                        lookup_append_of_onlyMid hp (by decide : "target" ≠ "mid"),
                        C2Prop.Env.lookup, hGet, v, C2Prop.evalCmpOp, C2Prop.boolToI32, hLt, bind, Except.bind]
                · decide
                · apply C2Prop.ExecStmt.assign (v := .i32 lo1) (c := 3)
                  · simp [C2Prop.evalExpr, p1, C2Prop.Env.lookup, C2Prop.evalBinOp, hAdd1, bind, Except.bind]
                  · exact hUpdLo
            have hSzLe : (hi.toInt - lo1.toInt + 1).toNat ≤ (hi.toInt - lo.toInt + 1).toNat / 2 := by omega
            by_cases hEmpty : (hi.toInt - lo1.toInt + 1).toNat = 0
            · have hGt1 : ¬ (lo1.toInt ≤ hi.toInt) := by omega
              have hRes1 : binary_searchAux a target.toInt (mid.toInt + 1) hi.toInt = -1 := by
                rw [← hLo1Int]; unfold binary_searchAux; simp [hGt1]
              simp only [hResEq, hRes1, ite_true]
              refine ⟨p1, lo1, hi, 3 + (8 + 16) + 4 + 1, ?_, by omega⟩
              unfold bsLoop; apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 8 + 16) (c3 := 4) 
              · simp [C2Prop.evalExpr,
                      lookup_append_of_onlyMid hp (by decide : "lo" ≠ "mid"),
                      lookup_append_of_onlyMid hp (by decide : "hi" ≠ "mid"),
                      C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hLe, bind, Except.bind]
              · decide
              · exact hBody
              · apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
                · simp [C2Prop.evalExpr,
                        lookup_append_of_onlyMid hp1 (by decide : "lo" ≠ "mid"),
                        lookup_append_of_onlyMid hp1 (by decide : "hi" ≠ "mid"),
                        C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hGt1, bind, Except.bind]
                · decide
            · have hLogSub : 1 ≤ (hi.toInt - lo1.toInt + 1).toNat ∧
                  Nat.log2 (hi.toInt - lo1.toInt + 1).toNat + 1 ≤ k := by
                rcases hSubBound _ hSzLe with ⟨h0, _⟩ | h | h0
                · exact absurd h0 hEmpty
                · exact h
                · exact absurd h0 hEmpty
              have ihStep := ih lo1 hi p1 hp1 (by omega) hHiLt (Or.inr hLogSub)
              rw [hLo1Int] at ihStep
              simp only [hResEq]
              by_cases hTail : binary_searchAux a target.toInt (mid.toInt + 1) hi.toInt = -1
              · simp only [hTail, ite_true] at ihStep ⊢
                obtain ⟨p', lo', hi', cRest, hRest, hCostRest⟩ := ihStep
                refine ⟨p', lo', hi', 3 + (8 + 16) + cRest + 1, ?_, by omega⟩
                unfold bsLoop; apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 8 + 16) 
                · simp [C2Prop.evalExpr,
                        lookup_append_of_onlyMid hp (by decide : "lo" ≠ "mid"),
                        lookup_append_of_onlyMid hp (by decide : "hi" ≠ "mid"),
                        C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hLe, bind, Except.bind]
                · decide
                · exact hBody
                · exact hRest
              · simp only [hTail, ite_false] at ihStep ⊢
                obtain ⟨out, cRest, hRest, hPost, hCostRest⟩ := ihStep
                refine ⟨out, 3 + (8 + 16) + cRest + 1, ?_, hPost, by omega⟩
                unfold bsLoop; apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 8 + 16) 
                · simp [C2Prop.evalExpr,
                        lookup_append_of_onlyMid hp (by decide : "lo" ≠ "mid"),
                        lookup_append_of_onlyMid hp (by decide : "hi" ≠ "mid"),
                        C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hLe, bind, Except.bind]
                · decide
                · exact hBody
                · exact hRest
          · have hResEq : binary_searchAux a target.toInt lo.toInt hi.toInt =
                binary_searchAux a target.toInt lo.toInt (mid.toInt - 1) := by
              rw [hAux]; simp [hEq, hLt]
            have hM1Range : C2Prop.inI32Range (mid.toInt - 1) = true :=
              C2Prop.inI32Range_of_bounds (by omega) (by omega)
            let hi1 : C2Prop.I32 := BitVec.ofInt 32 (mid.toInt - 1)
            have hHi1Int : hi1.toInt = mid.toInt - 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
            have hSub1 : C2Prop.i32SubChecked mid (1#32) = .ok (.i32 hi1) := by
              simp [C2Prop.i32SubChecked, hM1Range, hi1]
            have hUpdHi : C2Prop.Env.update
                (p1 ++ [("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])
                "hi" (.i32 hi1) =
                .ok (p1 ++ [("hi", .i32 hi1), ("lo", .i32 lo), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]) :=
              update_append_of_onlyMid hp1 (by decide : "hi" ≠ "mid") _ _ rfl
            have hBody : C2Prop.ExecStmt
                (p ++ [("hi", .i32 hi), ("lo", .i32 lo), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])
                bsBody
                (.normal (p1 ++ [("hi", .i32 hi1), ("lo", .i32 lo), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]))
                (8 + 16) := by
              apply C2Prop.ExecStmt.seqNormal hDeclMid
              apply C2Prop.ExecStmt.iteFalse (v := .i32 (0 : BitVec 32)) (c1 := 5) (c2 := 10)
              · simp [C2Prop.evalExpr, p1,
                      lookup_append_of_onlyMid hp (by decide : "a" ≠ "mid"),
                      lookup_append_of_onlyMid hp (by decide : "target" ≠ "mid"),
                      C2Prop.Env.lookup, hGet, v, C2Prop.evalCmpOp, C2Prop.boolToI32, hEq, bind, Except.bind]
              · decide
              · apply C2Prop.ExecStmt.iteFalse (v := .i32 (0 : BitVec 32)) (c1 := 5) (c2 := 4)
                · simp [C2Prop.evalExpr, p1,
                        lookup_append_of_onlyMid hp (by decide : "a" ≠ "mid"),
                        lookup_append_of_onlyMid hp (by decide : "target" ≠ "mid"),
                        C2Prop.Env.lookup, hGet, v, C2Prop.evalCmpOp, C2Prop.boolToI32, hLt, bind, Except.bind]
                · decide
                · apply C2Prop.ExecStmt.assign (v := .i32 hi1) (c := 3)
                  · simp [C2Prop.evalExpr, p1, C2Prop.Env.lookup, C2Prop.evalBinOp, hSub1, bind, Except.bind]
                  · exact hUpdHi
            have hSzLe : (hi1.toInt - lo.toInt + 1).toNat ≤ (hi.toInt - lo.toInt + 1).toNat / 2 := by omega
            by_cases hEmpty : (hi1.toInt - lo.toInt + 1).toNat = 0
            · have hGt1 : ¬ (lo.toInt ≤ hi1.toInt) := by omega
              have hRes1 : binary_searchAux a target.toInt lo.toInt (mid.toInt - 1) = -1 := by
                rw [← hHi1Int]; unfold binary_searchAux; simp [hGt1]
              simp only [hResEq, hRes1, ite_true]
              refine ⟨p1, lo, hi1, 3 + (8 + 16) + 4 + 1, ?_, by omega⟩
              unfold bsLoop; apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 8 + 16) (c3 := 4) 
              · simp [C2Prop.evalExpr,
                      lookup_append_of_onlyMid hp (by decide : "lo" ≠ "mid"),
                      lookup_append_of_onlyMid hp (by decide : "hi" ≠ "mid"),
                      C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hLe, bind, Except.bind]
              · decide
              · exact hBody
              · apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
                · simp [C2Prop.evalExpr,
                        lookup_append_of_onlyMid hp1 (by decide : "lo" ≠ "mid"),
                        lookup_append_of_onlyMid hp1 (by decide : "hi" ≠ "mid"),
                        C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hGt1, bind, Except.bind]
                · decide
            · have hLogSub : 1 ≤ (hi1.toInt - lo.toInt + 1).toNat ∧
                  Nat.log2 (hi1.toInt - lo.toInt + 1).toNat + 1 ≤ k := by
                rcases hSubBound _ hSzLe with ⟨h0, _⟩ | h | h0
                · exact absurd h0 hEmpty
                · exact h
                · exact absurd h0 hEmpty
              have ihStep := ih lo hi1 p1 hp1 hLo0 (by omega) (Or.inr hLogSub)
              rw [hHi1Int] at ihStep
              simp only [hResEq]
              by_cases hTail : binary_searchAux a target.toInt lo.toInt (mid.toInt - 1) = -1
              · simp only [hTail, ite_true] at ihStep ⊢
                obtain ⟨p', lo', hi', cRest, hRest, hCostRest⟩ := ihStep
                refine ⟨p', lo', hi', 3 + (8 + 16) + cRest + 1, ?_, by omega⟩
                unfold bsLoop; apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 8 + 16) 
                · simp [C2Prop.evalExpr,
                        lookup_append_of_onlyMid hp (by decide : "lo" ≠ "mid"),
                        lookup_append_of_onlyMid hp (by decide : "hi" ≠ "mid"),
                        C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hLe, bind, Except.bind]
                · decide
                · exact hBody
                · exact hRest
              · simp only [hTail, ite_false] at ihStep ⊢
                obtain ⟨out, cRest, hRest, hPost, hCostRest⟩ := ihStep
                refine ⟨out, 3 + (8 + 16) + cRest + 1, ?_, hPost, by omega⟩
                unfold bsLoop; apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 8 + 16) 
                · simp [C2Prop.evalExpr,
                        lookup_append_of_onlyMid hp (by decide : "lo" ≠ "mid"),
                        lookup_append_of_onlyMid hp (by decide : "hi" ≠ "mid"),
                        C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hLe, bind, Except.bind]
                · decide
                · exact hBody
                · exact hRest
      · have hRes : binary_searchAux a target.toInt lo.toInt hi.toInt = -1 := by
          unfold binary_searchAux; simp [hLe]
        simp only [hRes, ite_true]
        refine ⟨p, lo, hi, 4, ?_, by omega⟩
        apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
        · simp [C2Prop.evalExpr,
                lookup_append_of_onlyMid hp (by decide : "lo" ≠ "mid"),
                lookup_append_of_onlyMid hp (by decide : "hi" ≠ "mid"),
                C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hLe, bind, Except.bind]
        · decide

theorem verified : C2Prop.Generated.obligation := by
  intro a n target hPre
  rcases hPre with ⟨hNLo, hNHi⟩
  have hNLe : n.toInt ≤ 2147483647 := C2Prop.i32_toInt_le n
  have hNtoNat : n.toInt = (n.toNat : Int) := by
    have := BitVec.toInt_eq_toNat_cond n; have := n.isLt; omega
  have hHiRange : C2Prop.inI32Range (n.toInt - 1) = true :=
    C2Prop.inI32Range_of_bounds (by omega) (by omega)
  let hi0 : C2Prop.I32 := BitVec.ofInt 32 (n.toInt - 1)
  have hHi0Int : hi0.toInt = n.toInt - 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
  have hSub1 : C2Prop.i32SubChecked n (1#32) = .ok (.i32 hi0) := by
    simp [C2Prop.i32SubChecked, hHiRange, hi0]
  have hD1 : C2Prop.ExecStmt [("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]
      (.decl .i32 "lo" (some (.litI32 (BitVec.ofInt 32 0))))
      (.normal [("lo", .i32 (BitVec.ofInt 32 0)), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr]
    · rfl
  have hD2 : C2Prop.ExecStmt [("lo", .i32 (BitVec.ofInt 32 0)), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]
      (.decl .i32 "hi" (some (.sub (.var "n") (.litI32 (BitVec.ofInt 32 1)))))
      (.normal [("hi", .i32 hi0), ("lo", .i32 (BitVec.ofInt 32 0)), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)]) 4 := by
    apply C2Prop.ExecStmt.declSome (v := .i32 hi0) (c := 3)
    · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp, hSub1, bind, Except.bind]
    · rfl
  let k0 : Nat := if n.toNat = 0 then 0 else Nat.log2 n.toNat + 1
  have hk0 : (hi0.toInt - (0#32 : C2Prop.I32).toInt + 1).toNat = 0 ∧ k0 = 0 ∨
      (1 ≤ (hi0.toInt - (0#32 : C2Prop.I32).toInt + 1).toNat ∧
       Nat.log2 (hi0.toInt - (0#32 : C2Prop.I32).toInt + 1).toNat + 1 ≤ k0) := by
    have h0Int : (0#32 : C2Prop.I32).toInt = 0 := rfl
    by_cases hn0 : n.toNat = 0
    · left; constructor <;> simp [k0, hn0, h0Int, hHi0Int, hNtoNat]
    · right; constructor <;> simp [k0, hn0, h0Int, hHi0Int, hNtoNat]; omega
  have hMain := bsLoop_correct a n target hNLo hNHi k0
    (0#32) hi0 [] (fun _ h => by simp at h) (by decide) (by omega) hk0
  have h0Int : (0#32 : C2Prop.I32).toInt = 0 := rfl
  rw [h0Int, hHi0Int] at hMain
  have hK0Le : k0 ≤ Nat.log2 n.toNat + 1 := by
    by_cases hn0 : n.toNat = 0 <;> simp [k0, hn0]
  by_cases hRes : binary_searchSpec a n target = -1
  · unfold binary_searchSpec at hRes
    simp only [hRes, ite_true] at hMain
    obtain ⟨p', lo', hi', cLoop, hLoop, hCost⟩ := hMain
    have hRet : C2Prop.ExecStmt
        (p' ++ [("hi", .i32 hi'), ("lo", .i32 lo'), ("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])
        (.ret (.neg (.litI32 (BitVec.ofInt 32 1))))
        (.returned (.i32 (BitVec.ofInt 32 (-1)))) 3 := by
      apply C2Prop.ExecStmt.ret
      simp [C2Prop.evalExpr, C2Prop.i32NegChecked, C2Prop.inI32Range,
            C2Prop.I32_MIN, C2Prop.I32_MAX, bind, Except.bind]
    refine ⟨.i32 (BitVec.ofInt 32 (-1)), ((2 + 4) + cLoop) + 3, ?_, ?_, ?_⟩
    · apply C2Prop.Exec.call (env := [("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])
      · rfl
      · exact C2Prop.ExecStmt.seqNormal
          (C2Prop.ExecStmt.seqNormal (C2Prop.ExecStmt.seqNormal hD1 hD2) hLoop) hRet
      · rfl
    · simp [C2Prop.Val.toBitVec, binary_searchSpec, hRes]
    · unfold binary_searchCost; omega
  · unfold binary_searchSpec at hRes
    simp only [hRes, ite_false] at hMain
    obtain ⟨out, cLoop, hLoop, hPost, hCost⟩ := hMain
    refine ⟨.i32 out, (2 + 4) + cLoop, ?_, ?_, ?_⟩
    · apply C2Prop.Exec.call (env := [("a", .arrI32 a), ("n", .i32 n), ("target", .i32 target)])
      · rfl
      · exact C2Prop.ExecStmt.seqReturn (C2Prop.ExecStmt.seqNormal (C2Prop.ExecStmt.seqNormal hD1 hD2) hLoop)
      · rfl
    · simpa [C2Prop.Val.toBitVec, binary_searchSpec] using hPost
    · unfold binary_searchCost; omega
