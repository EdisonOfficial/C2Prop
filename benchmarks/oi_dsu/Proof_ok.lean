import C2Prop
import Spec
import Generated

private def dsuCond : C2Prop.CExpr :=
  .ne (.index "parent" (.var "x")) (.var "x")

private def dsuBody : C2Prop.CStmt :=
  .seq
    (.seq
      (.seq
        (.decl .i32 "p" (some (.index "parent" (.var "x"))))
        (.decl .i32 "gp" (some (.index "parent" (.var "p")))))
      (.arrayAssign "parent" (.var "x") (.var "gp")))
    (.assign "x" (.var "gp"))

private theorem i32_toInt_eq_toNat (x : C2Prop.I32) (h : 0 ≤ x.toInt) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_msb_cond] at h ⊢
  split at h
  · have := x.isLt; omega
  · simp_all

private def isRoot (parent : List C2Prop.I32) (r : Nat) : Prop :=
  ∃ hr : r < parent.length, parent[r].toNat = r

private def validForest (parent : List C2Prop.I32) (n : Nat) (depth : Nat → Nat) : Prop :=
  n ≤ parent.length ∧
  (∀ k, k < n → depth k < n) ∧
  (∀ (k : Nat) (hk : k < parent.length), k < n → 0 ≤ parent[k].toInt ∧ parent[k].toInt < n) ∧
  (∀ (k : Nat) (hk : k < parent.length), k < n → parent[k].toNat ≠ k → depth parent[k].toNat < depth k)

private theorem dsuRoot_root_eq (parent : List C2Prop.I32) (r : Nat) (hr : isRoot parent r) :
    ∀ f, dsuRoot parent r f = r := by
  intro f
  cases f with
  | zero => rfl
  | succ f =>
    rcases hr with ⟨hLt, hEq⟩
    simp [dsuRoot, hLt, hEq]

private theorem dsuRoot_extra_fuel (parent : List C2Prop.I32) (n : Nat) (depth : Nat → Nat)
    (hF : validForest parent n depth) :
    ∀ (d k f1 f2 : Nat), k < n → depth k ≤ d → d < f1 → d < f2 →
      dsuRoot parent k f1 = dsuRoot parent k f2 := by
  intro d
  induction d with
  | zero =>
    intro k f1 f2 hk hd hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1 =>
      cases f2 with
      | zero => omega
      | succ f2 =>
        have hkLt : k < parent.length := by have := hF.1; omega
        have hSelf : parent[k].toNat = k := by
          by_cases hne : parent[k].toNat ≠ k
          · have := hF.2.2.2 k hkLt hk hne; omega
          · exact Classical.not_not.mp hne
        simp [dsuRoot, hkLt, hSelf]
  | succ d ih =>
    intro k f1 f2 hk hd hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1 =>
      cases f2 with
      | zero => omega
      | succ f2 =>
        have hkLt : k < parent.length := by have := hF.1; omega
        by_cases hSelf : parent[k].toNat = k
        · simp [dsuRoot, hkLt, hSelf]
        · have hBnd := hF.2.2.1 k hkLt hk
          have hPtoNat := i32_toInt_eq_toNat parent[k] hBnd.1
          have hPLt : parent[k].toNat < n := by omega
          have hDec : depth parent[k].toNat < depth k := hF.2.2.2 k hkLt hk hSelf
          simp only [dsuRoot, hkLt, ↓reduceDIte, hSelf, ↓reduceIte]
          exact ih parent[k].toNat f1 f2 hPLt (by omega) (by omega) (by omega)

private theorem dsuRoot_path_halving_eq (parent : List C2Prop.I32) (n : Nat) (depth : Nat → Nat)
    (hF : validForest parent n depth)
    (x p : Nat) (gp : C2Prop.I32)
    (hxLt : x < n) (hxLen : x < parent.length)
    (hpEq : parent[x].toNat = p) (hpNe : p ≠ x)
    (hpLt : p < n) (hpLen : p < parent.length)
    (hgpEq : parent[p] = gp) :
    let parent' := parent.set x gp
    validForest parent' n depth ∧
    dsuRoot parent' gp.toNat n = dsuRoot parent x n := by
  have hgpBnd := hF.2.2.1 p hpLen hpLt
  rw [hgpEq] at hgpBnd
  have hgpToNat := i32_toInt_eq_toNat gp hgpBnd.1
  have hgpLt : gp.toNat < n := by omega
  have hdpLt : depth p < depth x := by
    have := hF.2.2.2 x hxLen hxLt (by rw [hpEq]; exact hpNe)
    rwa [hpEq] at this
  have hdgLe : depth gp.toNat ≤ depth p := by
    by_cases hEq : gp.toNat = p
    · rw [hEq]; exact Nat.le_refl _
    · have := hF.2.2.2 p hpLen hpLt (by rw [hgpEq]; exact hEq)
      rw [hgpEq] at this
      exact Nat.le_of_lt this
  have hF' : validForest (parent.set x gp) n depth := by
    refine ⟨by simp [hF.1], hF.2.1, ?_, ?_⟩
    · intro k hkLen hk
      by_cases hkx : k = x
      · subst hkx
        have : (parent.set k gp)[k] = gp := by simp [List.getElem_set_self]
        rw [this]; exact hgpBnd
      · have hkLen0 : k < parent.length := by simpa using hkLen
        have : (parent.set x gp)[k] = parent[k] := List.getElem_set_ne (Ne.symm hkx) _
        rw [this]; exact hF.2.2.1 k hkLen0 hk
    · intro k hkLen hk hne
      by_cases hkx : k = x
      · subst hkx
        have : (parent.set k gp)[k] = gp := by simp [List.getElem_set_self]
        rw [this]; omega
      · have hkLen0 : k < parent.length := by simpa using hkLen
        have : (parent.set x gp)[k] = parent[k] := List.getElem_set_ne (Ne.symm hkx) _
        rw [this] at hne ⊢
        exact hF.2.2.2 k hkLen0 hk hne
  have hEqOnGp : ∀ (d k : Nat), k < n → depth k ≤ d → d < depth x →
      dsuRoot (parent.set x gp) k n = dsuRoot parent k n := by
    intro d
    induction d with
    | zero =>
      intro k hk hd hlt
      have hkLen : k < parent.length := by have := hF.1; omega
      have hkx : k ≠ x := by intro heq; subst heq; omega
      have hSelf : parent[k].toNat = k := by
        by_cases hne : parent[k].toNat ≠ k
        · have := hF.2.2.2 k hkLen hk hne; omega
        · exact Classical.not_not.mp hne
      have hkLen' : k < (parent.set x gp).length := by simpa using hkLen
      have hGet : (parent.set x gp)[k]'hkLen' = parent[k]'hkLen := List.getElem_set_ne (Ne.symm hkx) _
      cases hn : n with
      | zero => omega
      | succ m =>
        simp [dsuRoot, hkLen, hkLen', hGet, hSelf]
    | succ d ih =>
      intro k hk hd hlt
      have hkLen : k < parent.length := by have := hF.1; omega
      have hkx : k ≠ x := by intro heq; subst heq; omega
      have hkLen' : k < (parent.set x gp).length := by simpa using hkLen
      have hGet : (parent.set x gp)[k]'hkLen' = parent[k]'hkLen := List.getElem_set_ne (Ne.symm hkx) _
      by_cases hSelf : parent[k].toNat = k
      · cases hn : n with
        | zero => omega
        | succ m => simp [dsuRoot, hkLen, hkLen', hGet, hSelf]
      · have hBnd := hF.2.2.1 k hkLen hk
        have hPtoNat := i32_toInt_eq_toNat parent[k] hBnd.1
        have hPkLt : parent[k].toNat < n := by omega
        have hDec : depth parent[k].toNat < depth k := hF.2.2.2 k hkLen hk hSelf
        cases hn : n with
        | zero => omega
        | succ m =>
          have hStep := ih parent[k].toNat hPkLt (by omega) (by omega)
          simp only [dsuRoot, hkLen, hkLen', ↓reduceDIte, hGet, hSelf, ↓reduceIte]
          rw [hn] at hStep hF hF'
          have h1 := dsuRoot_extra_fuel parent (m + 1) depth hF (depth parent[k].toNat) parent[k].toNat m (m + 1)
            (by omega) (Nat.le_refl _) (by have := hF.2.1 k (by omega); omega) (by have := hF.2.1 k (by omega); omega)
          have h2 := dsuRoot_extra_fuel (parent.set x gp) (m + 1) depth hF' (depth parent[k].toNat) parent[k].toNat m (m + 1)
            (by omega) (Nat.le_refl _) (by have := hF.2.1 k (by omega); omega) (by have := hF.2.1 k (by omega); omega)
          exact h2.trans (hStep.trans h1.symm)
  refine ⟨hF', ?_⟩
  have h1 := hEqOnGp (depth gp.toNat) gp.toNat hgpLt (Nat.le_refl _) (by omega)
  rw [h1]
  cases hn : n with
  | zero => omega
  | succ m =>
    have hStep1 : dsuRoot parent x (m + 1) = dsuRoot parent p m := by
      simp [dsuRoot, hxLen, hpEq, hpNe]
    rw [hStep1]
    by_cases hgpSelf : gp.toNat = p
    · rw [hgpSelf]
      have := hF.2.1 x hxLt
      rw [hn] at hF
      exact dsuRoot_extra_fuel parent (m + 1) depth hF (depth p) p (m + 1) m
        (by omega) (Nat.le_refl _) (by omega) (by omega)
    · cases hm : m with
      | zero => have := hF.2.1 x hxLt; omega
      | succ m2 =>
        have hdgLt : depth gp.toNat < depth p := by
          have := hF.2.2.2 p hpLen hpLt (by rw [hgpEq]; exact hgpSelf)
          rwa [hgpEq] at this
        have hStep2 : dsuRoot parent p (m2 + 1) = dsuRoot parent gp.toNat m2 := by
          simp [dsuRoot, hpLen, hgpEq, hgpSelf]
        rw [hStep2]
        have := hF.2.1 x hxLt
        rw [hn, hm] at hF
        exact dsuRoot_extra_fuel parent (m2 + 2) depth hF (depth gp.toNat) gp.toNat (m2 + 2) m2
          (by omega) (Nat.le_refl _) (by omega) (by omega)

private def onlyTmp (e : C2Prop.Env) : Prop :=
  ∀ p ∈ e, p.1 = "p" ∨ p.1 = "gp"

private theorem lookup_append_onlyTmp {e : C2Prop.Env} (he : onlyTmp e) {k : String}
    (hkp : k ≠ "p") (hkg : k ≠ "gp") (rest : C2Prop.Env) :
    C2Prop.Env.lookup (e ++ rest) k = C2Prop.Env.lookup rest k := by
  induction e with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : hd.1 = "p" ∨ hd.1 = "gp" := he hd (by simp)
    have htl : onlyTmp tl := fun p hp => he p (by simp [hp])
    have hne : (hd.1 == k) = false := by
      rcases hhd with h1 | h2
      · rw [h1]; exact beq_false_of_ne (Ne.symm hkp)
      · rw [h2]; exact beq_false_of_ne (Ne.symm hkg)
    simp only [List.cons_append, C2Prop.Env.lookup, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih htl

private theorem update_append_onlyTmp {e : C2Prop.Env} (he : onlyTmp e) {k : String}
    (hkp : k ≠ "p") (hkg : k ≠ "gp") (rest rest' : C2Prop.Env) (v : C2Prop.Val)
    (hUpd : C2Prop.Env.update rest k v = .ok rest') :
    C2Prop.Env.update (e ++ rest) k v = .ok (e ++ rest') := by
  induction e with
  | nil => exact hUpd
  | cons hd tl ih =>
    have hhd : hd.1 = "p" ∨ hd.1 = "gp" := he hd (by simp)
    have htl : onlyTmp tl := fun p hp => he p (by simp [hp])
    have hne : (hd.1 == k) = false := by
      rcases hhd with h1 | h2
      · rw [h1]; exact beq_false_of_ne (Ne.symm hkp)
      · rw [h2]; exact beq_false_of_ne (Ne.symm hkg)
    simp only [List.cons_append, C2Prop.Env.update, hne, Bool.false_eq_true, ↓reduceIte,
               ih htl, bind, Except.bind]

private theorem dsu_loop (n : C2Prop.I32) (depth : Nat → Nat) (hNLo : 0 ≤ n.toInt) :
    ∀ (k : Nat) (extra : C2Prop.Env) (parent : List C2Prop.I32) (x : C2Prop.I32),
      onlyTmp extra →
      validForest parent n.toNat depth →
      0 ≤ x.toInt →
      x.toInt < n.toInt →
      depth x.toNat ≤ k →
      ∃ (extra' : C2Prop.Env) (parent' : List C2Prop.I32) (r : C2Prop.I32) (cost : Nat),
        C2Prop.ExecStmt
          (extra ++ [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)])
          (.whileLoop dsuCond dsuBody)
          (.normal (extra' ++ [("parent", .arrI32 parent'), ("n", .i32 n), ("x", .i32 r)]))
          cost ∧
        onlyTmp extra' ∧
        r.toInt = (dsuRoot parent x.toNat n.toNat : Int) := by
  have hNtoNat := i32_toInt_eq_toNat n hNLo
  intro k
  induction k with
  | zero =>
    intro extra parent x hET hF hxLo hxHi hk
    have hxToNat := i32_toInt_eq_toNat x hxLo
    have hxLt : x.toNat < n.toNat := by omega
    have hxLen : x.toNat < parent.length := by have := hF.1; omega
    have hSelf : parent[x.toNat].toNat = x.toNat := by
      by_cases hne : parent[x.toNat].toNat ≠ x.toNat
      · have := hF.2.2.2 x.toNat hxLen hxLt hne; omega
      · exact Classical.not_not.mp hne
    have hSelfVal : parent[x.toNat] = x := BitVec.eq_of_toNat_eq hSelf
    have hGetX : C2Prop.arrayGetChecked (.arrI32 parent) (.i32 x) = .ok (.i32 x) := by
      simp [C2Prop.arrayGetChecked, hxLo, show x.toInt.toNat = x.toNat by omega,
            hxLen, hSelfVal]
    refine ⟨extra, parent, x, 6, ?_, hET, ?_⟩
    · apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 5)
      · have hLkP := lookup_append_onlyTmp hET (k := "parent") (by decide) (by decide)
          [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)]
        have hLkX := lookup_append_onlyTmp hET (k := "x") (by decide) (by decide)
          [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)]
        simp [dsuCond, C2Prop.evalExpr, hLkP, hLkX, C2Prop.Env.lookup, hGetX,
              C2Prop.boolToI32, bind, Except.bind]
      · rfl
    · have := dsuRoot_root_eq parent x.toNat ⟨hxLen, hSelf⟩ n.toNat
      omega
  | succ k ih =>
    intro extra parent x hET hF hxLo hxHi hk
    have hxToNat := i32_toInt_eq_toNat x hxLo
    have hxLt : x.toNat < n.toNat := by omega
    have hxLen : x.toNat < parent.length := by have := hF.1; omega
    let p : C2Prop.I32 := parent[x.toNat]
    have hGetX : C2Prop.arrayGetChecked (.arrI32 parent) (.i32 x) = .ok (.i32 p) := by
      simp [C2Prop.arrayGetChecked, hxLo, show x.toInt.toNat = x.toNat by omega,
            hxLen, p]
    by_cases hSelf : p = x
    · have hSelfNat : parent[x.toNat].toNat = x.toNat := congrArg BitVec.toNat hSelf
      refine ⟨extra, parent, x, 6, ?_, hET, ?_⟩
      · apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 5)
        · have hLkP := lookup_append_onlyTmp hET (k := "parent") (by decide) (by decide)
            [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)]
          have hLkX := lookup_append_onlyTmp hET (k := "x") (by decide) (by decide)
            [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)]
          simp [dsuCond, C2Prop.evalExpr, hLkP, hLkX, C2Prop.Env.lookup, hGetX,
                hSelf, C2Prop.boolToI32, bind, Except.bind]
        · rfl
      · have := dsuRoot_root_eq parent x.toNat ⟨hxLen, hSelfNat⟩ n.toNat
        omega
    · have hpNeNat : p.toNat ≠ x.toNat := fun h => hSelf (BitVec.eq_of_toNat_eq h)
      have hpBnd : 0 ≤ p.toInt ∧ p.toInt < n.toNat := hF.2.2.1 x.toNat hxLen hxLt
      have hpToNat := i32_toInt_eq_toNat p hpBnd.1
      have hpLt : p.toNat < n.toNat := by omega
      have hpLen : p.toNat < parent.length := by have := hF.1; omega
      let gp : C2Prop.I32 := parent[p.toNat]
      have hGetP : C2Prop.arrayGetChecked (.arrI32 parent) (.i32 p) = .ok (.i32 gp) := by
        simp [C2Prop.arrayGetChecked, hpBnd.1, show p.toInt.toNat = p.toNat by omega, hpLen, gp]
      let parent1 : List C2Prop.I32 := parent.set x.toNat gp
      have hSet : C2Prop.arraySetChecked (.arrI32 parent) (.i32 x) (.i32 gp) = .ok (.arrI32 parent1) := by
        simp [C2Prop.arraySetChecked, hxLo, show x.toInt.toNat = x.toNat by omega,
              hxLen, parent1]
      have ⟨hF1, hRootEq⟩ := dsuRoot_path_halving_eq parent n.toNat depth hF x.toNat p.toNat gp
        hxLt hxLen rfl hpNeNat hpLt hpLen rfl
      have hgpBnd : 0 ≤ gp.toInt ∧ gp.toInt < n.toNat := hF.2.2.1 p.toNat hpLen hpLt
      have hgpToNat := i32_toInt_eq_toNat gp hgpBnd.1
      have hdpLt : depth p.toNat < depth x.toNat := hF.2.2.2 x.toNat hxLen hxLt hpNeNat
      have hdgLe : depth gp.toNat ≤ depth p.toNat := by
        by_cases hEq : gp.toNat = p.toNat
        · rw [hEq]; exact Nat.le_refl _
        · exact Nat.le_of_lt (hF.2.2.2 p.toNat hpLen hpLt hEq)
      let extra1 : C2Prop.Env := ("gp", .i32 gp) :: ("p", .i32 p) :: extra
      have hET1 : onlyTmp extra1 := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inr rfl
        · rcases List.mem_cons.mp hq' with rfl | hq''
          · exact Or.inl rfl
          · exact hET q hq''
      rcases ih extra1 parent1 gp hET1 hF1 hgpBnd.1 (by omega) (by omega) with
        ⟨extra', parent', r, costRest, hRest, hET', hPost⟩
      have hLkPar0 := lookup_append_onlyTmp hET (k := "parent") (by decide) (by decide)
        [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)]
      have hLkX0 := lookup_append_onlyTmp hET (k := "x") (by decide) (by decide)
        [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)]
      have hLkPar2 := lookup_append_onlyTmp hET1 (k := "parent") (by decide) (by decide)
        [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)]
      have hLkX2 := lookup_append_onlyTmp hET1 (k := "x") (by decide) (by decide)
        [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)]
      refine ⟨extra', parent', r, 5 + ((((4 + 4) + 4) + 2)) + costRest + 1, ?_, hET', ?_⟩
      · apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 1#32)
          (env1 := extra1 ++ [("parent", .arrI32 parent1), ("n", .i32 n), ("x", .i32 gp)])
        · simp [dsuCond, C2Prop.evalExpr, hLkPar0, hLkX0, C2Prop.Env.lookup, hGetX,
                show p.toInt ≠ x.toInt from fun h => hpNeNat (by omega),
                C2Prop.boolToI32, bind, Except.bind]
        · rfl
        · apply C2Prop.ExecStmt.seqNormal
            (env1 := extra1 ++ [("parent", .arrI32 parent1), ("n", .i32 n), ("x", .i32 x)])
          · apply C2Prop.ExecStmt.seqNormal
              (env1 := extra1 ++ [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)])
            · apply C2Prop.ExecStmt.seqNormal
                (env1 := ("p", .i32 p) :: extra ++ [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)])
              · apply C2Prop.ExecStmt.declSome (v := .i32 p) (c := 3)
                · simp [C2Prop.evalExpr, hLkPar0, hLkX0, C2Prop.Env.lookup, hGetX, bind, Except.bind]
                · rfl
              · apply C2Prop.ExecStmt.declSome (v := .i32 gp) (c := 3)
                · have hETp : onlyTmp (("p", .i32 p) :: extra) := by
                    intro q hq
                    rcases List.mem_cons.mp hq with rfl | hq'
                    · exact Or.inl rfl
                    · exact hET q hq'
                  have hLkPar1 := lookup_append_onlyTmp hETp (k := "parent") (by decide) (by decide)
                    [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)]
                  simp [C2Prop.evalExpr, hLkPar0, C2Prop.Env.lookup, hGetP, bind, Except.bind]
                · rfl
            · apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 parent) (idxVal := .i32 x)
                (rhsVal := .i32 gp) (arrVal' := .arrI32 parent1) (ci := 1) (cr := 1)
              · exact hLkPar2
              · simp [C2Prop.evalExpr, hLkX2, C2Prop.Env.lookup]
              · simp [C2Prop.evalExpr, extra1, C2Prop.Env.lookup]
              · exact hSet
              · exact update_append_onlyTmp hET1 (by decide) (by decide) _ _ _ (by rfl)
          · apply C2Prop.ExecStmt.assign (v := .i32 gp) (c := 1)
            · simp [C2Prop.evalExpr, extra1, C2Prop.Env.lookup]
            · exact update_append_onlyTmp hET1 (by decide) (by decide) _ _ _ (by rfl)
        · exact hRest
      · rw [hPost, hRootEq]

theorem verified : C2Prop.Generated.obligation := by
  intro parent n x hPre
  rcases hPre with ⟨hNLo, hNHi, hxLo, hxHi, hBnd, ⟨depth, hDBnd, hDDec⟩⟩
  have hNtoNat := i32_toInt_eq_toNat n hNLo
  have hxToNat := i32_toInt_eq_toNat x hxLo
  have hF : validForest parent n.toNat depth := ⟨by omega, hDBnd, fun k hkLen hk => by
    have := hBnd k hkLen hk; omega, hDDec⟩
  rcases dsu_loop n depth hNLo n.toNat [] parent x
    (by intro q hq; nomatch hq) hF hxLo hxHi (Nat.le_of_lt (hDBnd x.toNat (by omega))) with
    ⟨extra', parent', r, cost, hLoop, hET', hPost⟩
  refine ⟨.i32 r, (cost + (1 + 1)), ?_, ?_⟩
  · apply C2Prop.Exec.call (env := [("parent", .arrI32 parent), ("n", .i32 n), ("x", .i32 x)])
    · rfl
    · apply C2Prop.ExecStmt.seqNormal
        (env1 := extra' ++ [("parent", .arrI32 parent'), ("n", .i32 n), ("x", .i32 r)])
      · exact hLoop
      · apply C2Prop.ExecStmt.ret (v := .i32 r) (c := 1)
        have hLkX := lookup_append_onlyTmp hET' (k := "x") (by decide) (by decide)
          [("parent", .arrI32 parent'), ("n", .i32 n), ("x", .i32 r)]
        simp [C2Prop.evalExpr, hLkX, C2Prop.Env.lookup]
    · rfl
  · simp [C2Prop.Val.toBitVec, dsu_findSpec, hPost]
