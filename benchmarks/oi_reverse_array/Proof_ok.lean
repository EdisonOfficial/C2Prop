import C2Prop
import Spec
import Generated

private def revCond : C2Prop.CExpr :=
  .lt (.var "l") (.var "r")

private def revBody : C2Prop.CStmt :=
  .seq
    (.seq
      (.seq
        (.seq
          (.decl .i32 "tmp" (some (.index "a" (.var "l"))))
          (.arrayAssign "a" (.var "l") (.index "a" (.var "r"))))
        (.arrayAssign "a" (.var "r") (.var "tmp")))
      (.assign "l" (.add (.var "l") (.litI32 1#32))))
    (.assign "r" (.sub (.var "r") (.litI32 1#32)))

private theorem i32_ofInt_toInt (x : Int) (hLo : (-2147483648 : Int) ≤ x) (hHi : x ≤ 2147483647) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  simp only [show (2 ^ 32 : Nat) = 4294967296 by decide,
             show ((4294967296 : Nat) : Int) = 4294967296 by rfl]
  split <;> omega

private theorem i32_toInt_eq_toNat (x : C2Prop.I32) (h : 0 ≤ x.toInt) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_msb_cond] at h ⊢
  split at h
  · have := x.isLt; omega
  · simp_all

private theorem i32_add_ok (a b : C2Prop.I32)
    (hLo : (-2147483648 : Int) ≤ a.toInt + b.toInt) (hHi : a.toInt + b.toInt ≤ 2147483647) :
    C2Prop.i32AddChecked a b = .ok (.i32 (BitVec.ofInt 32 (a.toInt + b.toInt))) := by
  have hr : C2Prop.inI32Range (a.toInt + b.toInt) = true := by
    unfold C2Prop.inI32Range C2Prop.I32_MIN C2Prop.I32_MAX
    exact decide_eq_true ⟨hLo, hHi⟩
  simp [C2Prop.i32AddChecked, hr]

private theorem i32_sub_ok (a b : C2Prop.I32)
    (hLo : (-2147483648 : Int) ≤ a.toInt - b.toInt) (hHi : a.toInt - b.toInt ≤ 2147483647) :
    C2Prop.i32SubChecked a b = .ok (.i32 (BitVec.ofInt 32 (a.toInt - b.toInt))) := by
  have hr : C2Prop.inI32Range (a.toInt - b.toInt) = true := by
    unfold C2Prop.inI32Range C2Prop.I32_MIN C2Prop.I32_MAX
    exact decide_eq_true ⟨hLo, hHi⟩
  simp [C2Prop.i32SubChecked, hr]

private def onlyTmp (e : C2Prop.Env) : Prop :=
  ∀ p ∈ e, p.1 = "tmp"

private theorem lookup_append_onlyTmp {e : C2Prop.Env} (he : onlyTmp e) {k : String}
    (hk : k ≠ "tmp") (rest : C2Prop.Env) :
    C2Prop.Env.lookup (e ++ rest) k = C2Prop.Env.lookup rest k := by
  induction e with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : hd.1 = "tmp" := he hd (by simp)
    have htl : onlyTmp tl := fun p hp => he p (by simp [hp])
    have hne : (hd.1 == k) = false := by rw [hhd]; exact beq_false_of_ne (Ne.symm hk)
    simp only [List.cons_append, C2Prop.Env.lookup, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih htl

private theorem update_append_onlyTmp {e : C2Prop.Env} (he : onlyTmp e) {k : String}
    (hk : k ≠ "tmp") (rest rest' : C2Prop.Env) (v : C2Prop.Val)
    (hUpd : C2Prop.Env.update rest k v = .ok rest') :
    C2Prop.Env.update (e ++ rest) k v = .ok (e ++ rest') := by
  induction e with
  | nil => exact hUpd
  | cons hd tl ih =>
    have hhd : hd.1 = "tmp" := he hd (by simp)
    have htl : onlyTmp tl := fun p hp => he p (by simp [hp])
    have hne : (hd.1 == k) = false := by rw [hhd]; exact beq_false_of_ne (Ne.symm hk)
    simp only [List.cons_append, C2Prop.Env.update, hne, Bool.false_eq_true, ↓reduceIte,
               ih htl, bind, Except.bind]

private theorem rev_loop (a0 : List C2Prop.I32) (n : C2Prop.I32)
    (hNLo : 0 ≤ n.toInt) (hNHi : n.toInt ≤ a0.length) :
    ∀ (k : Nat) (extra : C2Prop.Env) (a : List C2Prop.I32) (l r : C2Prop.I32),
      onlyTmp extra →
      a.length = a0.length →
      0 ≤ l.toInt →
      l.toInt + r.toInt = n.toInt - 1 →
      r.toInt < n.toInt →
      r.toInt.toNat - l.toInt.toNat ≤ k →
      (∀ (i : Nat) (h1 : i < a.length) (h2 : n.toNat - 1 - i < a0.length),
        (i < l.toNat ∨ r.toNat < i) → i < n.toNat → a[i] = a0[n.toNat - 1 - i]) →
      (∀ (i : Nat) (h1 : i < a.length) (h2 : i < a0.length),
        l.toNat ≤ i → i ≤ r.toNat → a[i] = a0[i]) →
      (∀ (i : Nat) (h1 : i < a.length) (h2 : i < a0.length),
        n.toNat ≤ i → a[i] = a0[i]) →
      ∃ (extra' : C2Prop.Env) (a' : List C2Prop.I32) (l' r' : C2Prop.I32) (cost : Nat),
        C2Prop.ExecStmt
          (extra ++ [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a), ("n", .i32 n)])
          (.whileLoop revCond revBody)
          (.normal (extra' ++ [("r", .i32 r'), ("l", .i32 l'), ("a", .arrI32 a'), ("n", .i32 n)]))
          cost ∧
        onlyTmp extra' ∧
        a'.length = a0.length ∧
        (∀ (i : Nat) (h1 : i < a'.length) (h2 : n.toNat - 1 - i < a0.length),
          i < n.toNat → a'[i] = a0[n.toNat - 1 - i]) ∧
        (∀ (i : Nat) (h1 : i < a'.length) (h2 : i < a0.length),
          n.toNat ≤ i → a'[i] = a0[i]) := by
  have h1Int : (1#32 : C2Prop.I32).toInt = 1 := rfl
  have hNtoNat : n.toInt = (n.toNat : Int) := i32_toInt_eq_toNat n hNLo
  intro k
  induction k with
  | zero =>
    intro extra a l r hET hLen hLLo hSum hRLt hk hRev hMid hTail
    have hLtoNat : l.toInt = (l.toNat : Int) := i32_toInt_eq_toNat l hLLo
    have hNotLt : ¬ (l.toInt < r.toInt) := by omega
    refine ⟨extra, a, l, r, 4, ?_, hET, hLen, ?_, hTail⟩
    · apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 3)
      · have hLkL := lookup_append_onlyTmp hET (k := "l") (by decide)
          [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a), ("n", .i32 n)]
        have hLkR := lookup_append_onlyTmp hET (k := "r") (by decide)
          [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a), ("n", .i32 n)]
        simp [revCond, C2Prop.evalExpr, hLkL, hLkR, C2Prop.Env.lookup,
              C2Prop.boolToI32, hNotLt, bind, Except.bind]
      · rfl
    · intro i h1 h2 hiN
      by_cases hIn : i < l.toNat ∨ r.toNat < i
      · exact hRev i h1 h2 hIn hiN
      · have hRNonneg : 0 ≤ r.toInt := by omega
        have hRtoNat : r.toInt = (r.toNat : Int) := i32_toInt_eq_toNat r hRNonneg
        have hIdx : n.toNat - 1 - i = i := by omega
        have hm := hMid i h1 (by omega) (by omega) (by omega)
        simpa [hIdx] using hm
  | succ k ih =>
    intro extra a l r hET hLen hLLo hSum hRLt hk hRev hMid hTail
    have hLtoNat : l.toInt = (l.toNat : Int) := i32_toInt_eq_toNat l hLLo
    by_cases hLt : l.toInt < r.toInt
    · have hRNonneg : 0 ≤ r.toInt := by omega
      have hRtoNat : r.toInt = (r.toNat : Int) := i32_toInt_eq_toNat r hRNonneg
      have hLNat : l.toNat = l.toInt.toNat := by omega
      have hRNat : r.toNat = r.toInt.toNat := by omega
      have hLLtA : l.toNat < a.length := by omega
      have hRLtA : r.toNat < a.length := by omega
      have hLNeR : l.toNat ≠ r.toNat := by omega
      let al : C2Prop.I32 := a[l.toNat]
      let ar : C2Prop.I32 := a[r.toNat]
      let a1 : List C2Prop.I32 := a.set l.toNat ar
      let a2 : List C2Prop.I32 := a1.set r.toNat al
      let l1 : C2Prop.I32 := BitVec.ofInt 32 (l.toInt + 1)
      let r1 : C2Prop.I32 := BitVec.ofInt 32 (r.toInt - 1)
      have hRMax : r.toInt ≤ 2147483647 := by
        rw [BitVec.toInt_eq_msb_cond]
        have := r.isLt
        cases hm : r.msb
        · have := BitVec.msb_eq_false_iff_two_mul_lt.mp hm; simp; omega
        · simp; omega
      have hL1Int : l1.toInt = l.toInt + 1 := i32_ofInt_toInt _ (by omega) (by omega)
      have hR1Int : r1.toInt = r.toInt - 1 := i32_ofInt_toInt _ (by omega) (by omega)
      have hL1toNat : l1.toInt = (l1.toNat : Int) := i32_toInt_eq_toNat l1 (by omega)
      have hR1toNat : r1.toInt = (r1.toNat : Int) := i32_toInt_eq_toNat r1 (by omega)
      have hA1Len : a1.length = a.length := by simp [a1]
      have hA2Len : a2.length = a0.length := by simp [a2, hA1Len, hLen]
      have hGetL : C2Prop.arrayGetChecked (.arrI32 a) (.i32 l) = .ok (.i32 al) := by
        simp [C2Prop.arrayGetChecked, hLLo, al, hLNat, show l.toInt < a.length by omega]
      have hGetR : C2Prop.arrayGetChecked (.arrI32 a) (.i32 r) = .ok (.i32 ar) := by
        simp [C2Prop.arrayGetChecked, hRNonneg, ar, hRNat, show r.toInt < a.length by omega]
      have hSet1 : C2Prop.arraySetChecked (.arrI32 a) (.i32 l) (.i32 ar) = .ok (.arrI32 a1) := by
        simp [C2Prop.arraySetChecked, hLLo, a1, hLNat, show l.toInt < a.length by omega]
      have hSet2 : C2Prop.arraySetChecked (.arrI32 a1) (.i32 r) (.i32 al) = .ok (.arrI32 a2) := by
        simp [C2Prop.arraySetChecked, hRNonneg, a2, hRNat, show r.toInt < a1.length by omega]
      have hAddL : C2Prop.i32AddChecked l 1#32 = .ok (.i32 l1) := i32_add_ok l 1#32 (by omega) (by omega)
      have hSubR : C2Prop.i32SubChecked r 1#32 = .ok (.i32 r1) := i32_sub_ok r 1#32 (by omega) (by omega)
      have hRev2 : ∀ (i : Nat) (h1 : i < a2.length) (h2 : n.toNat - 1 - i < a0.length),
          (i < l1.toNat ∨ r1.toNat < i) → i < n.toNat → a2[i] = a0[n.toNat - 1 - i] := by
        intro i h1 h2 hIn hiN
        by_cases hIR : i = r.toNat
        · subst hIR
          have : a2[r.toNat] = al := by simp [a2, List.getElem_set_self]
          rw [this]
          have hm := hMid l.toNat hLLtA (by omega) (Nat.le_refl _) (by omega)
          have hIdx : n.toNat - 1 - r.toNat = l.toNat := by omega
          simpa [al, hIdx] using hm
        · by_cases hIL : i = l.toNat
          · subst hIL
            have : a2[l.toNat] = ar := by
              show (a1.set r.toNat al)[l.toNat] = ar
              rw [List.getElem_set_ne (Ne.symm hLNeR)]
              show (a.set l.toNat ar)[l.toNat] = ar
              rw [List.getElem_set_self]
            rw [this]
            have hm := hMid r.toNat hRLtA (by omega) (by omega) (Nat.le_refl _)
            have hIdx : n.toNat - 1 - l.toNat = r.toNat := by omega
            simpa [ar, hIdx] using hm
          · have : a2[i] = a[i] := by
              show (a1.set r.toNat al)[i] = a[i]
              rw [List.getElem_set_ne (Ne.symm hIR)]
              show (a.set l.toNat ar)[i] = a[i]
              rw [List.getElem_set_ne (Ne.symm hIL)]
            rw [this]
            exact hRev i (by omega) h2 (by omega) hiN
      have hMid2 : ∀ (i : Nat) (h1 : i < a2.length) (h2 : i < a0.length),
          l1.toNat ≤ i → i ≤ r1.toNat → a2[i] = a0[i] := by
        intro i h1 h2 hl hr
        have hIR : i ≠ r.toNat := by omega
        have hIL : i ≠ l.toNat := by omega
        have : a2[i] = a[i] := by
          show (a1.set r.toNat al)[i] = a[i]
          rw [List.getElem_set_ne (Ne.symm hIR)]
          show (a.set l.toNat ar)[i] = a[i]
          rw [List.getElem_set_ne (Ne.symm hIL)]
        rw [this]
        exact hMid i (by omega) h2 (by omega) (by omega)
      have hTail2 : ∀ (i : Nat) (h1 : i < a2.length) (h2 : i < a0.length),
          n.toNat ≤ i → a2[i] = a0[i] := by
        intro i h1 h2 hiN
        have hIR : i ≠ r.toNat := by omega
        have hIL : i ≠ l.toNat := by omega
        have : a2[i] = a[i] := by
          show (a1.set r.toNat al)[i] = a[i]
          rw [List.getElem_set_ne (Ne.symm hIR)]
          show (a.set l.toNat ar)[i] = a[i]
          rw [List.getElem_set_ne (Ne.symm hIL)]
        rw [this]
        exact hTail i (by omega) h2 hiN
      let extra1 : C2Prop.Env := ("tmp", .i32 al) :: extra
      have hET1 : onlyTmp extra1 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hET p hp'
      rcases ih extra1 a2 l1 r1 hET1 hA2Len (by omega) (by omega) (by omega) (by omega) hRev2 hMid2 hTail2 with
        ⟨extra', a', l', r', costRest, hRest, hET', hLen', hRev', hTail'⟩
      have hLkL0 := lookup_append_onlyTmp hET (k := "l") (by decide)
        [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkR0 := lookup_append_onlyTmp hET (k := "r") (by decide)
        [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkA0 := lookup_append_onlyTmp hET (k := "a") (by decide)
        [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkL1 := lookup_append_onlyTmp hET1 (k := "l") (by decide)
        [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkR1 := lookup_append_onlyTmp hET1 (k := "r") (by decide)
        [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkA1 := lookup_append_onlyTmp hET1 (k := "a") (by decide)
        [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkR2 := lookup_append_onlyTmp hET1 (k := "r") (by decide)
        [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a1), ("n", .i32 n)]
      have hLkA2 := lookup_append_onlyTmp hET1 (k := "a") (by decide)
        [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a1), ("n", .i32 n)]
      have hLkL3 := lookup_append_onlyTmp hET1 (k := "l") (by decide)
        [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a2), ("n", .i32 n)]
      have hLkR4 := lookup_append_onlyTmp hET1 (k := "r") (by decide)
        [("r", .i32 r), ("l", .i32 l1), ("a", .arrI32 a2), ("n", .i32 n)]
      refine ⟨extra', a', l', r', 3 + ((((4 + 6) + 4) + 4) + 4) + costRest + 1, ?_,
              hET', hLen', hRev', hTail'⟩
      apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 1#32)
        (env1 := extra1 ++ [("r", .i32 r1), ("l", .i32 l1), ("a", .arrI32 a2), ("n", .i32 n)])
      · simp [revCond, C2Prop.evalExpr, hLkL0, hLkR0, C2Prop.Env.lookup,
              C2Prop.boolToI32, hLt, bind, Except.bind]
      · rfl
      · apply C2Prop.ExecStmt.seqNormal
          (env1 := extra1 ++ [("r", .i32 r), ("l", .i32 l1), ("a", .arrI32 a2), ("n", .i32 n)])
        · apply C2Prop.ExecStmt.seqNormal
            (env1 := extra1 ++ [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a2), ("n", .i32 n)])
          · apply C2Prop.ExecStmt.seqNormal
              (env1 := extra1 ++ [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a1), ("n", .i32 n)])
            · apply C2Prop.ExecStmt.seqNormal
                (env1 := extra1 ++ [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a), ("n", .i32 n)])
              · apply C2Prop.ExecStmt.declSome (v := .i32 al) (c := 3)
                · simp [C2Prop.evalExpr, hLkA0, hLkL0, C2Prop.Env.lookup, hGetL, bind, Except.bind]
                · rfl
              · apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 a) (idxVal := .i32 l)
                  (rhsVal := .i32 ar) (arrVal' := .arrI32 a1) (ci := 1) (cr := 3)
                · exact hLkA1
                · simp [C2Prop.evalExpr, hLkL1, C2Prop.Env.lookup]
                · simp [C2Prop.evalExpr, hLkA1, hLkR1, C2Prop.Env.lookup, hGetR, bind, Except.bind]
                · exact hSet1
                · exact update_append_onlyTmp hET1 (by decide) _ _ _ (by rfl)
            · apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 a1) (idxVal := .i32 r)
                (rhsVal := .i32 al) (arrVal' := .arrI32 a2) (ci := 1) (cr := 1)
              · exact hLkA2
              · simp [C2Prop.evalExpr, hLkR2, C2Prop.Env.lookup]
              · simp [C2Prop.evalExpr, extra1, C2Prop.Env.lookup]
              · exact hSet2
              · exact update_append_onlyTmp hET1 (by decide) _ _ _ (by rfl)
          · apply C2Prop.ExecStmt.assign (v := .i32 l1) (c := 3)
            · simp [C2Prop.evalExpr, hLkL3, C2Prop.Env.lookup, hAddL, bind, Except.bind]
            · exact update_append_onlyTmp hET1 (by decide) _ _ _ (by rfl)
        · apply C2Prop.ExecStmt.assign (v := .i32 r1) (c := 3)
          · simp [C2Prop.evalExpr, hLkR4, C2Prop.Env.lookup, hSubR, bind, Except.bind]
          · exact update_append_onlyTmp hET1 (by decide) _ _ _ (by rfl)
      · exact hRest
    · refine ⟨extra, a, l, r, 4, ?_, hET, hLen, ?_, hTail⟩
      · apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 3)
        · have hLkL := lookup_append_onlyTmp hET (k := "l") (by decide)
            [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a), ("n", .i32 n)]
          have hLkR := lookup_append_onlyTmp hET (k := "r") (by decide)
            [("r", .i32 r), ("l", .i32 l), ("a", .arrI32 a), ("n", .i32 n)]
          simp [revCond, C2Prop.evalExpr, hLkL, hLkR, C2Prop.Env.lookup,
                C2Prop.boolToI32, hLt, bind, Except.bind]
        · rfl
      · intro i h1 h2 hiN
        by_cases hIn : i < l.toNat ∨ r.toNat < i
        · exact hRev i h1 h2 hIn hiN
        · have hRNonneg : 0 ≤ r.toInt := by omega
          have hRtoNat : r.toInt = (r.toNat : Int) := i32_toInt_eq_toNat r hRNonneg
          have hIdx : n.toNat - 1 - i = i := by omega
          have hm := hMid i h1 (by omega) (by omega) (by omega)
          simpa [hIdx] using hm

theorem verified : C2Prop.Generated.obligation := by
  intro a n hPre
  rcases hPre with ⟨hNLo, hNHi⟩
  have h0Int : (0#32 : C2Prop.I32).toInt = 0 := rfl
  have h1Int : (1#32 : C2Prop.I32).toInt = 1 := rfl
  have h0Nat : (0#32 : C2Prop.I32).toNat = 0 := rfl
  have hNMax : n.toInt ≤ 2147483647 := by
    rw [BitVec.toInt_eq_msb_cond]
    have := n.isLt
    split
    · omega
    · rename_i hm
      have hms := BitVec.msb_eq_false_iff_two_mul_lt.mp (Bool.eq_false_iff.mpr hm)
      omega
  let r0 : C2Prop.I32 := BitVec.ofInt 32 (n.toInt - 1)
  have hR0Int : r0.toInt = n.toInt - 1 := i32_ofInt_toInt _ (by omega) (by omega)
  have hSubN1 : C2Prop.i32SubChecked n 1#32 = .ok (.i32 r0) := i32_sub_ok n 1#32 (by omega) (by omega)
  have hNtoNat : n.toInt = (n.toNat : Int) := i32_toInt_eq_toNat n hNLo
  rcases rev_loop a n hNLo hNHi r0.toInt.toNat [] a 0#32 r0
    (by intro p hp; nomatch hp) rfl (by omega) (by omega) (by omega) (by omega)
    (by intro i _ _ hIn hiN
        by_cases hn0 : n.toNat = 0
        · omega
        · have hR0Nonneg : 0 ≤ r0.toInt := by omega
          have hR0toNat : r0.toInt = (r0.toNat : Int) := i32_toInt_eq_toNat r0 hR0Nonneg
          omega)
    (by intro i _ _ _ _; rfl)
    (by intro i _ _ _; rfl) with
    ⟨extra', a', l', r', cost, hLoop, hET', hLen', hRev', hTail'⟩
  refine ⟨extra' ++ [("r", .i32 r'), ("l", .i32 l'), ("a", .arrI32 a'), ("n", .i32 n)],
          (2 + 4) + cost, ?_, ?_⟩
  · apply C2Prop.ExecVoid.normalEnd (env := [("a", .arrI32 a), ("n", .i32 n)])
    · rfl
    · rfl
    · apply C2Prop.ExecStmt.seqNormal
        (env1 := [("r", .i32 r0), ("l", .i32 0#32), ("a", .arrI32 a), ("n", .i32 n)])
      · apply C2Prop.ExecStmt.seqNormal
          (env1 := [("l", .i32 0#32), ("a", .arrI32 a), ("n", .i32 n)])
        · apply C2Prop.ExecStmt.declSome (v := .i32 0#32) (c := 1)
          · rfl
          · rfl
        · apply C2Prop.ExecStmt.declSome (v := .i32 r0) (c := 3)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hSubN1, bind, Except.bind]
          · rfl
      · exact hLoop
  · refine ⟨a', ?_, hLen', hRev', hTail'⟩
    have hLkA := lookup_append_onlyTmp hET' (k := "a") (by decide)
      [("r", .i32 r'), ("l", .i32 l'), ("a", .arrI32 a'), ("n", .i32 n)]
    simpa [C2Prop.Env.lookup] using hLkA
