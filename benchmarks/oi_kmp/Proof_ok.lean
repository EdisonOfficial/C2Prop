import C2Prop
import Spec
import Generated

open C2Prop.Generated

private theorem i32_toInt_eq_toNat (x : C2Prop.I32) (h : 0 ≤ x.toInt) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_msb_cond] at h ⊢
  split at h
  · have := x.isLt; omega
  · simp_all

private theorem isBorder_zero (s : List C2Prop.I32) (i : Nat) :
    isBorder s i 0 :=
  ⟨Nat.zero_le i, fun _ _ _ ht => absurd ht (Nat.not_lt_zero _)⟩

private theorem isBorder_trans (s : List C2Prop.I32) (i j j' : Nat)
    (hjPos : 0 < j) (hji : isBorder s i j) (hjj' : isBorder s (j - 1) j')
    (hiLen : i < s.length) :
    isBorder s i j' := by
  rcases hji with ⟨hjiLe, hjiEq⟩
  rcases hjj' with ⟨hjj'Le, hjj'Eq⟩
  refine ⟨by omega, ?_⟩
  intro t ht1 ht2 htLt
  have hmidLen : j - 1 + 1 - j' + t < s.length := by omega
  have h1 : s[t]'ht1 = s[j - 1 + 1 - j' + t]'hmidLen :=
    hjj'Eq t ht1 hmidLen htLt
  have h2Idx : j - 1 + 1 - j' + t < j := by omega
  have h2Target : i + 1 - j + (j - 1 + 1 - j' + t) < s.length := by omega
  have h2 : s[j - 1 + 1 - j' + t]'hmidLen = s[i + 1 - j + (j - 1 + 1 - j' + t)]'h2Target :=
    hjiEq (j - 1 + 1 - j' + t) hmidLen h2Target h2Idx
  rw [h1, h2]
  congr 1; omega

private theorem isBorder_extend (s : List C2Prop.I32) (i j : Nat)
    (hiPos : 0 < i) (hiLen : i < s.length) (hjLen : j < s.length)
    (hB : isBorder s (i - 1) j) (hEq : s[i]'hiLen = s[j]'hjLen) :
    isBorder s i (j + 1) := by
  rcases hB with ⟨hBLe, hBEq⟩
  refine ⟨by omega, ?_⟩
  intro t ht1 ht2 htLt
  by_cases htj : t < j
  · have hIdx : i - 1 + 1 - j + t < s.length := by omega
    have h := hBEq t ht1 hIdx htj
    rw [h]; congr 1; omega
  · have htEq : t = j := by omega
    subst htEq
    calc s[t]'ht1 = s[i]'hiLen := hEq.symm
      _ = s[i + 1 - (t + 1) + t]'ht2 := by congr 1; omega

/-- Removing the final character of a nonempty border leaves a border of
    the previous prefix. Its next character must match the current one. -/
private theorem border_pred {s : List C2Prop.I32} {i k : Nat}
    (hi : i < s.length) (h : isBorder s i (k + 1)) :
    isBorder s (i - 1) k ∧ ∀ hk : k < s.length, s[i] = s[k] := by
  rcases h with ⟨hle, heq⟩
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · intro t ht _ htk
    rw [heq t ht (by omega) (by omega)]
    congr 1
    omega
  · intro hk
    symm
    rw [heq k hk (by omega) (by omega)]
    congr 1
    omega

/-- Any shorter border is also a border of the longer one. -/
private theorem border_nested {s : List C2Prop.I32} {i j k : Nat}
    (hi : i < s.length) (hj : isBorder s i j) (hk : isBorder s i k)
    (hlt : k < j) : isBorder s (j - 1) k := by
  rcases hj with ⟨hjLe, hjEq⟩
  refine ⟨by omega, ?_⟩
  intro t ht ht' htk
  have h := hjEq (j - 1 + 1 - k + t) ht' (by omega) (by omega)
  rw [hk.2 t ht (by omega) htk, h]
  congr 1
  omega

/-- If a border of length k+1 ends at i, k is still among the candidates
    at or below j. This bound survives every failure-link traversal. -/
private def candidatesBounded (s : List C2Prop.I32) (i j : Nat) : Prop :=
  ∀ k, isBorder s i (k + 1) → k ≤ j

private theorem fallback_bound {s : List C2Prop.I32} {i j next : Nat}
    (hi : i < s.length) (hj : j < s.length)
    (hB : isBorder s (i - 1) j) (hMax : candidatesBounded s i j)
    (hne : s[i] ≠ s[j]) (hNext : longestBorder s (j - 1) next) :
    candidatesBounded s i next := by
  intro k hk
  have hpred := border_pred hi hk
  have hlt : k < j := by
    have hle := hMax k hk
    have hne' : k ≠ j := by
      intro heq
      subst k
      exact hne (hpred.2 hj)
    omega
  exact hNext.2 k (border_nested (by omega) hB hpred.1 hlt)

private theorem longest_of_match {s : List C2Prop.I32} {i j : Nat}
    (h : isBorder s i (j + 1)) (hMax : candidatesBounded s i j) :
    longestBorder s i (j + 1) := by
  refine ⟨h, ?_⟩
  intro k hk
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => exact Nat.succ_le_succ (hMax k hk)

private def isTmpJ (k : String) : Prop := k = "j"
private def onlyTmpJ (extra : C2Prop.Env) : Prop := ∀ p ∈ extra, isTmpJ p.1

private theorem lookup_append_onlyTmpJ {extra tail : C2Prop.Env} {k : String}
    (hET : onlyTmpJ extra) (hk : ¬ isTmpJ k) :
    (extra ++ tail).lookup k = tail.lookup k := by
  induction extra with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : isTmpJ hd.1 := hET hd (List.mem_cons_self ..)
    have htl : onlyTmpJ tl := fun p hp => hET p (List.mem_cons_of_mem _ hp)
    have hne : (hd.1 == k) = false := beq_false_of_ne (fun heq => hk (heq ▸ hhd))
    simp only [List.cons_append, C2Prop.Env.lookup, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih htl

private theorem update_append_onlyTmpJ {extra tail tail' : C2Prop.Env} {k : String} {v : C2Prop.Val}
    (hET : onlyTmpJ extra) (hk : ¬ isTmpJ k) (hUpd : C2Prop.Env.update tail k v = .ok tail') :
    C2Prop.Env.update (extra ++ tail) k v = .ok (extra ++ tail') := by
  induction extra with
  | nil => exact hUpd
  | cons hd tl ih =>
    have hhd : isTmpJ hd.1 := hET hd (List.mem_cons_self ..)
    have htl : onlyTmpJ tl := fun p hp => hET p (List.mem_cons_of_mem _ hp)
    have hne : (hd.1 == k) = false := beq_false_of_ne (fun heq => hk (heq ▸ hhd))
    simp only [List.cons_append, C2Prop.Env.update, hne, Bool.false_eq_true, ↓reduceIte, ih htl, bind, Except.bind]

private def kmpInnerCond : C2Prop.CExpr :=
  .land (.gt (.var "j") (.litI32 (BitVec.ofInt 32 0)))
        (.ne (.index "s" (.var "i")) (.index "s" (.var "j")))

private def kmpInnerBody : C2Prop.CStmt :=
  .assign "j" (.index "pi" (.sub (.var "j") (.litI32 (BitVec.ofInt 32 1))))

private def kmpOuterCond : C2Prop.CExpr :=
  .lt (.var "i") (.var "n")

private def kmpOuterBody : C2Prop.CStmt :=
  .seq (.seq (.seq (.seq
    (.decl .i32 "j" (some (.index "pi" (.sub (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
    (.whileLoop kmpInnerCond kmpInnerBody))
    (.ite (.eq (.index "s" (.var "i")) (.index "s" (.var "j")))
      (.assign "j" (.add (.var "j") (.litI32 (BitVec.ofInt 32 1)))) .skip))
    (.arrayAssign "pi" (.var "i") (.var "j")))
    (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))

private def piInv (s pi : List C2Prop.I32) (upto : Nat) : Prop :=
  ∀ (k : Nat) (hk : k < pi.length), k < upto →
    0 ≤ pi[k].toInt ∧ pi[k].toInt ≤ k ∧ longestBorder s k pi[k].toNat

private theorem kmp_inner_loop
    (s pi : List C2Prop.I32) (n i : C2Prop.I32) (extra : C2Prop.Env)
    (hET : onlyTmpJ extra)
    (hiPos : 0 < i.toNat) (hiLtN : i.toNat < n.toNat) (hiLtS : i.toNat < s.length)
    (hiLtPi : i.toNat < pi.length) (hiLo : 0 ≤ i.toInt) (hiMax : i.toInt ≤ 1000000000)
    (hInv : piInv s pi i.toNat) :
    ∀ (fuel : Nat) (j : C2Prop.I32),
      0 ≤ j.toInt → j.toInt ≤ i.toInt - 1 → j.toNat ≤ fuel →
      isBorder s (i.toNat - 1) j.toNat →
      candidatesBounded s i.toNat j.toNat →
      ∃ j' cost,
        C2Prop.ExecStmt
          (("j", .i32 j) :: extra ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi), ("n", .i32 n)])
          (.whileLoop kmpInnerCond kmpInnerBody)
          (.normal (("j", .i32 j') :: extra ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi), ("n", .i32 n)]))
          cost ∧
        0 ≤ j'.toInt ∧ j'.toInt ≤ i.toInt - 1 ∧
        isBorder s (i.toNat - 1) j'.toNat ∧
        candidatesBounded s i.toNat j'.toNat ∧
        (j'.toNat = 0 ∨ ∀ (h1 : i.toNat < s.length) (h2 : j'.toNat < s.length), s[i.toNat]'h1 = s[j'.toNat]'h2) := by
  intro fuel
  have h1Int : (BitVec.ofInt 32 1).toInt = 1 := by decide
  have h0Int : (BitVec.ofInt 32 0).toInt = 0 := by decide
  have hLkS : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "s" = some (.arrI32 s) := by
    rw [lookup_append_onlyTmpJ hET (by simp [isTmpJ])]; rfl
  have hLkPi : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "pi" = some (.arrI32 pi) := by
    rw [lookup_append_onlyTmpJ hET (by simp [isTmpJ])]; rfl
  have hLkI : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "i" = some (.i32 i) := by
    rw [lookup_append_onlyTmpJ hET (by simp [isTmpJ])]; rfl
  have hiToNat := i32_toInt_eq_toNat i hiLo
  have hGetSI : C2Prop.arrayGetChecked (.arrI32 s) (.i32 i) = .ok (.i32 s[i.toNat]) := by
    simp [C2Prop.arrayGetChecked, hiLo, show i.toInt.toNat = i.toNat by omega, hiLtS]
  induction fuel with
  | zero =>
    intro j hjLo hjHi hFuel hjB hMax
    have hj0 : j.toInt = 0 := by
      have := i32_toInt_eq_toNat j hjLo; omega
    refine ⟨j, 3 + 1 + 1, ?_, hjLo, hjHi, hjB, hMax, Or.inl (by
      have := i32_toInt_eq_toNat j hjLo; omega)⟩
    apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 3 + 1)
    · dsimp only [kmpInnerCond, C2Prop.evalExpr, bind, Except.bind]
      simp [C2Prop.Env.lookup, hj0, C2Prop.boolToI32, C2Prop.Val.isTruthy]
    · rfl
  | succ k ih =>
    intro j hjLo hjHi hFuel hjB hMax
    have hjToNat := i32_toInt_eq_toNat j hjLo
    by_cases hjPos : 0 < j.toInt
    · have hjLtS : j.toNat < s.length := by omega
      have hGetSJ : C2Prop.arrayGetChecked (.arrI32 s) (.i32 j) = .ok (.i32 s[j.toNat]) := by
        simp [C2Prop.arrayGetChecked, hjLo, show j.toInt.toNat = j.toNat by omega, hjLtS]
      by_cases hEqSJ : s[i.toNat] = s[j.toNat]
      · refine ⟨j, (3 + 7 + 1) + 1, ?_, hjLo, hjHi, hjB, hMax, Or.inr (fun _ _ => hEqSJ)⟩
        apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 3 + 7 + 1)
        · dsimp only [kmpInnerCond, C2Prop.evalExpr, bind, Except.bind]
          simp [C2Prop.Env.lookup, hLkS, hLkI, hjPos, hGetSI, hGetSJ, hEqSJ,
                C2Prop.boolToI32, C2Prop.Val.isTruthy]
        · rfl
      · have hNe : s[i.toNat] ≠ s[j.toNat] := hEqSJ
        let jm1 : C2Prop.I32 := BitVec.ofInt 32 (j.toInt - 1)
        have hjm1Int : jm1.toInt = j.toInt - 1 := by
          simp only [jm1, BitVec.toInt_ofInt]
          exact Int.bmod_eq_of_le (by omega) (by omega)
        have hjm1Rng : C2Prop.inI32Range (j.toInt - 1) = true := by
          simp [C2Prop.inI32Range, C2Prop.I32_MIN, C2Prop.I32_MAX]; exact decide_eq_true ⟨by omega, by omega⟩
        have hjm1Nat : jm1.toNat = j.toNat - 1 := by
          have := i32_toInt_eq_toNat jm1 (by omega); omega
        have hSub : C2Prop.i32SubChecked j (BitVec.ofInt 32 1) = .ok (.i32 jm1) := by
          simp [C2Prop.i32SubChecked, hjm1Rng, jm1]
        have hjm1LtPi : jm1.toNat < pi.length := by omega
        have hGetPi : C2Prop.arrayGetChecked (.arrI32 pi) (.i32 jm1) = .ok (.i32 pi[jm1.toNat]) := by
          simp [C2Prop.arrayGetChecked, show 0 ≤ jm1.toInt by omega,
                show jm1.toInt.toNat = jm1.toNat by omega, hjm1LtPi]
        have hNextInv := hInv jm1.toNat hjm1LtPi (by omega)
        let jNext : C2Prop.I32 := pi[jm1.toNat]
        have hjNextToNat := i32_toInt_eq_toNat jNext hNextInv.1
        have hjNextNatLt : jNext.toNat < j.toNat := by
          have hle : jNext.toInt ≤ (jm1.toNat : Int) := hNextInv.2.1
          omega
        have hNext : longestBorder s (j.toNat - 1) jNext.toNat := by
          dsimp only [jNext]
          simpa [hjm1Nat] using hNextInv.2.2
        have hjNextB : isBorder s (i.toNat - 1) jNext.toNat :=
          isBorder_trans s (i.toNat - 1) j.toNat jNext.toNat (by omega) hjB
            hNext.1 (by omega)
        have hMaxNext := fallback_bound hiLtS hjLtS hjB hMax hNe hNext
        rcases ih jNext hNextInv.1 (by omega) (by omega) hjNextB hMaxNext with
          ⟨j', costRest, hRest, hj'Lo, hj'Hi, hj'B, hMax', hj'Done⟩
        refine ⟨j', (3 + 7 + 1) + (5 + 1) + costRest + 1, ?_, hj'Lo, hj'Hi, hj'B, hMax', hj'Done⟩
        apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 1#32)
          (env1 := ("j", .i32 jNext) :: extra ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi), ("n", .i32 n)])
        · dsimp only [kmpInnerCond, C2Prop.evalExpr, bind, Except.bind]
          have hlnS : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "s" = some (.arrI32 s) := hLkS
          have hlnI : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "i" = some (.i32 i) := hLkI
          simp [C2Prop.Env.lookup, hlnS, hlnI, hjPos, hGetSI, hGetSJ, show s[i.toNat].toInt ≠ s[j.toNat].toInt from fun h => hNe (BitVec.eq_of_toInt_eq h), C2Prop.boolToI32, C2Prop.Val.isTruthy]
        · rfl
        · apply C2Prop.ExecStmt.assign (v := .i32 jNext) (c := 5)
          · dsimp only [kmpInnerBody, C2Prop.evalExpr, bind, Except.bind]
            have hlnPi : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "pi" = some (.arrI32 pi) := hLkPi
            simp [C2Prop.Env.lookup, hlnPi, show C2Prop.i32SubChecked j 1#32 = .ok (.i32 jm1) from hSub, hGetPi, jNext]
          · rfl
        · exact hRest

    · have hj0 : j.toInt = 0 := by omega
      refine ⟨j, (3 + 1) + 1, ?_, hjLo, hjHi, hjB, hMax, Or.inl (by omega)⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 3 + 1)
      · dsimp only [kmpInnerCond, C2Prop.evalExpr, bind, Except.bind]
        simp [C2Prop.Env.lookup, hj0, C2Prop.boolToI32, C2Prop.Val.isTruthy]
      · rfl

private theorem kmp_outer_loop
    (s pi0 : List C2Prop.I32) (n : C2Prop.I32)
    (hNPos : 0 < n.toInt) (hNLeS : n.toInt ≤ s.length)
    (hNLePi : n.toInt ≤ pi0.length) (hNMax : n.toInt ≤ 1000000000) :
    ∀ (k : Nat) (extra : C2Prop.Env) (pi : List C2Prop.I32) (i : C2Prop.I32),
      onlyTmpJ extra →
      pi.length = pi0.length →
      1 ≤ i.toInt → i.toInt ≤ n.toInt → n.toNat - i.toNat ≤ k →
      piInv s pi i.toNat →
      (∀ (t : Nat) (h1 : t < pi.length) (h2 : t < pi0.length), n.toNat ≤ t → pi[t] = pi0[t]) →
      ∃ extra' pi' i' cost,
        C2Prop.ExecStmt
          (extra ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi), ("n", .i32 n)])
          (.whileLoop kmpOuterCond kmpOuterBody)
          (.normal (extra' ++ [("i", .i32 i'), ("s", .arrI32 s), ("pi", .arrI32 pi'), ("n", .i32 n)]))
          cost ∧
        onlyTmpJ extra' ∧
        pi'.length = pi0.length ∧
        piInv s pi' n.toNat ∧
        (∀ (t : Nat) (h1 : t < pi'.length) (h2 : t < pi0.length), n.toNat ≤ t → pi'[t] = pi0[t]) := by
  have h1Int : (BitVec.ofInt 32 1).toInt = 1 := by decide
  have hNtoNat := i32_toInt_eq_toNat n (by omega)
  intro k
  induction k with
  | zero =>
    intro extra pi i hET hLen hiLo hiHi hk hInv hTail
    have hiToNat := i32_toInt_eq_toNat i (by omega)
    have hiEq : i.toNat = n.toNat := by omega
    have hLkN : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "n" = some (.i32 n) := by
      rw [lookup_append_onlyTmpJ hET (by simp [isTmpJ])]; rfl
    have hLkI : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "i" = some (.i32 i) := by
      rw [lookup_append_onlyTmpJ hET (by simp [isTmpJ])]; rfl
    refine ⟨extra, pi, i, 3 + 1, ?_, hET, hLen, by simpa [hiEq] using hInv, hTail⟩
    apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 3)
    · dsimp only [kmpOuterCond, C2Prop.evalExpr, bind, Except.bind]
      simp [hLkI, hLkN, show ¬ i.toInt < n.toInt by omega, C2Prop.boolToI32]
    · rfl
  | succ m ih =>
    intro extra pi i hET hLen hiLo hiHi hk hInv hTail
    have hiToNat := i32_toInt_eq_toNat i (by omega)
    have hLkS : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "s" = some (.arrI32 s) := by
      rw [lookup_append_onlyTmpJ hET (by simp [isTmpJ])]; rfl
    have hLkPi : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "pi" = some (.arrI32 pi) := by
      rw [lookup_append_onlyTmpJ hET (by simp [isTmpJ])]; rfl
    have hLkN : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "n" = some (.i32 n) := by
      rw [lookup_append_onlyTmpJ hET (by simp [isTmpJ])]; rfl
    have hLkI : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "i" = some (.i32 i) := by
      rw [lookup_append_onlyTmpJ hET (by simp [isTmpJ])]; rfl
    by_cases hLt : i.toInt < n.toInt
    · have hiLtN : i.toNat < n.toNat := by omega
      have hiLtS : i.toNat < s.length := by omega
      have hiLtPi : i.toNat < pi.length := by omega
      let im1 : C2Prop.I32 := BitVec.ofInt 32 (i.toInt - 1)
      have him1Int : im1.toInt = i.toInt - 1 := by
        simp only [im1, BitVec.toInt_ofInt]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      have him1Nat : im1.toNat = i.toNat - 1 := by
        have := i32_toInt_eq_toNat im1 (by omega); omega
      have him1Rng : C2Prop.inI32Range (i.toInt - 1) = true := by
        simp [C2Prop.inI32Range, C2Prop.I32_MIN, C2Prop.I32_MAX]; exact decide_eq_true ⟨by omega, by omega⟩
      have hSubI : C2Prop.i32SubChecked i (BitVec.ofInt 32 1) = .ok (.i32 im1) := by
        simp [C2Prop.i32SubChecked, him1Rng, im1]
      have him1LtPi : im1.toNat < pi.length := by omega
      have hGetPiIm1 : C2Prop.arrayGetChecked (.arrI32 pi) (.i32 im1) = .ok (.i32 pi[im1.toNat]) := by
        simp [C2Prop.arrayGetChecked, show 0 ≤ im1.toInt by omega,
              show im1.toInt.toNat = im1.toNat by omega, him1LtPi]
      let j0 : C2Prop.I32 := pi[im1.toNat]
      have hj0Inv := hInv im1.toNat him1LtPi (by omega)
      have hj0Max : longestBorder s (i.toNat - 1) j0.toNat := by
        dsimp only [j0]
        simpa [him1Nat] using hj0Inv.2.2
      have hBound0 : candidatesBounded s i.toNat j0.toNat :=
        fun k hk => hj0Max.2 k (border_pred hiLtS hk).1
      rcases kmp_inner_loop s pi n i extra hET (by omega) hiLtN hiLtS hiLtPi (by omega) (by omega) hInv
          j0.toNat j0 hj0Inv.1 (by have : j0.toInt ≤ (im1.toNat : Int) := hj0Inv.2.1; omega)
          (Nat.le_refl _) hj0Max.1 hBound0 with
        ⟨j1, cInner, hInner, hj1Lo, hj1Hi, hj1B, hMax1, hj1Done⟩
      have hj1ToNat := i32_toInt_eq_toNat j1 hj1Lo
      have hj1LtS : j1.toNat < s.length := by omega
      have hGetSI : C2Prop.arrayGetChecked (.arrI32 s) (.i32 i) = .ok (.i32 s[i.toNat]) := by
        simp [C2Prop.arrayGetChecked, show 0 ≤ i.toInt by omega,
              show i.toInt.toNat = i.toNat by omega, hiLtS]
      have hGetSJ1 : C2Prop.arrayGetChecked (.arrI32 s) (.i32 j1) = .ok (.i32 s[j1.toNat]) := by
        simp [C2Prop.arrayGetChecked, hj1Lo, show j1.toInt.toNat = j1.toNat by omega, hj1LtS]
      have ⟨j2, cIf, hj2Lo, hj2Hi, hj2B, hIf⟩ :
          ∃ j2 cIf,
            0 ≤ j2.toInt ∧ j2.toInt ≤ i.toInt ∧ longestBorder s i.toNat j2.toNat ∧
            C2Prop.ExecStmt
              (("j", .i32 j1) :: extra ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi), ("n", .i32 n)])
              (.ite (.eq (.index "s" (.var "i")) (.index "s" (.var "j")))
                (.assign "j" (.add (.var "j") (.litI32 (BitVec.ofInt 32 1)))) .skip)
              (.normal (("j", .i32 j2) :: extra ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi), ("n", .i32 n)]))
              cIf := by
        by_cases hEqS : s[i.toNat] = s[j1.toNat]
        · let j2 : C2Prop.I32 := BitVec.ofInt 32 (j1.toInt + 1)
          have hj2Int : j2.toInt = j1.toInt + 1 := by
            simp only [j2, BitVec.toInt_ofInt]
            exact Int.bmod_eq_of_le (by omega) (by omega)
          have hj2Nat : j2.toNat = j1.toNat + 1 := by
            have := i32_toInt_eq_toNat j2 (by omega); omega
          have hj2Rng : C2Prop.inI32Range (j1.toInt + 1) = true := by
            simp [C2Prop.inI32Range, C2Prop.I32_MIN, C2Prop.I32_MAX]; exact decide_eq_true ⟨by omega, by omega⟩
          have hAddJ : C2Prop.i32AddChecked j1 (BitVec.ofInt 32 1) = .ok (.i32 j2) := by
            simp [C2Prop.i32AddChecked, hj2Rng, j2]
          refine ⟨j2, 7 + 4 + 1, by omega, by omega, ?_, ?_⟩
          · rw [hj2Nat]
            exact longest_of_match
              (isBorder_extend s i.toNat j1.toNat (by omega) hiLtS hj1LtS hj1B hEqS) hMax1
          · apply C2Prop.ExecStmt.iteTrue (v := .i32 1#32) (c1 := 7) (c2 := 4)
            · dsimp only [C2Prop.evalExpr, bind, Except.bind]
              have hlnS : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "s" = some (.arrI32 s) := hLkS
              have hlnI : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "i" = some (.i32 i) := hLkI
              simp [C2Prop.Env.lookup, hlnS, hlnI, hGetSI, hGetSJ1, hEqS, C2Prop.boolToI32]
            · rfl
            · apply C2Prop.ExecStmt.assign (v := .i32 j2) (c := 3)
              · dsimp only [C2Prop.evalExpr, bind, Except.bind]
                simp [C2Prop.Env.lookup, show C2Prop.i32AddChecked j1 1#32 = .ok (.i32 j2) from hAddJ]
              · rfl
        · have hj1Zero : j1.toNat = 0 := by
            rcases hj1Done with hz | heq
            · exact hz
            · exact absurd (heq hiLtS hj1LtS) hEqS
          refine ⟨j1, 7 + 0 + 1, hj1Lo, by omega, ?_, ?_⟩
          · refine ⟨by rw [hj1Zero]; exact isBorder_zero s i.toNat, ?_⟩
            intro len hlen
            cases len with
            | zero => exact Nat.zero_le _
            | succ k =>
              have hk := hMax1 k hlen
              have heq : k = j1.toNat := by omega
              subst k
              exact (hEqS ((border_pred hiLtS hlen).2 hj1LtS)).elim
          · apply C2Prop.ExecStmt.iteFalse (v := .i32 0#32) (c1 := 7) (c2 := 0)
            · dsimp only [C2Prop.evalExpr, bind, Except.bind]
              have hlnS : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "s" = some (.arrI32 s) := hLkS
              have hlnI : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi), ("n", C2Prop.Val.i32 n)]).lookup "i" = some (.i32 i) := hLkI
              simp [C2Prop.Env.lookup, hlnS, hlnI, hGetSI, hGetSJ1, show s[i.toNat].toInt ≠ s[j1.toNat].toInt from fun h => hEqS (BitVec.eq_of_toInt_eq h), C2Prop.boolToI32]
            · rfl
            · exact C2Prop.ExecStmt.skip
      let pi1 : List C2Prop.I32 := pi.set i.toNat j2
      have hSetPi : C2Prop.arraySetChecked (.arrI32 pi) (.i32 i) (.i32 j2) = .ok (.arrI32 pi1) := by
        simp [C2Prop.arraySetChecked, show 0 ≤ i.toInt by omega,
              show i.toInt.toNat = i.toNat by omega, hiLtPi, pi1]
      have hLen1 : pi1.length = pi0.length := by simp [pi1, hLen]
      let i1 : C2Prop.I32 := BitVec.ofInt 32 (i.toInt + 1)
      have hi1Int : i1.toInt = i.toInt + 1 := by
        simp only [i1, BitVec.toInt_ofInt]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      have hi1Nat : i1.toNat = i.toNat + 1 := by
        have := i32_toInt_eq_toNat i1 (by omega); omega
      have hi1Rng : C2Prop.inI32Range (i.toInt + 1) = true := by
        simp [C2Prop.inI32Range, C2Prop.I32_MIN, C2Prop.I32_MAX]; exact decide_eq_true ⟨by omega, by omega⟩
      have hAddI : C2Prop.i32AddChecked i (BitVec.ofInt 32 1) = .ok (.i32 i1) := by
        simp [C2Prop.i32AddChecked, hi1Rng, i1]
      have hInv1 : piInv s pi1 i1.toNat := by
        intro t ht hlt
        by_cases hti : t = i.toNat
        · subst hti
          have hget : pi1[i.toNat]'(by simp [pi1, hiLtPi]) = j2 := List.getElem_set_self ..
          rw [hget]; exact ⟨hj2Lo, by omega, hj2B⟩
        · have hget : pi1[t]'ht = pi[t]'(by simp [pi1] at ht; omega) :=
            List.getElem_set_ne (Ne.symm hti) _
          rw [hget]; exact hInv t (by simp [pi1] at ht; omega) (by omega)
      have hTail1 : ∀ (t : Nat) (h1 : t < pi1.length) (h2 : t < pi0.length), n.toNat ≤ t → pi1[t] = pi0[t] := by
        intro t h1 h2 hge
        have hget : pi1[t]'h1 = pi[t]'(by simp [pi1] at h1; omega) :=
          List.getElem_set_ne (by omega) _
        rw [hget]; exact hTail t (by simp [pi1] at h1; omega) h2 hge
      let extra1 : C2Prop.Env := ("j", .i32 j2) :: extra
      have hET1 : onlyTmpJ extra1 := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hET p)
      rcases ih extra1 pi1 i1 hET1 hLen1 (by omega) (by omega) (by omega) hInv1 hTail1 with
        ⟨extra', pi', i', costRest, hRest, hET', hLen', hInv', hTail'⟩
      have hUpdPi : C2Prop.Env.update (extra1 ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi), ("n", .i32 n)]) "pi" (.arrI32 pi1) =
          .ok (extra1 ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi1), ("n", .i32 n)]) :=
        update_append_onlyTmpJ hET1 (by simp [isTmpJ]) rfl
      have hUpdI : C2Prop.Env.update (extra1 ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi1), ("n", .i32 n)]) "i" (.i32 i1) =
          .ok (extra1 ++ [("i", .i32 i1), ("s", .arrI32 s), ("pi", .arrI32 pi1), ("n", .i32 n)]) :=
        update_append_onlyTmpJ hET1 (by simp [isTmpJ]) rfl
      refine ⟨extra', pi', i', 3 + ((5 + 1) + cInner + cIf + (1 + 1 + 2) + (3 + 1)) + costRest + 1,
              ?_, hET', hLen', hInv', hTail'⟩
      apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 1#32)
        (env1 := extra1 ++ [("i", .i32 i1), ("s", .arrI32 s), ("pi", .arrI32 pi1), ("n", .i32 n)])
      · dsimp only [kmpOuterCond, C2Prop.evalExpr, bind, Except.bind]
        simp [hLkI, hLkN, hLt, C2Prop.boolToI32]
      · rfl
      · apply C2Prop.ExecStmt.seqNormal
          (env1 := extra1 ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi1), ("n", .i32 n)])
        · apply C2Prop.ExecStmt.seqNormal
            (env1 := extra1 ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi), ("n", .i32 n)])
          · apply C2Prop.ExecStmt.seqNormal
              (env1 := ("j", .i32 j1) :: extra ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi), ("n", .i32 n)])
            · apply C2Prop.ExecStmt.seqNormal
                (env1 := ("j", .i32 j0) :: extra ++ [("i", .i32 i), ("s", .arrI32 s), ("pi", .arrI32 pi), ("n", .i32 n)])
              · apply C2Prop.ExecStmt.declSome (v := .i32 j0) (c := 5)
                · dsimp only [C2Prop.evalExpr, bind, Except.bind]
                  simp [hLkPi, hLkI, show C2Prop.i32SubChecked i 1#32 = .ok (.i32 im1) from hSubI, hGetPiIm1, j0]
                · rfl
              · exact hInner
            · exact hIf
          · apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 pi) (idxVal := .i32 i)
              (rhsVal := .i32 j2) (arrVal' := .arrI32 pi1) (ci := 1) (cr := 1)
            · simp [extra1, C2Prop.Env.lookup, hLkPi]
            · dsimp only [C2Prop.evalExpr]; simp [extra1, C2Prop.Env.lookup, hLkI]
            · dsimp only [C2Prop.evalExpr]; simp [extra1, C2Prop.Env.lookup]
            · exact hSetPi
            · exact hUpdPi
        · apply C2Prop.ExecStmt.assign (v := .i32 i1) (c := 3)
          · dsimp only [C2Prop.evalExpr, bind, Except.bind]
            have hLkI1 : (extra ++ [("i", C2Prop.Val.i32 i), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi1), ("n", C2Prop.Val.i32 n)]).lookup "i" = some (.i32 i) := by rw [lookup_append_onlyTmpJ hET (by simp [isTmpJ])]; rfl
            simp [extra1, C2Prop.Env.lookup, hLkI1, show C2Prop.i32AddChecked i 1#32 = .ok (.i32 i1) from hAddI]
          · exact hUpdI
      · exact hRest
    · have hiEq : i.toNat = n.toNat := by omega
      refine ⟨extra, pi, i, 3 + 1, ?_, hET, hLen, by simpa [hiEq] using hInv, hTail⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 3)
      · dsimp only [kmpOuterCond, C2Prop.evalExpr, bind, Except.bind]
        simp [hLkI, hLkN, hLt, C2Prop.boolToI32]
      · rfl

theorem verified : obligation := by
  intro s pi n hPre
  rcases hPre with ⟨hNLo, hNLeS, hNLePi, hNMax⟩
  have h0Int : (BitVec.ofInt 32 0).toInt = 0 := by decide
  have h1Int : (BitVec.ofInt 32 1).toInt = 1 := by decide
  by_cases hNZero : n.toInt ≤ 0
  · refine ⟨[("s", .arrI32 s), ("pi", .arrI32 pi), ("n", .i32 n)], (3 + 0 + 1), ?_, ?_⟩
    · apply C2Prop.ExecVoid.normalEnd
      · simp [compiled]
      · rfl
      · dsimp only [compiled]
        apply C2Prop.ExecStmt.iteFalse (v := .i32 0#32) (c1 := 3) (c2 := 0)
        · dsimp only [C2Prop.evalExpr, bind, Except.bind]
          simp [C2Prop.Env.lookup, show ¬ 0 < n.toInt by omega, C2Prop.boolToI32]
        · rfl
        · exact C2Prop.ExecStmt.skip
    · have hNtoNat0 : n.toNat = 0 := by
        have := i32_toInt_eq_toNat n hNLo; omega
      refine ⟨pi, rfl, rfl, fun i _ hi => by omega, fun i _ _ _ => rfl⟩
  · have hNPos : 0 < n.toInt := by omega
    have hNtoNat := i32_toInt_eq_toNat n hNLo
    let pi0 : List C2Prop.I32 := pi.set 0 (BitVec.ofInt 32 0)
    have hSet0 : C2Prop.arraySetChecked (.arrI32 pi) (.i32 (BitVec.ofInt 32 0)) (.i32 (BitVec.ofInt 32 0)) = .ok (.arrI32 pi0) := by
      simp [C2Prop.arraySetChecked, show 0 < pi.length by omega, pi0]
    have hLen0 : pi0.length = pi.length := by simp [pi0]
    have hInv0 : piInv s pi0 (BitVec.ofInt 32 1).toNat := by
      intro k hk hlt
      have hk0 : k = 0 := by
        have : (BitVec.ofInt 32 1).toNat = 1 := by decide
        omega
      subst hk0
      have hget : pi0[0]'(by simp [pi0]; omega) = BitVec.ofInt 32 0 := List.getElem_set_self ..
      rw [hget]
      refine ⟨by omega, by omega, ?_⟩
      have : (BitVec.ofInt 32 0).toNat = 0 := by decide
      rw [this]
      exact ⟨isBorder_zero s 0, fun _ h => h.1⟩
    have hTail0 : ∀ (t : Nat) (h1 : t < pi0.length) (h2 : t < pi.length), n.toNat ≤ t → pi0[t] = pi[t] := by
      intro t h1 h2 hge
      exact List.getElem_set_ne (by omega) _
    have hLoopRes := kmp_outer_loop s pi0 n hNPos hNLeS (by omega) hNMax
      n.toNat [] pi0 (BitVec.ofInt 32 1) (by intro p hp; nomatch hp) rfl
      (by omega) (by omega) (by omega) hInv0
      (fun t _ _ _ => rfl)
    rcases hLoopRes with ⟨extra', pi', i', cLoop, hLoop, hET', hLen', hInv', hTail'⟩
    have hOutLookup : (extra' ++ [("i", C2Prop.Val.i32 i'), ("s", C2Prop.Val.arrI32 s), ("pi", C2Prop.Val.arrI32 pi'), ("n", C2Prop.Val.i32 n)]).lookup "pi" = some (.arrI32 pi') := by
      rw [lookup_append_onlyTmpJ hET' (by simp [isTmpJ])]; rfl
    refine ⟨extra' ++ [("i", .i32 i'), ("s", .arrI32 s), ("pi", .arrI32 pi'), ("n", .i32 n)],
            3 + (((1 + 1 + 2) + (1 + 1)) + cLoop) + 1, ?_, ?_⟩
    · apply C2Prop.ExecVoid.normalEnd
      · simp [compiled]
      · rfl
      · dsimp only [compiled]
        apply C2Prop.ExecStmt.iteTrue (v := .i32 1#32) (c1 := 3) (c2 := ((1 + 1 + 2) + (1 + 1)) + cLoop)
        · dsimp only [C2Prop.evalExpr, bind, Except.bind]
          simp [C2Prop.Env.lookup, hNPos, C2Prop.boolToI32]
        · rfl
        · apply C2Prop.ExecStmt.seqNormal
            (env1 := [("i", .i32 (BitVec.ofInt 32 1)), ("s", .arrI32 s), ("pi", .arrI32 pi0), ("n", .i32 n)])
          · apply C2Prop.ExecStmt.seqNormal
              (env1 := [("s", .arrI32 s), ("pi", .arrI32 pi0), ("n", .i32 n)])
            · apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 pi) (idxVal := .i32 (BitVec.ofInt 32 0))
                (rhsVal := .i32 (BitVec.ofInt 32 0)) (arrVal' := .arrI32 pi0) (ci := 1) (cr := 1)
              · rfl
              · rfl
              · rfl
              · exact hSet0
              · rfl
            · apply C2Prop.ExecStmt.declSome (v := .i32 (BitVec.ofInt 32 1)) (c := 1)
              · rfl
              · rfl
          · exact hLoop
    · refine ⟨pi', hOutLookup, hLen'.trans hLen0, hInv', ?_⟩
      intro t h1 h2 hge
      rw [hTail' t h1 (by omega) hge]
      exact hTail0 t (by omega) h2 hge
