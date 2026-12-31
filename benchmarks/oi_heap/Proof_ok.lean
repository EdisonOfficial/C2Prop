import C2Prop
import Spec
import Generated

private def heapCond : C2Prop.CExpr :=
  .lt (.add (.mul (.litI32 2#32) (.var "i")) (.litI32 1#32)) (.var "n")

private def heapBody : C2Prop.CStmt :=
  .seq
    (.seq
      (.seq
        (.seq
          (.seq
            (.seq
              (.seq
                (.seq
                  (.decl .i32 "l" (some (.add (.mul (.litI32 2#32) (.var "i")) (.litI32 1#32))))
                  (.decl .i32 "r" (some (.add (.var "l") (.litI32 1#32)))))
                (.decl .i32 "best" (some (.var "l"))))
              (.ite (.land (.lt (.var "r") (.var "n")) (.lt (.index "h" (.var "r")) (.index "h" (.var "l"))))
                (.assign "best" (.var "r"))
                .skip))
            (.ite (.le (.index "h" (.var "i")) (.index "h" (.var "best")))
              .brk
              .skip))
          (.decl .i32 "tmp" (some (.index "h" (.var "i")))))
        (.arrayAssign "h" (.var "i") (.index "h" (.var "best"))))
      (.arrayAssign "h" (.var "best") (.var "tmp")))
    (.assign "i" (.var "best"))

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

private theorem i32_mul_ok (a b : C2Prop.I32)
    (hLo : (-2147483648 : Int) ≤ a.toInt * b.toInt) (hHi : a.toInt * b.toInt ≤ 2147483647) :
    C2Prop.i32MulChecked a b = .ok (.i32 (BitVec.ofInt 32 (a.toInt * b.toInt))) := by
  have hr : C2Prop.inI32Range (a.toInt * b.toInt) = true := by
    unfold C2Prop.inI32Range C2Prop.I32_MIN C2Prop.I32_MAX
    exact decide_eq_true ⟨hLo, hHi⟩
  simp [C2Prop.i32MulChecked, hr]

private theorem i32_add_ok (a b : C2Prop.I32)
    (hLo : (-2147483648 : Int) ≤ a.toInt + b.toInt) (hHi : a.toInt + b.toInt ≤ 2147483647) :
    C2Prop.i32AddChecked a b = .ok (.i32 (BitVec.ofInt 32 (a.toInt + b.toInt))) := by
  have hr : C2Prop.inI32Range (a.toInt + b.toInt) = true := by
    unfold C2Prop.inI32Range C2Prop.I32_MIN C2Prop.I32_MAX
    exact decide_eq_true ⟨hLo, hHi⟩
  simp [C2Prop.i32AddChecked, hr]

private def isTmp (s : String) : Prop :=
  s = "l" ∨ s = "r" ∨ s = "best" ∨ s = "tmp"

private def onlyTmp (e : C2Prop.Env) : Prop :=
  ∀ p ∈ e, isTmp p.1

private theorem lookup_append_onlyTmp {e : C2Prop.Env} (he : onlyTmp e) {k : String}
    (hk : ¬ isTmp k) (rest : C2Prop.Env) :
    C2Prop.Env.lookup (e ++ rest) k = C2Prop.Env.lookup rest k := by
  induction e with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : isTmp hd.1 := he hd (by simp)
    have htl : onlyTmp tl := fun p hp => he p (by simp [hp])
    have hne : (hd.1 == k) = false := by
      apply beq_false_of_ne
      intro heq; rw [heq] at hhd; exact hk hhd
    simp only [List.cons_append, C2Prop.Env.lookup, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih htl

private theorem update_append_onlyTmp {e : C2Prop.Env} (he : onlyTmp e) {k : String}
    (hk : ¬ isTmp k) (rest rest' : C2Prop.Env) (v : C2Prop.Val)
    (hUpd : C2Prop.Env.update rest k v = .ok rest') :
    C2Prop.Env.update (e ++ rest) k v = .ok (e ++ rest') := by
  induction e with
  | nil => exact hUpd
  | cons hd tl ih =>
    have hhd : isTmp hd.1 := he hd (by simp)
    have htl : onlyTmp tl := fun p hp => he p (by simp [hp])
    have hne : (hd.1 == k) = false := by
      apply beq_false_of_ne
      intro heq; rw [heq] at hhd; exact hk hhd
    simp only [List.cons_append, C2Prop.Env.update, hne, Bool.false_eq_true, ↓reduceIte,
               ih htl, bind, Except.bind]

private theorem perm_swap_parts {α : Type} (p m q : List α) (a b : α) (i j : Nat)
    (hlenP : p.length = i) (hlenM : m.length = j - i - 1) (hij : i < j) :
    List.Perm (((p ++ [a] ++ m ++ [b] ++ q).set i b).set j a) (p ++ [a] ++ m ++ [b] ++ q) := by
  have h1 : (p ++ [a] ++ m ++ [b] ++ q).set i b = p ++ [b] ++ m ++ [b] ++ q := by
    rw [show p ++ [a] ++ m ++ [b] ++ q = p ++ ([a] ++ (m ++ [b] ++ q)) by simp [List.append_assoc]]
    simp [hlenP, List.append_assoc]
  have h2 : (p ++ [b] ++ m ++ [b] ++ q).set j a = p ++ [b] ++ m ++ [a] ++ q := by
    rw [show p ++ [b] ++ m ++ [b] ++ q = (p ++ [b] ++ m) ++ ([b] ++ q) by simp [List.append_assoc]]
    have hj_eq : j = (p ++ [b] ++ m).length := by simp [hlenP, hlenM]; omega
    simp [hj_eq, List.append_assoc]
  rw [h1, h2]
  rw [show p ++ [b] ++ m ++ [a] ++ q = p ++ (b :: (m ++ (a :: q))) by simp [List.append_assoc]]
  rw [show p ++ [a] ++ m ++ [b] ++ q = p ++ (a :: (m ++ (b :: q))) by simp [List.append_assoc]]
  apply List.Perm.append_left
  have hmid : List.Perm (b :: (m ++ (a :: q))) (b :: a :: (m ++ q)) :=
    List.Perm.cons _ List.perm_middle
  have hmid2 : List.Perm (a :: b :: (m ++ q)) (a :: (m ++ (b :: q))) :=
    List.Perm.cons _ List.perm_middle.symm
  exact hmid.trans ((List.Perm.swap _ _ _).trans hmid2)

private theorem perm_set_swap_lt {α : Type} (l : List α) (i j : Nat)
    (hij : i < j) (hj : j < l.length) :
    List.Perm ((l.set i (l[j]'hj)).set j (l[i]'(by omega))) l := by
  have hi : i < l.length := by omega
  let a := l[i]'hi
  let b := l[j]'hj
  have hl : l = l.take i ++ [a] ++ l.drop (i + 1) := by
    rw [List.take_append_getElem, List.take_append_drop]
  have hdr : l.drop (i + 1) = (l.drop (i + 1)).take (j - i - 1) ++ [b] ++ (l.drop (i + 1)).drop (j - i) := by
    have hj' : j - i - 1 < (l.drop (i + 1)).length := by simp; omega
    have hget : (l.drop (i + 1))[j - i - 1]'hj' = b := by
      simp [List.getElem_drop, b]; congr 1; omega
    have h1 := List.take_append_getElem (l := l.drop (i + 1)) (i := j - i - 1) hj'
    have h2 := List.take_append_drop (j - i) (l.drop (i + 1))
    rw [show j - i - 1 + 1 = j - i by omega] at h1
    rw [← h1, hget] at h2
    exact h2.symm
  let p := l.take i
  let m := (l.drop (i + 1)).take (j - i - 1)
  let q := (l.drop (i + 1)).drop (j - i)
  have hlenP : p.length = i := by simp [p]; omega
  have hlenM : m.length = j - i - 1 := by simp [m]; omega
  have hl' : l = p ++ [a] ++ m ++ [b] ++ q := by
    calc l = p ++ [a] ++ l.drop (i + 1) := hl
      _ = p ++ [a] ++ (m ++ [b] ++ q) := by rw [hdr]
      _ = p ++ [a] ++ m ++ [b] ++ q := by simp [List.append_assoc]
  have hmain := perm_swap_parts p m q a b i j hlenP hlenM hij
  simpa only [← hl'] using hmain

private theorem perm_set_swap {α : Type} (l : List α) (i j : Nat)
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) :
    List.Perm ((l.set i (l[j]'hj)).set j (l[i]'hi)) l := by
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact perm_set_swap_lt l i j hij hj
  · rw [List.set_comm _ _ hne]
    exact perm_set_swap_lt l j i hji hi

private theorem swap_heap_step (h : List C2Prop.I32) (n i best : Nat)
    (hNLe : n ≤ h.length) (hiLt : i < n) (hbLt : best < n)
    (hbChild : best = 2 * i + 1 ∨ best = 2 * i + 2)
    (hAlmost : isAlmostMinHeap h n i)
    (hGrand : parentLeGrandchildren h n i)
    (hBestMin : ∀ (c : Nat) (hc : c < h.length), c < n → (c = 2 * i + 1 ∨ c = 2 * i + 2) →
      (h[best]'(by omega)).toInt ≤ h[c].toInt)
    (hSwap : (h[best]'(by omega)).toInt < (h[i]'(by omega)).toInt) :
    let h' := (h.set i (h[best]'(by omega))).set best (h[i]'(by omega))
    isAlmostMinHeap h' n best ∧ parentLeGrandchildren h' n best := by
  have hiLen : i < h.length := by omega
  have hbLen : best < h.length := by omega
  have hiNeB : i ≠ best := by omega
  let hiV := h[i]
  let hbV := h[best]
  let h' := (h.set i hbV).set best hiV
  have hLen' : h'.length = h.length := by simp [h']
  have hGetI : h'[i]'(by omega) = hbV := by
    show ((h.set i hbV).set best hiV)[i]'(by simp [hiLen]) = hbV
    rw [List.getElem_set_ne (Ne.symm hiNeB) _]
    simp [List.getElem_set_self]
  have hGetB : h'[best]'(by omega) = hiV := by
    show ((h.set i hbV).set best hiV)[best]'(by simp [hbLen]) = hiV
    simp [List.getElem_set_self]
  have hGetOther : ∀ (k : Nat) (hk : k < h.length), k ≠ i → k ≠ best → h'[k]'(by omega) = h[k] := by
    intro k hk hki hkb
    show ((h.set i hbV).set best hiV)[k]'(by simp [hk]) = h[k]
    rw [List.getElem_set_ne (Ne.symm hkb) _, List.getElem_set_ne (Ne.symm hki) _]
  have hCheck : ∀ (p c : Nat) (hp : p < h'.length) (hc : c < h'.length),
      p ≠ best → c < n → (c = 2 * p + 1 ∨ c = 2 * p + 2) → h'[p].toInt ≤ h'[c].toInt := by
    intro p c hp hc hpNeB hcLt hcRel
    by_cases hpi : p = i
    · subst hpi
      rw [hGetI]
      by_cases hcb : c = best
      · subst hcb; rw [hGetB]; dsimp only [hbV, hiV]; omega
      · rw [hGetOther c (by omega) (by omega) hcb]
        exact hBestMin c (by omega) hcLt hcRel
    · by_cases hci : c = i
      · subst hci
        have hpEq : p = (c - 1) / 2 := by omega
        have hcPos : 0 < c := by omega
        rw [hGetI]
        rw [hGetOther p (by omega) hpi hpNeB]
        subst hpEq
        exact hGrand best hbLen (by omega) hcPos hbLt hbChild
      · by_cases hcb : c = best
        · subst hcb
          have hpEq : p = i := by omega
          exact absurd hpEq hpi
        · rw [hGetOther p (by omega) hpi hpNeB, hGetOther c (by omega) hci hcb]
          rcases hcRel with rfl | rfl
          · exact hAlmost.1 p (by omega) (by omega) hpi hcLt
          · exact hAlmost.2 p (by omega) (by omega) hpi hcLt
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp hl hne hlt; exact hCheck p (2 * p + 1) hp hl hne hlt (Or.inl rfl)
  · intro p hp hr hne hlt; exact hCheck p (2 * p + 2) hp hr hne hlt (Or.inr rfl)
  · intro c hc hp _ hcLt hcRel
    have hpEq : (best - 1) / 2 = i := by omega
    have hGetP : h'[(best - 1) / 2]'hp = hbV := by simpa [hpEq] using hGetI
    rw [hGetP]
    rw [hGetOther c (by omega) (by omega) (by omega)]
    rcases hcRel with rfl | rfl
    · exact hAlmost.1 best hbLen (by omega) (Ne.symm hiNeB) hcLt
    · exact hAlmost.2 best hbLen (by omega) (Ne.symm hiNeB) hcLt

private theorem heap_loop (h0 : List C2Prop.I32) (n : C2Prop.I32)
    (hNLo : 0 ≤ n.toInt) (hNHi : n.toInt ≤ h0.length) (hNMax : n.toInt ≤ 1000000000) :
    ∀ (k : Nat) (extra : C2Prop.Env) (h : List C2Prop.I32) (i : C2Prop.I32),
      onlyTmp extra →
      h.length = h0.length →
      List.Perm h h0 →
      h.drop n.toNat = h0.drop n.toNat →
      0 ≤ i.toInt →
      i.toInt < n.toInt →
      n.toNat - i.toNat ≤ k →
      isAlmostMinHeap h n.toNat i.toNat →
      parentLeGrandchildren h n.toNat i.toNat →
      ∃ (extra' : C2Prop.Env) (h' : List C2Prop.I32) (i' : C2Prop.I32) (cost : Nat),
        C2Prop.ExecStmt
          (extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
          (.whileLoop heapCond heapBody)
          (.normal (extra' ++ [("h", .arrI32 h'), ("n", .i32 n), ("i", .i32 i')]))
          cost ∧
        onlyTmp extra' ∧
        h'.length = h0.length ∧
        List.Perm h' h0 ∧
        h'.drop n.toNat = h0.drop n.toNat ∧
        isMinHeap h' n.toNat := by
  have h1Int : (1#32 : C2Prop.I32).toInt = 1 := rfl
  have h2Int : (2#32 : C2Prop.I32).toInt = 2 := rfl
  have hNtoNat := i32_toInt_eq_toNat n hNLo
  intro k
  induction k with
  | zero =>
    intro extra h i hET hLen hPerm hTail hiLo hiHi hk hAlmost hGrand
    have hiToNat := i32_toInt_eq_toNat i hiLo
    omega
  | succ k ih =>
    intro extra h i hET hLen hPerm hTail hiLo hiHi hk hAlmost hGrand
    have hiToNat := i32_toInt_eq_toNat i hiLo
    have h2iLo : (-2147483648 : Int) ≤ 2 * i.toInt := by omega
    have h2iHi : 2 * i.toInt ≤ 2147483647 := by omega
    let twoI : C2Prop.I32 := BitVec.ofInt 32 (2 * i.toInt)
    have h2iInt : twoI.toInt = 2 * i.toInt := i32_ofInt_toInt _ h2iLo h2iHi
    have hMul2 : C2Prop.i32MulChecked 2#32 i = .ok (.i32 twoI) := by
      have := i32_mul_ok 2#32 i (by rw [h2Int]; omega) (by rw [h2Int]; omega)
      simpa [h2Int, twoI] using this
    let l : C2Prop.I32 := BitVec.ofInt 32 (2 * i.toInt + 1)
    have hLInt : l.toInt = 2 * i.toInt + 1 := i32_ofInt_toInt _ (by omega) (by omega)
    have hAddL : C2Prop.i32AddChecked twoI 1#32 = .ok (.i32 l) := by
      have := i32_add_ok twoI 1#32 (by omega) (by omega)
      simpa [h2iInt, h1Int] using this
    have hLkH0 := lookup_append_onlyTmp hET (k := "h") (by simp [isTmp])
      [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]
    have hLkN0 := lookup_append_onlyTmp hET (k := "n") (by simp [isTmp])
      [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]
    have hLkI0 := lookup_append_onlyTmp hET (k := "i") (by simp [isTmp])
      [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]
    by_cases hHasLeft : l.toInt < n.toInt
    · have hLtoNat := i32_toInt_eq_toNat l (by omega)
      have hLLtN : l.toNat < n.toNat := by omega
      have hLLen : l.toNat < h.length := by omega
      have hiLen : i.toNat < h.length := by omega
      let r : C2Prop.I32 := BitVec.ofInt 32 (l.toInt + 1)
      have hRInt : r.toInt = l.toInt + 1 := i32_ofInt_toInt _ (by omega) (by omega)
      have hRtoNat := i32_toInt_eq_toNat r (by omega)
      have hAddR : C2Prop.i32AddChecked l 1#32 = .ok (.i32 r) := by
        have := i32_add_ok l 1#32 (by omega) (by omega)
        simpa [h1Int] using this
      have hGetL : C2Prop.arrayGetChecked (.arrI32 h) (.i32 l) = .ok (.i32 h[l.toNat]) := by
        simp [C2Prop.arrayGetChecked, show 0 ≤ l.toInt by omega,
              show l.toInt.toNat = l.toNat by omega, hLLen]
      have hGetI : C2Prop.arrayGetChecked (.arrI32 h) (.i32 i) = .ok (.i32 h[i.toNat]) := by
        simp [C2Prop.arrayGetChecked, hiLo, show i.toInt.toNat = i.toNat by omega, hiLen]
      have ⟨best, hbLo, hbLtN, hbChild, hBestMin, cIfBest, hIfBest⟩ :
          ∃ (best : C2Prop.I32),
            0 ≤ best.toInt ∧
            best.toNat < n.toNat ∧
            (best.toNat = 2 * i.toNat + 1 ∨ best.toNat = 2 * i.toNat + 2) ∧
            (∀ (c : Nat) (hc : c < h.length), c < n.toNat → (c = 2 * i.toNat + 1 ∨ c = 2 * i.toNat + 2) →
              ∀ (hbL : best.toNat < h.length), (h[best.toNat]'hbL).toInt ≤ h[c].toInt) ∧
            ∃ (cIfBest : Nat),
              C2Prop.ExecStmt
                (("best", .i32 l) :: ("r", .i32 r) :: ("l", .i32 l) :: extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
                (.ite (.land (.lt (.var "r") (.var "n")) (.lt (.index "h" (.var "r")) (.index "h" (.var "l"))))
                  (.assign "best" (.var "r")) .skip)
                (.normal (("best", .i32 best) :: ("r", .i32 r) :: ("l", .i32 l) :: extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]))
                cIfBest := by
        by_cases hRLt : r.toInt < n.toInt
        · have hRLen : r.toNat < h.length := by omega
          have hGetR : C2Prop.arrayGetChecked (.arrI32 h) (.i32 r) = .ok (.i32 h[r.toNat]) := by
            simp [C2Prop.arrayGetChecked, show 0 ≤ r.toInt by omega,
                  show r.toInt.toNat = r.toNat by omega, hRLen]
          by_cases hRSmaller : h[r.toNat].toInt < h[l.toNat].toInt
          · refine ⟨r, by omega, by omega, Or.inr (by omega), ?_, (3 + 7 + 1) + (1 + 1) + 1, ?_⟩
            · intro c hc hcLt hcRel hbL
              rcases hcRel with rfl | rfl
              · have heq : 2 * i.toNat + 1 = l.toNat := by omega
                have : h[2 * i.toNat + 1].toInt = h[l.toNat].toInt := by congr 2
                omega
              · have : r.toNat = 2 * i.toNat + 2 := by omega
                simp [this]
            · apply C2Prop.ExecStmt.iteTrue (v := .i32 1#32) (c1 := 3 + 7 + 1) (c2 := 1 + 1)
              · dsimp only [C2Prop.evalExpr, bind, Except.bind]
                have hln : C2Prop.Env.lookup (extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]) "n" = some (.i32 n) := by rw [hLkN0]; rfl
                have hlh : C2Prop.Env.lookup (extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]) "h" = some (.arrI32 h) := by rw [hLkH0]; rfl
                simp [C2Prop.Env.lookup, hln, hlh, hRLt, hGetR, hGetL, hRSmaller, C2Prop.boolToI32, C2Prop.Val.isTruthy]
              · rfl
              · apply C2Prop.ExecStmt.assign (v := .i32 r) (c := 1)
                · simp [C2Prop.evalExpr, C2Prop.Env.lookup]
                · rfl
          · refine ⟨l, by omega, hLLtN, Or.inl (by omega), ?_, (3 + 7 + 1) + 0 + 1, ?_⟩
            · intro c hc hcLt hcRel hbL
              rcases hcRel with rfl | rfl
              · have : l.toNat = 2 * i.toNat + 1 := by omega
                simp [this]
              · have heq : 2 * i.toNat + 2 = r.toNat := by omega
                have : h[2 * i.toNat + 2].toInt = h[r.toNat].toInt := by congr 2
                omega
            · apply C2Prop.ExecStmt.iteFalse (v := .i32 0#32) (c1 := 3 + 7 + 1) (c2 := 0)
              · dsimp only [C2Prop.evalExpr, bind, Except.bind]
                have hln : C2Prop.Env.lookup (extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]) "n" = some (.i32 n) := by rw [hLkN0]; rfl
                have hlh : C2Prop.Env.lookup (extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]) "h" = some (.arrI32 h) := by rw [hLkH0]; rfl
                simp [C2Prop.Env.lookup, hln, hlh, hRLt, hGetR, hGetL, hRSmaller, C2Prop.boolToI32, C2Prop.Val.isTruthy]
              · rfl
              · exact C2Prop.ExecStmt.skip
        · refine ⟨l, by omega, hLLtN, Or.inl (by omega), ?_, (3 + 1) + 0 + 1, ?_⟩
          · intro c hc hcLt hcRel hbL
            rcases hcRel with rfl | rfl
            · have : l.toNat = 2 * i.toNat + 1 := by omega
              simp [this]
            · omega
          · apply C2Prop.ExecStmt.iteFalse (v := .i32 0#32) (c1 := 3 + 1) (c2 := 0)
            · dsimp only [C2Prop.evalExpr, bind, Except.bind]
              have hln : C2Prop.Env.lookup (extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]) "n" = some (.i32 n) := by rw [hLkN0]; rfl
              simp [C2Prop.Env.lookup, hln, hRLt, C2Prop.boolToI32, C2Prop.Val.isTruthy]
            · rfl
            · exact C2Prop.ExecStmt.skip
      have hbLen : best.toNat < h.length := by omega
      have hbToNat := i32_toInt_eq_toNat best hbLo
      have hGetB : C2Prop.arrayGetChecked (.arrI32 h) (.i32 best) = .ok (.i32 h[best.toNat]) := by
        simp [C2Prop.arrayGetChecked, hbLo, show best.toInt.toNat = best.toNat by omega, hbLen]
      let e3 : C2Prop.Env := ("best", .i32 best) :: ("r", .i32 r) :: ("l", .i32 l) :: extra
      have hET3 : onlyTmp e3 := by
        intro p hp
        simp only [e3, List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | hp'
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact hET p hp'
      have hLkH3 : C2Prop.Env.lookup (e3 ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]) "h" = some (.arrI32 h) := by
        rw [lookup_append_onlyTmp hET3 (by simp [isTmp])]; rfl
      have hLkI3 : C2Prop.Env.lookup (e3 ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]) "i" = some (.i32 i) := by
        rw [lookup_append_onlyTmp hET3 (by simp [isTmp])]; rfl
      have hLkB3 : C2Prop.Env.lookup (e3 ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]) "best" = some (.i32 best) := by
        simp [e3, C2Prop.Env.lookup]
      have hLkH_eq : C2Prop.Env.lookup (extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]) "h" = some (.arrI32 h) := by
        rw [hLkH0]; rfl
      have hLkI_eq : C2Prop.Env.lookup (extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]) "i" = some (.i32 i) := by
        rw [hLkI0]; rfl
      have hLkN_eq : C2Prop.Env.lookup (extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]) "n" = some (.i32 n) := by
        rw [hLkN0]; rfl
      have hBestMin' : ∀ (c : Nat) (hc : c < h.length), c < n.toNat → (c = 2 * i.toNat + 1 ∨ c = 2 * i.toNat + 2) →
          (h[best.toNat]'hbLen).toInt ≤ h[c].toInt :=
        fun c hc hclt hcrel => hBestMin c hc hclt hcrel hbLen
      by_cases hStop : h[i.toNat].toInt ≤ h[best.toNat].toInt
      · have hMin : isMinHeap h n.toNat := by
          refine ⟨?_, ?_⟩
          · intro p hp hl hlt
            by_cases hpi : p = i.toNat
            · subst hpi
              exact Int.le_trans hStop (hBestMin' (2 * i.toNat + 1) hl hlt (Or.inl rfl))
            · exact hAlmost.1 p hp hl hpi hlt
          · intro p hp hr hlt
            by_cases hpi : p = i.toNat
            · subst hpi
              exact Int.le_trans hStop (hBestMin' (2 * i.toNat + 2) hr hlt (Or.inr rfl))
            · exact hAlmost.2 p hp hr hpi hlt
        refine ⟨e3, h, i, 7 + (((((5 + 1) + (3 + 1) + (1 + 1)) + cIfBest) + (7 + 1 + 1))) + 1, ?_, hET3, hLen, hPerm, hTail, hMin⟩
        apply C2Prop.ExecStmt.whileTrueBroke (vc := .i32 1#32)
        · dsimp only [heapCond, C2Prop.evalExpr, bind, Except.bind]
          simp [hLkN_eq, hLkI_eq, hMul2, hAddL, hHasLeft, C2Prop.boolToI32]
        · rfl
        · apply C2Prop.ExecStmt.seqBroke
          apply C2Prop.ExecStmt.seqBroke
          apply C2Prop.ExecStmt.seqBroke
          apply C2Prop.ExecStmt.seqBroke
          apply C2Prop.ExecStmt.seqNormal (env1 := e3 ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
          · apply C2Prop.ExecStmt.seqNormal (env1 := ("best", .i32 l) :: ("r", .i32 r) :: ("l", .i32 l) :: extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
            · apply C2Prop.ExecStmt.seqNormal (env1 := ("r", .i32 r) :: ("l", .i32 l) :: extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
              · apply C2Prop.ExecStmt.seqNormal (env1 := ("l", .i32 l) :: extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
                · apply C2Prop.ExecStmt.declSome (v := .i32 l) (c := 5)
                  · simp [C2Prop.evalExpr, hLkI_eq, hMul2, hAddL, bind, Except.bind]
                  · rfl
                · apply C2Prop.ExecStmt.declSome (v := .i32 r) (c := 3)
                  · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hAddR, bind, Except.bind]
                  · rfl
              · apply C2Prop.ExecStmt.declSome (v := .i32 l) (c := 1)
                · simp [C2Prop.evalExpr, C2Prop.Env.lookup]
                · rfl
            · exact hIfBest
          · apply C2Prop.ExecStmt.iteTrue (v := .i32 1#32) (c1 := 7) (c2 := 1)
            · dsimp only [C2Prop.evalExpr, bind, Except.bind]
              simp [hLkH3, hLkI3, hLkB3, hGetI, hGetB, hStop, C2Prop.boolToI32]
            · rfl
            · exact C2Prop.ExecStmt.brk
      · have hSwap : h[best.toNat].toInt < h[i.toNat].toInt := by omega
        let hiV : C2Prop.I32 := h[i.toNat]
        let hbV : C2Prop.I32 := h[best.toNat]
        let h1 : List C2Prop.I32 := h.set i.toNat hbV
        let h2 : List C2Prop.I32 := h1.set best.toNat hiV
        have hSet1 : C2Prop.arraySetChecked (.arrI32 h) (.i32 i) (.i32 hbV) = .ok (.arrI32 h1) := by
          simp [C2Prop.arraySetChecked, hiLo, show i.toInt.toNat = i.toNat by omega, hiLen, h1, hbV]
        have hSet2 : C2Prop.arraySetChecked (.arrI32 h1) (.i32 best) (.i32 hiV) = .ok (.arrI32 h2) := by
          simp [C2Prop.arraySetChecked, hbLo, show best.toInt.toNat = best.toNat by omega,
                show best.toNat < h1.length by simp [h1, hbLen], h2, hiV]
        have hLen2 : h2.length = h0.length := by simp [h2, h1, hLen]
        have hPerm2 : List.Perm h2 h0 :=
          (perm_set_swap h i.toNat best.toNat hiLen hbLen (by omega)).trans hPerm
        have hTail2 : h2.drop n.toNat = h0.drop n.toNat := by
          unfold h2 h1
          rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega), hTail]
        have hStep := swap_heap_step h n.toNat i.toNat best.toNat
          (by omega) (by omega) hbLtN hbChild hAlmost hGrand hBestMin' hSwap
        have hAlmost2 : isAlmostMinHeap h2 n.toNat best.toNat := hStep.1
        have hGrand2 : parentLeGrandchildren h2 n.toNat best.toNat := hStep.2
        let e4 : C2Prop.Env := ("tmp", .i32 hiV) :: e3
        have hET4 : onlyTmp e4 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact hET3 p hp'
        rcases ih e4 h2 best hET4 hLen2 hPerm2 hTail2 hbLo (by omega) (by omega) hAlmost2 hGrand2 with
          ⟨extra', h', i', costRest, hRest, hET', hLen', hPerm', hTail', hMin'⟩
        have hLkH4 := lookup_append_onlyTmp hET4 (k := "h") (by simp [isTmp])
          [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]
        have hLkI4 := lookup_append_onlyTmp hET4 (k := "i") (by simp [isTmp])
          [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)]
        have hLkH5 := lookup_append_onlyTmp hET4 (k := "h") (by simp [isTmp])
          [("h", .arrI32 h1), ("n", .i32 n), ("i", .i32 i)]
        refine ⟨extra', h', i',
                7 + (((((((((5 + 1) + (3 + 1) + (1 + 1)) + cIfBest) + (7 + 0 + 1)) + (3 + 1)) + (1 + 3 + 2)) + (1 + 1 + 2)) + (1 + 1))) + costRest + 1,
                ?_, hET', hLen', hPerm', hTail', hMin'⟩
        apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 1#32)
          (env1 := e4 ++ [("h", .arrI32 h2), ("n", .i32 n), ("i", .i32 best)])
        · dsimp only [heapCond, C2Prop.evalExpr, bind, Except.bind]
          simp [hLkN_eq, hLkI_eq, hMul2, hAddL, hHasLeft, C2Prop.boolToI32]
        · rfl
        · apply C2Prop.ExecStmt.seqNormal (env1 := e4 ++ [("h", .arrI32 h2), ("n", .i32 n), ("i", .i32 i)])
          · apply C2Prop.ExecStmt.seqNormal (env1 := e4 ++ [("h", .arrI32 h1), ("n", .i32 n), ("i", .i32 i)])
            · apply C2Prop.ExecStmt.seqNormal (env1 := e4 ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
              · apply C2Prop.ExecStmt.seqNormal (env1 := e3 ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
                · apply C2Prop.ExecStmt.seqNormal (env1 := e3 ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
                  · apply C2Prop.ExecStmt.seqNormal (env1 := ("best", .i32 l) :: ("r", .i32 r) :: ("l", .i32 l) :: extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
                    · apply C2Prop.ExecStmt.seqNormal (env1 := ("r", .i32 r) :: ("l", .i32 l) :: extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
                      · apply C2Prop.ExecStmt.seqNormal (env1 := ("l", .i32 l) :: extra ++ [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
                        · apply C2Prop.ExecStmt.declSome (v := .i32 l) (c := 5)
                          · simp [C2Prop.evalExpr, hLkI_eq, hMul2, hAddL, bind, Except.bind]
                          · rfl
                        · apply C2Prop.ExecStmt.declSome (v := .i32 r) (c := 3)
                          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hAddR, bind, Except.bind]
                          · rfl
                      · apply C2Prop.ExecStmt.declSome (v := .i32 l) (c := 1)
                        · simp [C2Prop.evalExpr, C2Prop.Env.lookup]
                        · rfl
                    · exact hIfBest
                  · apply C2Prop.ExecStmt.iteFalse (v := .i32 0#32) (c1 := 7) (c2 := 0)
                    · dsimp only [C2Prop.evalExpr, bind, Except.bind]
                      simp [hLkH3, hLkI3, hLkB3, hGetI, hGetB, hStop, C2Prop.boolToI32]
                    · rfl
                    · exact C2Prop.ExecStmt.skip
                · apply C2Prop.ExecStmt.declSome (v := .i32 hiV) (c := 3)
                  · dsimp only [C2Prop.evalExpr, bind, Except.bind]
                    simp [hLkH3, hLkI3, hGetI, hiV]
                  · rfl
              · apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 h) (idxVal := .i32 i)
                  (rhsVal := .i32 hbV) (arrVal' := .arrI32 h1) (ci := 1) (cr := 3)
                · exact hLkH4
                · dsimp only [C2Prop.evalExpr]; rw [hLkI4]; rfl
                · dsimp only [C2Prop.evalExpr, bind, Except.bind]
                  simp [hLkH_eq, e4, e3, C2Prop.Env.lookup, hGetB, hbV]
                · exact hSet1
                · exact update_append_onlyTmp hET4 (by simp [isTmp]) _ _ _ (by rfl)
            · apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 h1) (idxVal := .i32 best)
                (rhsVal := .i32 hiV) (arrVal' := .arrI32 h2) (ci := 1) (cr := 1)
              · exact hLkH5
              · simp [C2Prop.evalExpr, e4, e3, C2Prop.Env.lookup]
              · simp [C2Prop.evalExpr, e4, C2Prop.Env.lookup]
              · exact hSet2
              · exact update_append_onlyTmp hET4 (by simp [isTmp]) _ _ _ (by rfl)
          · apply C2Prop.ExecStmt.assign (v := .i32 best) (c := 1)
            · simp [C2Prop.evalExpr, e4, e3, C2Prop.Env.lookup]
            · exact update_append_onlyTmp hET4 (by simp [isTmp]) _ _ _ (by rfl)
        · exact hRest
    · have hMin : isMinHeap h n.toNat := by
        refine ⟨?_, ?_⟩
        · intro p hp hl hlt
          exact hAlmost.1 p hp hl (by intro hpi; subst hpi; omega) hlt
        · intro p hp hr hlt
          exact hAlmost.2 p hp hr (by intro hpi; subst hpi; omega) hlt
      refine ⟨extra, h, i, 8, ?_, hET, hLen, hPerm, hTail, hMin⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 7)
      · dsimp only [heapCond, C2Prop.evalExpr, bind, Except.bind]
        simp [hLkN0, hLkI0, C2Prop.Env.lookup, hMul2, hAddL, hHasLeft, C2Prop.boolToI32]
      · rfl

theorem verified : C2Prop.Generated.obligation := by
  intro h n i hPre
  rcases hPre with ⟨hNLo, hNHi, hNMax, hiLo, hiHi, hAlmost, hGrand⟩
  have hNtoNat := i32_toInt_eq_toNat n hNLo
  have hiToNat := i32_toInt_eq_toNat i hiLo
  rcases heap_loop h n hNLo hNHi hNMax n.toNat [] h i
    (by intro p hp; nomatch hp) rfl List.Perm.rfl rfl hiLo hiHi (by omega) hAlmost hGrand with
    ⟨extra', h', i', cost, hLoop, hET', hLen', hPerm', hTail', hMin'⟩
  refine ⟨extra' ++ [("h", .arrI32 h'), ("n", .i32 n), ("i", .i32 i')], cost, ?_, ?_⟩
  · apply C2Prop.ExecVoid.normalEnd (env := [("h", .arrI32 h), ("n", .i32 n), ("i", .i32 i)])
    · rfl
    · rfl
    · exact hLoop
  · refine ⟨h', ?_, hLen', hPerm', hTail', hMin'⟩
    have hLkH := lookup_append_onlyTmp hET' (k := "h") (by simp [isTmp])
      [("h", .arrI32 h'), ("n", .i32 n), ("i", .i32 i')]
    simpa [C2Prop.Env.lookup] using hLkH
