import C2Prop
import Spec
import Generated

private def onlyKeyJ (p : C2Prop.Env) : Prop :=
  ∀ kv ∈ p, kv.1 = "key" ∨ kv.1 = "j"

private theorem lookup_append_of_onlyKeyJ {p : C2Prop.Env} {k : String}
    (hp : onlyKeyJ p) (hk1 : k ≠ "key") (hk2 : k ≠ "j") (rest : C2Prop.Env) :
    C2Prop.Env.lookup (p ++ rest) k = C2Prop.Env.lookup rest k := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
      have hne : (kv.1 == k) = false := by
        rcases hp kv (by simp) with h | h <;> rw [h]
        · exact beq_false_of_ne (Ne.symm hk1)
        · exact beq_false_of_ne (Ne.symm hk2)
      simp [C2Prop.Env.lookup, hne]
      exact ih (fun x hx => hp x (by simp [hx]))

private theorem update_append_of_onlyKeyJ {p : C2Prop.Env} {k : String} {v : C2Prop.Val}
    (hp : onlyKeyJ p) (hk1 : k ≠ "key") (hk2 : k ≠ "j") (rest rest' : C2Prop.Env)
    (h : C2Prop.Env.update rest k v = .ok rest') :
    C2Prop.Env.update (p ++ rest) k v = .ok (p ++ rest') := by
  induction p with
  | nil => exact h
  | cons kv tl ih =>
      have hne : (kv.1 == k) = false := by
        rcases hp kv (by simp) with h | h <;> rw [h]
        · exact beq_false_of_ne (Ne.symm hk1)
        · exact beq_false_of_ne (Ne.symm hk2)
      simp only [List.cons_append, C2Prop.Env.update, hne, Bool.false_eq_true, ite_false]
      rw [ih (fun x hx => hp x (by simp [hx]))]
      rfl

/-! ## Pure list permutation lemma for the inner-loop shift step -/

private theorem count_set {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (idx : Nat) (v x : α) (h : idx < xs.length) :
    (xs.set idx v).count x =
      xs.count x - (if xs[idx] == x then 1 else 0) + (if v == x then 1 else 0) := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons hd tl ih =>
      cases idx with
      | zero =>
          simp only [List.set_cons_zero, List.getElem_cons_zero, List.count_cons]
          by_cases hh : hd == x <;> by_cases hv : v == x <;> simp [hh, hv]
      | succ idx' =>
          have h' : idx' < tl.length := by simpa using h
          simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons]
          rw [ih idx' h']
          have hge : (if tl[idx'] == x then 1 else 0) ≤ tl.count x := by
            by_cases he : tl[idx'] == x
            · simp [he]
              have hx : tl[idx'] = x := eq_of_beq he
              subst hx
              exact List.getElem_mem h'
            · simp [he]
          by_cases hi : tl[idx'] == x
          · simp [hi] at hge ⊢
            have hpos : 0 < tl.count x := List.count_pos_iff.mpr hge
            by_cases hh : hd == x <;> by_cases hv : v == x <;> simp [hh, hv] <;> omega
          · by_cases hh : hd == x <;> by_cases hv : v == x <;> simp [hh, hv, hi]

private theorem perm_shift_step (a : List C2Prop.I32) (j : Nat) (key : C2Prop.I32)
    (hj : j + 1 < a.length) :
    ((a.set (j + 1) a[j]).set j key).Perm (a.set (j + 1) key) := by
  rw [List.perm_iff_count]
  intro x
  have hj_lt : j < a.length := by omega
  have hj_set : j < (a.set (j + 1) a[j]).length := by simp [List.length_set, hj_lt]
  have h1 := count_set (a.set (j + 1) a[j]) j key x hj_set
  have h2 := count_set a (j + 1) a[j] x hj
  have h3 := count_set a (j + 1) key x hj
  have hget : (a.set (j + 1) a[j])[j]'hj_set = a[j]'hj_lt := by
    rw [List.getElem_set_ne (by omega)]
  rw [hget] at h1
  rw [h1, h2, h3]
  have hc1 : (if a[j] == x then 1 else 0) ≤ a.count x := by
    by_cases he : a[j] == x
    · simp [he]; rw [← eq_of_beq he]; exact List.getElem_mem hj_lt
    · simp [he]
  have hc2 : (if a[j + 1] == x then 1 else 0) ≤ a.count x := by
    by_cases he : a[j + 1] == x
    · simp [he]; rw [← eq_of_beq he]; exact List.getElem_mem hj
    · simp [he]
  by_cases ha : a[j] == x <;> by_cases hb : a[j + 1] == x <;> by_cases hk : key == x <;>
    simp [ha, hb, hk] at hc1 hc2 ⊢ <;> omega

/-! ## Loop invariants -/

private def innerInv (a0 a : List C2Prop.I32) (i : Nat) (j : Int) (key : C2Prop.I32) : Prop :=
  a.length = a0.length ∧
  -1 ≤ j ∧ j < i ∧
  (∀ (h : (j + 1).toNat < a.length), (a.set (j + 1).toNat key).Perm a0) ∧
  (∀ (p q : Nat) (hp : p < a.length) (hq : q < a.length),
    p ≤ q → (q : Int) ≤ j → a[p].toInt ≤ a[q].toInt) ∧
  (∀ (p q : Nat) (hp : p < a.length) (hq : q < a.length),
    j + 2 ≤ p → p ≤ q → q ≤ i → a[p].toInt ≤ a[q].toInt) ∧
  (∀ (p q : Nat) (hp : p < a.length) (hq : q < a.length),
    (p : Int) ≤ j → j + 2 ≤ q → q ≤ i → a[p].toInt ≤ a[q].toInt) ∧
  (∀ (q : Nat) (hq : q < a.length),
    j + 2 ≤ q → q ≤ i → key.toInt < a[q].toInt) ∧
  (∀ (idx : Nat) (h1 : idx < a.length) (h2 : idx < a0.length),
    i < idx → a[idx] = a0[idx])

/-! ## C statements -/

private def innerCond : C2Prop.CExpr :=
  .land (.ge (.var "j") (.litI32 (BitVec.ofInt 32 0))) (.gt (.index "a" (.var "j")) (.var "key"))

private def innerBody : C2Prop.CStmt :=
  .seq (.arrayAssign "a" (.add (.var "j") (.litI32 (BitVec.ofInt 32 1))) (.index "a" (.var "j")))
       (.assign "j" (.sub (.var "j") (.litI32 (BitVec.ofInt 32 1))))

private def innerLoop : C2Prop.CStmt :=
  .whileLoop innerCond innerBody

private def outerBody : C2Prop.CStmt :=
  .seq (.seq (.seq (.seq
    (.decl .i32 "key" (some (.index "a" (.var "i"))))
    (.decl .i32 "j" (some (.sub (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
    innerLoop)
    (.arrayAssign "a" (.add (.var "j") (.litI32 (BitVec.ofInt 32 1))) (.var "key")))
    (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))

private def outerLoop : C2Prop.CStmt :=
  .whileLoop (.lt (.var "i") (.var "n")) outerBody

/-! ## Inner loop correctness -/

private theorem innerLoop_correct (a0 : List C2Prop.I32) (n i key : C2Prop.I32)
    (p : C2Prop.Env) (hp : onlyKeyJ p)
    (hNLo : 0 ≤ n.toInt) (hILt : i.toInt < n.toInt) (hNHi0 : n.toInt ≤ a0.length)
    (k : Nat) (a : List C2Prop.I32) (j : C2Prop.I32)
    (hInv : innerInv a0 a i.toInt.toNat j.toInt key)
    (hk : (j.toInt + 1).toNat = k) :
    ∃ (a' : List C2Prop.I32) (j' : C2Prop.I32) (cost : Nat),
      C2Prop.ExecStmt
        (("j", .i32 j) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a), ("n", .i32 n)])
        innerLoop
        (.normal (("j", .i32 j') :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a'), ("n", .i32 n)]))
        cost ∧
      innerInv a0 a' i.toInt.toNat j'.toInt key ∧
      (∀ (_hj0 : 0 ≤ j'.toInt) (hjlt : j'.toInt.toNat < a'.length),
        a'[j'.toInt.toNat].toInt ≤ key.toInt) ∧
      cost ≤ 22 * k + 10 := by
  induction k generalizing a j with
  | zero =>
      rcases hInv with ⟨hLen, hJLo, hJHi, hPerm, hSL, hSH, hBr, hGtK, hTail⟩
      have hJNeg : ¬ (0 ≤ j.toInt) := by omega
      refine ⟨a, j, 5, ?_, ⟨hLen, hJLo, hJHi, hPerm, hSL, hSH, hBr, hGtK, hTail⟩,
        fun _ _ => by omega, by omega⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 4)
      · simp [innerCond, C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
              C2Prop.boolToI32, hJNeg, C2Prop.Val.isTruthy, bind, Except.bind]
      · decide
  | succ k ih =>
      rcases hInv with ⟨hLen, hJLo, hJHi, hPerm, hSL, hSH, hBr, hGtK, hTail⟩
      have hJ0 : 0 ≤ j.toInt := by omega
      have hJNatLt : j.toInt.toNat < a.length := by omega
      have hGetJ : C2Prop.arrayGetChecked (.arrI32 a) (.i32 j) = .ok (.i32 a[j.toInt.toNat]) := by
        simp [C2Prop.arrayGetChecked, hJ0, hJNatLt]
      have hLookupA : C2Prop.Env.lookup
          (("j", .i32 j) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a), ("n", .i32 n)]) "a" =
          some (.arrI32 a) := by
        simp only [List.cons_append, C2Prop.Env.lookup]
        simp [lookup_append_of_onlyKeyJ hp (by decide : "a" ≠ "key") (by decide : "a" ≠ "j"), C2Prop.Env.lookup]
      by_cases hGt : a[j.toInt.toNat].toInt > key.toInt
      · have hNLe : n.toInt ≤ 2147483647 := C2Prop.i32_toInt_le n
        have hJ1Range : C2Prop.inI32Range (j.toInt + 1) = true :=
          C2Prop.inI32Range_of_bounds (by omega) (by omega)
        let j1 : C2Prop.I32 := BitVec.ofInt 32 (j.toInt + 1)
        have hJ1Int : j1.toInt = j.toInt + 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
        have hAdd1 : C2Prop.i32AddChecked j (1#32) = .ok (.i32 j1) := by
          simp [C2Prop.i32AddChecked, hJ1Range, j1]
        have hJ1NatEq : j1.toInt.toNat = j.toInt.toNat + 1 := by omega
        have hJ1NatLt : j1.toInt.toNat < a.length := by omega
        let a1 : List C2Prop.I32 := a.set j1.toInt.toNat a[j.toInt.toNat]
        have hSet : C2Prop.arraySetChecked (.arrI32 a) (.i32 j1) (.i32 a[j.toInt.toNat]) = .ok (.arrI32 a1) := by
          have hj10 : 0 ≤ j1.toInt := by omega
          simp [C2Prop.arraySetChecked, hj10, hJ1NatLt, a1]
        have hUpdA : C2Prop.Env.update
            (("j", .i32 j) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a), ("n", .i32 n)])
            "a" (.arrI32 a1) =
            .ok (("j", .i32 j) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a1), ("n", .i32 n)]) := by
          simp only [List.cons_append, C2Prop.Env.update]
          rw [update_append_of_onlyKeyJ hp (by decide : "a" ≠ "key") (by decide : "a" ≠ "j") _ _ rfl]
          rfl
        have hArrAssign : C2Prop.ExecStmt
            (("j", .i32 j) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a), ("n", .i32 n)])
            (.arrayAssign "a" (.add (.var "j") (.litI32 (BitVec.ofInt 32 1))) (.index "a" (.var "j")))
            (.normal (("j", .i32 j) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a1), ("n", .i32 n)])) 8 := by
          apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 a) (idxVal := .i32 j1)
            (rhsVal := .i32 a[j.toInt.toNat]) (arrVal' := .arrI32 a1) (ci := 3) (cr := 3)
          · exact hLookupA
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp, hAdd1, bind, Except.bind]
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup,
                  lookup_append_of_onlyKeyJ hp (by decide : "a" ≠ "key") (by decide : "a" ≠ "j"),
                  hGetJ, bind, Except.bind]
          · exact hSet
          · exact hUpdA
        have hJmRange : C2Prop.inI32Range (j.toInt - 1) = true :=
          C2Prop.inI32Range_of_bounds (by omega) (by omega)
        let jm : C2Prop.I32 := BitVec.ofInt 32 (j.toInt - 1)
        have hJmInt : jm.toInt = j.toInt - 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
        have hSub1 : C2Prop.i32SubChecked j (1#32) = .ok (.i32 jm) := by
          simp [C2Prop.i32SubChecked, hJmRange, jm]
        have hDecJ : C2Prop.ExecStmt
            (("j", .i32 j) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a1), ("n", .i32 n)])
            (.assign "j" (.sub (.var "j") (.litI32 (BitVec.ofInt 32 1))))
            (.normal (("j", .i32 jm) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a1), ("n", .i32 n)])) 4 := by
          apply C2Prop.ExecStmt.assign (v := .i32 jm) (c := 3)
          · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp, hSub1, bind, Except.bind]
          · rfl
        have hLen1 : a1.length = a.length := List.length_set
        have hInv1 : innerInv a0 a1 i.toInt.toNat jm.toInt key := by
          refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hlt
            have hidx : (jm.toInt + 1).toNat = j.toInt.toNat := by omega
            have hStep := perm_shift_step a j.toInt.toNat key (by omega)
            have hPrev := hPerm (by omega)
            have heq1 : (j.toInt + 1).toNat = j.toInt.toNat + 1 := by omega
            rw [heq1] at hPrev
            simp only [a1, hJ1NatEq, hidx]
            exact hStep.trans hPrev
          · intro p1 q1 hp1 hq1 hpq hqj
            simp only [a1, hJ1NatEq]
            rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
            exact hSL p1 q1 (by omega) (by omega) hpq (by omega)
          · intro p1 q1 hp1 hq1 hpl hpq hqi
            simp only [a1, hJ1NatEq]
            by_cases hpeq : p1 = j.toInt.toNat + 1
            · subst hpeq
              rw [List.getElem_set_self]
              by_cases hqeq : q1 = j.toInt.toNat + 1
              · subst hqeq; simp
              · rw [List.getElem_set_ne (by omega)]
                exact hBr j.toInt.toNat q1 hJNatLt (by omega) (by omega) (by omega) hqi
            · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
              exact hSH p1 q1 (by omega) (by omega) (by omega) hpq hqi
          · intro p1 q1 hp1 hq1 hpl hql hqi
            simp only [a1, hJ1NatEq]
            rw [List.getElem_set_ne (by omega)]
            by_cases hqeq : q1 = j.toInt.toNat + 1
            · subst hqeq
              rw [List.getElem_set_self]
              exact hSL p1 j.toInt.toNat (by omega) hJNatLt (by omega) (by omega)
            · rw [List.getElem_set_ne (by omega)]
              exact hBr p1 q1 (by omega) (by omega) (by omega) (by omega) hqi
          · intro q1 hq1 hql hqi
            simp only [a1, hJ1NatEq]
            by_cases hqeq : q1 = j.toInt.toNat + 1
            · subst hqeq
              rw [List.getElem_set_self]
              omega
            · rw [List.getElem_set_ne (by omega)]
              exact hGtK q1 (by omega) (by omega) hqi
          · intro idx h1 h2 hidx
            simp only [a1, hJ1NatEq]
            rw [List.getElem_set_ne (by omega)]
            exact hTail idx (by omega) h2 hidx
        obtain ⟨a', j', cRest, hRest, hInv', hExit, hCostRest⟩ := ih a1 jm hInv1 (by omega)
        refine ⟨a', j', 9 + (8 + 4) + cRest + 1, ?_, hInv', hExit, by omega⟩
        apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 9) (c2 := 8 + 4)
        · simp [innerCond, C2Prop.evalExpr, C2Prop.Env.lookup,
                lookup_append_of_onlyKeyJ hp (by decide : "a" ≠ "key") (by decide : "a" ≠ "j"),
                hGetJ, C2Prop.evalCmpOp, C2Prop.boolToI32, hJ0, hGt, C2Prop.Val.isTruthy, bind, Except.bind]
        · decide
        · exact C2Prop.ExecStmt.seqNormal hArrAssign hDecJ
        · exact hRest
      · refine ⟨a, j, 10, ?_, ⟨hLen, hJLo, hJHi, hPerm, hSL, hSH, hBr, hGtK, hTail⟩,
          fun _ _ => by omega, by omega⟩
        apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 9)
        · simp [innerCond, C2Prop.evalExpr, C2Prop.Env.lookup,
                lookup_append_of_onlyKeyJ hp (by decide : "a" ≠ "key") (by decide : "a" ≠ "j"),
                hGetJ, C2Prop.evalCmpOp, C2Prop.boolToI32, hJ0, hGt, C2Prop.Val.isTruthy, bind, Except.bind]
        · decide

/-! ## Outer loop correctness -/

private theorem outerLoop_correct (a0 : List C2Prop.I32) (n : C2Prop.I32)
    (hNLo : 0 ≤ n.toInt) (hNHi0 : n.toInt ≤ a0.length)
    (k : Nat) (p : C2Prop.Env) (hp : onlyKeyJ p) (a : List C2Prop.I32) (i : C2Prop.I32)
    (hLen : a.length = a0.length) (hILo : 1 ≤ i.toInt)
    (hSorted : sortedPrefix a i.toInt.toNat)
    (hPerm : a.Perm a0)
    (hTail : ∀ (idx : Nat) (h1 : idx < a.length) (h2 : idx < a0.length),
      i.toInt.toNat ≤ idx → a[idx] = a0[idx])
    (hk : i.toNat + k = n.toNat) :
    ∃ (p' : C2Prop.Env) (a' : List C2Prop.I32) (i' : C2Prop.I32) (cost : Nat),
      C2Prop.ExecStmt
        (p ++ [("i", .i32 i), ("a", .arrI32 a), ("n", .i32 n)])
        outerLoop
        (.normal (p' ++ [("i", .i32 i'), ("a", .arrI32 a'), ("n", .i32 n)]))
        cost ∧
      onlyKeyJ p' ∧
      a'.length = a0.length ∧
      sortedPrefix a' n.toNat ∧
      a'.Perm a0 ∧
      (∀ (idx : Nat) (h1 : idx < a'.length) (h2 : idx < a0.length),
        n.toNat ≤ idx → a'[idx] = a0[idx]) ∧
      cost ≤ k * (22 * n.toNat + 32) + 4 := by
  induction k generalizing p a i with
  | zero =>
      have hinNat : i.toNat = n.toNat := by omega
      have hin : i = n := BitVec.eq_of_toNat_eq hinNat
      subst hin
      have hNtoNat : i.toInt.toNat = i.toNat := by
        have := BitVec.toInt_eq_toNat_cond i; have := i.isLt; omega
      rw [hNtoNat] at hSorted hTail
      refine ⟨p, a, i, 4, ?_, hp, hLen, hSorted, hPerm, hTail, by omega⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
      · simp [C2Prop.evalExpr,
              lookup_append_of_onlyKeyJ hp (by decide : "i" ≠ "key") (by decide : "i" ≠ "j"),
              lookup_append_of_onlyKeyJ hp (by decide : "n" ≠ "key") (by decide : "n" ≠ "j"),
              C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, bind, Except.bind]
      · decide
  | succ k ih =>
      have hiNatLtN : i.toNat < n.toNat := by omega
      have hNtoNat : n.toInt = (n.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond n; have := n.isLt; omega
      have hItoNat : i.toInt = (i.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond i; have := i.isLt; omega
      have hILt : i.toInt < n.toInt := by omega
      have hILtLen : i.toInt.toNat < a.length := by omega
      have hNLe : n.toInt ≤ 2147483647 := C2Prop.i32_toInt_le n
      let key : C2Prop.I32 := a[i.toInt.toNat]
      have hGetI : C2Prop.arrayGetChecked (.arrI32 a) (.i32 i) = .ok (.i32 key) := by
        have hI0 : 0 ≤ i.toInt := by omega
        simp [C2Prop.arrayGetChecked, hI0, hILtLen, key]
      have hDKey : C2Prop.ExecStmt
          (p ++ [("i", .i32 i), ("a", .arrI32 a), ("n", .i32 n)])
          (.decl .i32 "key" (some (.index "a" (.var "i"))))
          (.normal (("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a), ("n", .i32 n)])) 4 := by
        apply C2Prop.ExecStmt.declSome (v := .i32 key) (c := 3)
        · simp [C2Prop.evalExpr,
                lookup_append_of_onlyKeyJ hp (by decide : "a" ≠ "key") (by decide : "a" ≠ "j"),
                lookup_append_of_onlyKeyJ hp (by decide : "i" ≠ "key") (by decide : "i" ≠ "j"),
                C2Prop.Env.lookup, hGetI, bind, Except.bind]
        · rfl
      have hJ0Range : C2Prop.inI32Range (i.toInt - 1) = true :=
        C2Prop.inI32Range_of_bounds (by omega) (by omega)
      let j0 : C2Prop.I32 := BitVec.ofInt 32 (i.toInt - 1)
      have hJ0Int : j0.toInt = i.toInt - 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
      have hSubJ0 : C2Prop.i32SubChecked i (1#32) = .ok (.i32 j0) := by
        simp [C2Prop.i32SubChecked, hJ0Range, j0]
      have hDJ : C2Prop.ExecStmt
          (("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a), ("n", .i32 n)])
          (.decl .i32 "j" (some (.sub (.var "i") (.litI32 (BitVec.ofInt 32 1)))))
          (.normal (("j", .i32 j0) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a), ("n", .i32 n)])) 4 := by
        apply C2Prop.ExecStmt.declSome (v := .i32 j0) (c := 3)
        · simp only [List.cons_append, C2Prop.evalExpr, C2Prop.Env.lookup]
          simp [lookup_append_of_onlyKeyJ hp (by decide : "i" ≠ "key") (by decide : "i" ≠ "j"),
                C2Prop.Env.lookup, C2Prop.evalBinOp, hSubJ0, bind, Except.bind]
        · rfl
      have hInitInv : innerInv a0 a i.toInt.toNat j0.toInt key := by
        refine ⟨hLen, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hlt
          have hidx : (j0.toInt + 1).toNat = i.toInt.toNat := by omega
          simp only [hidx, key, List.set_getElem_self]
          exact hPerm
        · intro p1 q1 hp1 hq1 hpq hqj
          exact hSorted p1 q1 hp1 hq1 hpq (by omega)
        · intro _ _ _ _ hpl _ hqi; omega
        · intro _ _ _ _ _ hql hqi; omega
        · intro _ _ hql hqi; omega
        · intro idx h1 h2 hidx
          exact hTail idx h1 h2 (by omega)
      obtain ⟨a1, j1, cIn, hIn, hInv1, hExit, hCostIn⟩ :=
        innerLoop_correct a0 n i key p hp hNLo hILt hNHi0 (j0.toInt + 1).toNat a j0 hInitInv rfl
      rcases hInv1 with ⟨hLen1, hJ1Lo, hJ1Hi, hPerm1, hSL1, hSH1, hBr1, hGtK1, hTail1⟩
      have hP1 : onlyKeyJ (("j", .i32 j1) :: ("key", .i32 key) :: p) := fun kv hkv => by
        simp at hkv
        rcases hkv with rfl | rfl | h
        · right; rfl
        · left; rfl
        · exact hp kv h
      have hJ1pRange : C2Prop.inI32Range (j1.toInt + 1) = true :=
        C2Prop.inI32Range_of_bounds (by omega) (by omega)
      let idx : C2Prop.I32 := BitVec.ofInt 32 (j1.toInt + 1)
      have hIdxInt : idx.toInt = j1.toInt + 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
      have hAddIdx : C2Prop.i32AddChecked j1 (1#32) = .ok (.i32 idx) := by
        simp [C2Prop.i32AddChecked, hJ1pRange, idx]
      have hIdxNatLt : idx.toInt.toNat < a1.length := by omega
      let a2 : List C2Prop.I32 := a1.set idx.toInt.toNat key
      have hSetKey : C2Prop.arraySetChecked (.arrI32 a1) (.i32 idx) (.i32 key) = .ok (.arrI32 a2) := by
        have h0 : 0 ≤ idx.toInt := by omega
        simp [C2Prop.arraySetChecked, h0, hIdxNatLt, a2]
      have hLookupA1 : C2Prop.Env.lookup
          (("j", .i32 j1) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a1), ("n", .i32 n)]) "a" =
          some (.arrI32 a1) := by
        simp only [List.cons_append, C2Prop.Env.lookup]
        simp [lookup_append_of_onlyKeyJ hp (by decide : "a" ≠ "key") (by decide : "a" ≠ "j"), C2Prop.Env.lookup]
      have hUpdA2 : C2Prop.Env.update
          (("j", .i32 j1) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a1), ("n", .i32 n)])
          "a" (.arrI32 a2) =
          .ok (("j", .i32 j1) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a2), ("n", .i32 n)]) := by
        simp only [List.cons_append, C2Prop.Env.update]
        rw [update_append_of_onlyKeyJ hp (by decide : "a" ≠ "key") (by decide : "a" ≠ "j") _ _ rfl]
        rfl
      have hWriteKey : C2Prop.ExecStmt
          (("j", .i32 j1) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a1), ("n", .i32 n)])
          (.arrayAssign "a" (.add (.var "j") (.litI32 (BitVec.ofInt 32 1))) (.var "key"))
          (.normal (("j", .i32 j1) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a2), ("n", .i32 n)])) 6 := by
        apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 a1) (idxVal := .i32 idx)
          (rhsVal := .i32 key) (arrVal' := .arrI32 a2) (ci := 3) (cr := 1)
        · exact hLookupA1
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp, hAddIdx, bind, Except.bind]
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup]
        · exact hSetKey
        · exact hUpdA2
      have hI1Range : C2Prop.inI32Range (i.toInt + 1) = true :=
        C2Prop.inI32Range_of_bounds (by omega) (by omega)
      let i1 : C2Prop.I32 := BitVec.ofInt 32 (i.toInt + 1)
      have hI1Int : i1.toInt = i.toInt + 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
      have hI1Nat : i1.toNat = i.toNat + 1 := by
        have := BitVec.toInt_eq_toNat_cond i1; have := i1.isLt; omega
      have hAddI : C2Prop.i32AddChecked i (1#32) = .ok (.i32 i1) := by
        simp [C2Prop.i32AddChecked, hI1Range, i1]
      have hUpdI : C2Prop.Env.update
          (("j", .i32 j1) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a2), ("n", .i32 n)])
          "i" (.i32 i1) =
          .ok (("j", .i32 j1) :: ("key", .i32 key) :: p ++ [("i", .i32 i1), ("a", .arrI32 a2), ("n", .i32 n)]) := by
        simp only [List.cons_append, C2Prop.Env.update]
        rw [update_append_of_onlyKeyJ hp (by decide : "i" ≠ "key") (by decide : "i" ≠ "j") _ _ rfl]
        rfl
      have hIncI : C2Prop.ExecStmt
          (("j", .i32 j1) :: ("key", .i32 key) :: p ++ [("i", .i32 i), ("a", .arrI32 a2), ("n", .i32 n)])
          (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))
          (.normal (("j", .i32 j1) :: ("key", .i32 key) :: p ++ [("i", .i32 i1), ("a", .arrI32 a2), ("n", .i32 n)])) 4 := by
        apply C2Prop.ExecStmt.assign (v := .i32 i1) (c := 3)
        · simp only [List.cons_append, C2Prop.evalExpr, C2Prop.Env.lookup]
          simp [lookup_append_of_onlyKeyJ hp (by decide : "i" ≠ "key") (by decide : "i" ≠ "j"),
                C2Prop.Env.lookup, C2Prop.evalBinOp, hAddI, bind, Except.bind]
        · exact hUpdI
      have hLen2 : a2.length = a0.length := by simp [a2, List.length_set, hLen1]
      have hPerm2 : a2.Perm a0 := by
        have := hPerm1 (by omega)
        simpa [a2, hIdxInt] using this
      have hSorted2 : sortedPrefix a2 i1.toInt.toNat := by
        intro p1 q1 hp1 hq1 hpq hqi1
        have hqi : q1 ≤ i.toInt.toNat := by omega
        have hp_lt1 : p1 < a1.length := by simpa [a2, List.length_set] using hp1
        have hq_lt1 : q1 < a1.length := by simpa [a2, List.length_set] using hq1
        by_cases hpeq : p1 = idx.toInt.toNat
        · subst hpeq
          simp only [a2, List.getElem_set_self]
          by_cases hqeq : q1 = idx.toInt.toNat
          · subst hqeq; simp [List.getElem_set_self]
          · rw [List.getElem_set_ne (by omega)]
            have hlt_k := hGtK1 q1 hq_lt1 (by omega) hqi
            omega
        · by_cases hqeq : q1 = idx.toInt.toNat
          · subst hqeq
            simp only [a2, List.getElem_set_self]
            rw [List.getElem_set_ne (by omega)]
            have hj10 : 0 ≤ j1.toInt := by omega
            have hle_j1 : (a1[j1.toInt.toNat]'(by omega)).toInt ≤ key.toInt := hExit hj10 (by omega)
            have hple : (a1[p1]'hp_lt1).toInt ≤ (a1[j1.toInt.toNat]'(by omega)).toInt :=
              hSL1 p1 j1.toInt.toNat hp_lt1 (by omega) (by omega) (by omega)
            omega
          · simp only [a2]
            rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
            by_cases hqj : (q1 : Int) ≤ j1.toInt
            · exact hSL1 p1 q1 hp_lt1 hq_lt1 hpq hqj
            · by_cases hpj : (p1 : Int) ≤ j1.toInt
              · exact hBr1 p1 q1 hp_lt1 hq_lt1 hpj (by omega) hqi
              · exact hSH1 p1 q1 hp_lt1 hq_lt1 (by omega) hpq hqi
      have hTail2 : ∀ (idx' : Nat) (h1 : idx' < a2.length) (h2 : idx' < a0.length),
          i1.toInt.toNat ≤ idx' → a2[idx'] = a0[idx'] := by
        intro idx' h1 h2 hidx'
        simp only [a2]
        rw [List.getElem_set_ne (by omega)]
        exact hTail1 idx' (by simpa [a2, List.length_set] using h1) h2 (by omega)
      obtain ⟨p', a', i', cRest, hRest, hP', hLen', hSorted', hPerm', hTail', hCostRest⟩ :=
        ih (("j", .i32 j1) :: ("key", .i32 key) :: p) hP1 a2 i1 hLen2 (by omega) hSorted2 hPerm2 hTail2 (by omega)
      have hOuterCost : 3 + ((((4 + 4) + cIn) + 6) + 4) + cRest + 1 ≤ (k + 1) * (22 * n.toNat + 32) + 4 := by
        have hStep : cIn ≤ 22 * n.toNat + 10 := by
          have : (j0.toInt + 1).toNat ≤ n.toNat := by omega
          have := Nat.mul_le_mul_left 22 this
          omega
        have hMul : (k + 1) * (22 * n.toNat + 32) = k * (22 * n.toNat + 32) + (22 * n.toNat + 32) :=
          Nat.succ_mul k (22 * n.toNat + 32)
        omega
      refine ⟨p', a', i', 3 + ((((4 + 4) + cIn) + 6) + 4) + cRest + 1, ?_, hP', hLen', hSorted', hPerm', hTail', hOuterCost⟩
      apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := (((4 + 4) + cIn) + 6) + 4)
      · simp [C2Prop.evalExpr,
              lookup_append_of_onlyKeyJ hp (by decide : "i" ≠ "key") (by decide : "i" ≠ "j"),
              lookup_append_of_onlyKeyJ hp (by decide : "n" ≠ "key") (by decide : "n" ≠ "j"),
              C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hILt, bind, Except.bind]
      · decide
      · exact C2Prop.ExecStmt.seqNormal
          (C2Prop.ExecStmt.seqNormal
            (C2Prop.ExecStmt.seqNormal
              (C2Prop.ExecStmt.seqNormal hDKey hDJ) hIn) hWriteKey) hIncI
      · exact hRest

/-! ## Top-level theorem -/

theorem verified : C2Prop.Generated.obligation := by
  intro a n hPre
  rcases hPre with ⟨hNLo, hNHi⟩
  have hDecl : C2Prop.ExecStmt [("a", .arrI32 a), ("n", .i32 n)]
      (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 1))))
      (.normal [("i", .i32 (BitVec.ofInt 32 1)), ("a", .arrI32 a), ("n", .i32 n)]) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr]
    · rfl
  by_cases hZero : n.toInt = 0
  · have hN0 : n = 0#32 := BitVec.eq_of_toInt_eq hZero
    subst hN0
    have hFalse : C2Prop.ExecStmt
        [("i", .i32 (BitVec.ofInt 32 1)), ("a", .arrI32 a), ("n", .i32 (0#32))]
        outerLoop
        (.normal [("i", .i32 (BitVec.ofInt 32 1)), ("a", .arrI32 a), ("n", .i32 (0#32))]) 4 := by
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
              C2Prop.boolToI32, bind, Except.bind]
      · decide
    refine ⟨[("i", .i32 (BitVec.ofInt 32 1)), ("a", .arrI32 a), ("n", .i32 (0#32))], 2 + 4, ?_, ?_⟩
    · apply C2Prop.ExecVoid.normalEnd (env := [("a", .arrI32 a), ("n", .i32 (0#32))])
      · rfl
      · rfl
      · exact C2Prop.ExecStmt.seqNormal hDecl hFalse
    · simp [insertion_sortSpec, insertion_sortCost, C2Prop.Env.lookup, sortedPrefix]
  · have hNtoNat : n.toInt = (n.toNat : Int) := by
      have := BitVec.toInt_eq_toNat_cond n; have := n.isLt; omega
    have h1Nat : (BitVec.ofInt 32 1).toNat = 1 := rfl
    have hSortedInit : sortedPrefix a (BitVec.ofInt 32 1).toInt.toNat := by
      intro p1 q1 _ _ hpq hq
      have h1 : (BitVec.ofInt 32 1).toInt.toNat = 1 := rfl
      have heq : p1 = q1 := by omega
      subst heq; exact Int.le_refl _
    obtain ⟨p', a', i', cLoop, hLoop, hP', hLen', hSorted', hPerm', hTail', hCostLoop⟩ :=
      outerLoop_correct a n hNLo hNHi (n.toNat - 1) [] (fun _ h => by simp at h) a (BitVec.ofInt 32 1)
        rfl (by decide) hSortedInit (List.Perm.refl a) (fun _ _ _ _ => rfl) (by omega)
    refine ⟨p' ++ [("i", .i32 i'), ("a", .arrI32 a'), ("n", .i32 n)], 2 + cLoop, ?_, ?_⟩
    · apply C2Prop.ExecVoid.normalEnd (env := [("a", .arrI32 a), ("n", .i32 n)])
      · rfl
      · rfl
      · exact C2Prop.ExecStmt.seqNormal hDecl hLoop
    · simp [insertion_sortSpec, insertion_sortCost,
            lookup_append_of_onlyKeyJ hP' (by decide : "a" ≠ "key") (by decide : "a" ≠ "j"),
            C2Prop.Env.lookup]
      refine ⟨⟨hLen', hSorted', hPerm', hTail'⟩, ?_⟩
      have hQuad : (n.toNat - 1) * (22 * n.toNat + 32) ≤ 22 * n.toNat * n.toNat + 24 * n.toNat := by
        have hm := Nat.mul_le_mul_right (22 * n.toNat + 32) (show n.toNat - 1 ≤ n.toNat by omega)
        have hExp : (n.toNat - 1) * (22 * n.toNat + 32) + (22 * n.toNat + 32) =
            n.toNat * (22 * n.toNat + 32) := by
          have : (n.toNat - 1).succ = n.toNat := by omega
          rw [← Nat.succ_mul, this]
        have hDist : n.toNat * (22 * n.toNat + 32) = 22 * n.toNat * n.toNat + 32 * n.toNat := by
          rw [Nat.mul_add, Nat.mul_comm n.toNat (22 * n.toNat), Nat.mul_comm n.toNat 32]
        omega
      omega
