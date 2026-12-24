import C2Prop
import Spec
import Generated

open C2Prop

namespace C2Prop.Proof

private theorem ofInt_toInt_eq (x : Int) (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  simp only [Int.bmod]
  omega

private theorem inI32Range_of_bounds (x : Int) (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    inI32Range x = true := by
  simp [inI32Range, I32_MIN, I32_MAX]
  exact decide_eq_true ⟨hlo, hhi⟩

private theorem i32_toInt_eq_toNat (x : I32) (h : 0 ≤ x.toInt) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_msb_cond] at h ⊢
  split at h
  · have := x.isLt
    omega
  · simp_all

private theorem i32_add_ok (a b : I32) (hlo : -2147483648 ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt ≤ 2147483647) :
    i32AddChecked a b = .ok (.i32 (BitVec.ofInt 32 (a.toInt + b.toInt))) := by
  simp [i32AddChecked, inI32Range_of_bounds _ hlo hhi]

private theorem i32_mul_ok (a b : I32) (hlo : -2147483648 ≤ a.toInt * b.toInt)
    (hhi : a.toInt * b.toInt ≤ 2147483647) :
    i32MulChecked a b = .ok (.i32 (BitVec.ofInt 32 (a.toInt * b.toInt))) := by
  simp [i32MulChecked, inI32Range_of_bounds _ hlo hhi]

private theorem eval_i32_le_true (env : Env) (e1 e2 : CExpr) (v1 v2 : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 v1, c1))
    (h2 : evalExpr env e2 = .ok (.i32 v2, c2))
    (h : v1.toInt ≤ v2.toInt) :
    evalExpr env (.le e1 e2) = .ok (.i32 1#32, c1 + c2 + 1) := by
  simp [evalExpr, evalCmpOpAll, h1, h2, h, bind, Except.bind, boolToI32]

private theorem eval_i32_le_false (env : Env) (e1 e2 : CExpr) (v1 v2 : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 v1, c1))
    (h2 : evalExpr env e2 = .ok (.i32 v2, c2))
    (h : ¬ v1.toInt ≤ v2.toInt) :
    evalExpr env (.le e1 e2) = .ok (.i32 0#32, c1 + c2 + 1) := by
  simp [evalExpr, evalCmpOpAll, h1, h2, h, bind, Except.bind, boolToI32]

private theorem eval_i32_eq_true (env : Env) (e1 e2 : CExpr) (v1 v2 : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 v1, c1))
    (h2 : evalExpr env e2 = .ok (.i32 v2, c2))
    (h : v1.toInt = v2.toInt) :
    evalExpr env (.eq e1 e2) = .ok (.i32 1#32, c1 + c2 + 1) := by
  simp [evalExpr, evalCmpOpAll, h1, h2, h, bind, Except.bind, boolToI32]

private theorem eval_i32_eq_false (env : Env) (e1 e2 : CExpr) (v1 v2 : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 v1, c1))
    (h2 : evalExpr env e2 = .ok (.i32 v2, c2))
    (h : v1.toInt ≠ v2.toInt) :
    evalExpr env (.eq e1 e2) = .ok (.i32 0#32, c1 + c2 + 1) := by
  simp [evalExpr, evalCmpOpAll, h1, h2, h, bind, Except.bind, boolToI32]

private def onlyJ (e : Env) : Prop :=
  ∀ p ∈ e, p.1 = "j"

private theorem lookup_append_onlyJ {e1 : Env} (h : onlyJ e1) {k : String}
    (hk : k ≠ "j") (e2 : Env) :
    Env.lookup (e1 ++ e2) k = Env.lookup e2 k := by
  induction e1 with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have hps : onlyJ ps := fun q hq => h q (by simp [hq])
    have hne : (p.1 == k) = false := by
      simp [beq_eq_false_iff_ne]
      intro heq; exact hk (heq.symm.trans hp)
    simp [Env.lookup, hne, ih hps]

private theorem update_append_onlyJ {e1 : Env} (h : onlyJ e1) {k : String}
    (hk : k ≠ "j") (e2 e2' : Env) (v : Val)
    (hUpd : Env.update e2 k v = .ok e2') :
    Env.update (e1 ++ e2) k v = .ok (e1 ++ e2') := by
  induction e1 with
  | nil => exact hUpd
  | cons p ps ih =>
    have hp := h p (by simp)
    have hps : onlyJ ps := fun q hq => h q (by simp [hq])
    have hne : (p.1 == k) = false := by
      simp [beq_eq_false_iff_ne]
      intro heq; exact hk (heq.symm.trans hp)
    simp only [List.cons_append, Env.update, hne, Bool.false_eq_true, ↓reduceIte]
    rw [ih hps]
    rfl

private theorem le_316_of_sq_le_100000 {x : Int} (hx0 : 0 ≤ x) (hsq : x * x ≤ 100000) : x ≤ 316 := by
  apply Classical.byContradiction; intro h
  have hge : 317 ≤ x := by omega
  have hmul : 317 * 317 ≤ x * x := Int.mul_le_mul hge hge (by decide) hx0
  omega

private theorem sq_gt_100000_of_ge_317 {x : Int} (hge : 317 ≤ x) : ¬ x * x ≤ 100000 := by
  have hmul : 317 * 317 ≤ x * x := Int.mul_le_mul hge hge (by decide) (by omega)
  omega

private theorem lt_of_sq_lt_sq {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  apply Classical.byContradiction; intro hge
  have hba : b ≤ a := by omega
  have hmul : b * b ≤ a * a := Int.mul_le_mul hba hba hb ha
  omega

private theorem lt_of_sq_le_lt_sq {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a * a ≤ c) (h2 : c < b * b) : a < b := by
  exact lt_of_sq_lt_sq ha hb (by omega)

private theorem not_isPrime_of_dvd_lt {k d : Int} (hd2 : 2 ≤ d) (hdd : d * d ≤ k)
    (hmod : k % d = 0) : ¬ isPrimeProp k := by
  intro hp
  exact hp.2 d hd2 hdd hmod

private theorem init_loop_exec (n : I32) (isComp0 : List I32) (i0 : I32) (tail : Env)
    (hn0 : 0 ≤ n.toInt) (hnMax : n.toInt ≤ 100000) (hnLen : n.toInt < isComp0.length)
    (hi0 : 0 ≤ i0.toInt) (hi1 : i0.toInt ≤ n.toInt + 1) :
    ∀ (arr : List I32) (i : I32),
      0 ≤ i.toInt → i.toInt ≤ n.toInt + 1 →
      arr.length = isComp0.length →
      (∀ (k : Nat) (hk : k < arr.length), k < i.toNat → arr[k].toInt = 0) →
      ∃ (arr' : List I32) (i' : I32) (cost : Nat),
        ExecStmt
          ([("i", .i32 i), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail)
          (.whileLoop (.le (.var "i") (.var "n"))
            (.seq (.arrayAssign "is_comp" (.var "i") (.litI32 (BitVec.ofInt 32 0)))
                  (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
          (.normal ([("i", .i32 i'), ("is_comp", .arrI32 arr'), ("n", .i32 n)] ++ tail))
          cost ∧
        arr'.length = isComp0.length ∧
        (∀ (k : Nat) (hk : k < arr'.length), k ≤ n.toNat → arr'[k].toInt = 0) := by
  intro arr i hi_0 hi_1 hLen hZero
  have hnNat := i32_toInt_eq_toNat n hn0
  have hMeas : ∀ (m : Nat) (arr : List I32) (i : I32),
      0 ≤ i.toInt → i.toInt ≤ n.toInt + 1 →
      (n.toInt + 1 - i.toInt).toNat = m →
      arr.length = isComp0.length →
      (∀ (k : Nat) (hk : k < arr.length), k < i.toNat → arr[k].toInt = 0) →
      ∃ (arr' : List I32) (i' : I32) (cost : Nat),
        ExecStmt
          ([("i", .i32 i), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail)
          (.whileLoop (.le (.var "i") (.var "n"))
            (.seq (.arrayAssign "is_comp" (.var "i") (.litI32 (BitVec.ofInt 32 0)))
                  (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
          (.normal ([("i", .i32 i'), ("is_comp", .arrI32 arr'), ("n", .i32 n)] ++ tail))
          cost ∧
        arr'.length = isComp0.length ∧
        (∀ (k : Nat) (hk : k < arr'.length), k ≤ n.toNat → arr'[k].toInt = 0) := by
    intro m
    induction m with
    | zero =>
      intro arr i hi_0 hi_1 hm hLen hZero
      have hiNat := i32_toInt_eq_toNat i hi_0
      have hNotLe : ¬ i.toInt ≤ n.toInt := by omega
      exact ⟨arr, i, _, ExecStmt.whileFalse
        (hCond := eval_i32_le_false _ _ _ i n 1 1 (by simp [evalExpr, Env.lookup]) (by simp [evalExpr, Env.lookup]) hNotLe)
        (hFalse := by simp [Val.isTruthy]),
        hLen, fun k hk hle => hZero k hk (by omega)⟩
    | succ m ih =>
      intro arr i hi_0 hi_1 hm hLen hZero
      have hiNat := i32_toInt_eq_toNat i hi_0
      have hLe : i.toInt ≤ n.toInt := by omega
      have hiLtLen : i.toNat < arr.length := by omega
      let arr1 := arr.set i.toNat 0#32
      have harr1_len : arr1.length = isComp0.length := by simp [arr1, hLen]
      let i1 : I32 := BitVec.ofInt 32 (i.toInt + 1)
      have hi1_toInt : i1.toInt = i.toInt + 1 := ofInt_toInt_eq _ (by omega) (by omega)
      have hi1_0 : 0 ≤ i1.toInt := by omega
      have hi1_1 : i1.toInt ≤ n.toInt + 1 := by omega
      have hi1_nat := i32_toInt_eq_toNat i1 hi1_0
      have hAdd : i32AddChecked i 1#32 = .ok (.i32 i1) := by
        have := i32_add_ok i 1#32 (by change -2147483648 ≤ i.toInt + 1; omega) (by change i.toInt + 1 ≤ 2147483647; omega)
        simpa [i1] using this
      have hSet : arraySetChecked (.arrI32 arr) (.i32 i) (.i32 0#32) = .ok (.arrI32 arr1) := by
        have hEq : i.toInt.toNat = i.toNat := by omega
        simp [arraySetChecked, hi_0, hEq, hiLtLen, arr1]
      have hArr : ExecStmt
          ([("i", .i32 i), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail)
          (.arrayAssign "is_comp" (.var "i") (.litI32 (BitVec.ofInt 32 0)))
          (.normal ([("i", .i32 i), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail))
          (1 + 1 + 2) := by
        exact ExecStmt.arrayAssign
          (idx := .var "i") (ci := 1) (cr := 1)
          (hLookup := by simp [Env.lookup])
          (hIdx := by simp [evalExpr, Env.lookup])
          (hRhs := by simp [evalExpr])
          (hSet := hSet)
          (hUpd := by simp [Env.update, Val.type, show (CType.arrI32 == CType.arrI32) = true by rfl, bind, Except.bind])
      have hStep : ExecStmt
          ([("i", .i32 i), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail)
          (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))
          (.normal ([("i", .i32 i1), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail))
          (1 + 1 + 1 + 1) := by
        exact ExecStmt.assign (v := .i32 i1)
          (hEval := by simp [evalExpr, Env.lookup, evalBinOpAll, bind, Except.bind, hAdd])
          (hUpd := by simp [Env.update, Val.type, show (CType.i32 == CType.i32) = true by rfl])
      have hZero1 : ∀ (k : Nat) (hk : k < arr1.length), k < i1.toNat → arr1[k].toInt = 0 := by
        intro k hk hlt
        by_cases hkeq : i.toNat = k
        · subst hkeq; simp [arr1, List.getElem_set_self]
        · have hk' : k < arr.length := by simpa [arr1] using hk
          rw [show arr1[k] = arr[k] from List.getElem_set_ne (by omega) _]
          exact hZero k hk' (by omega)
      obtain ⟨arr', i', cost', hExec', hLen', hZero'⟩ :=
        ih arr1 i1 hi1_0 hi1_1 (by omega) harr1_len hZero1
      exact ⟨arr', i', _, ExecStmt.whileTrueNormal
        (hCond := eval_i32_le_true _ _ _ i n 1 1 (by simp [evalExpr, Env.lookup]) (by simp [evalExpr, Env.lookup]) hLe)
        (hTrue := by simp [Val.isTruthy])
        (hBody := ExecStmt.seqNormal hArr hStep)
        (hRest := hExec'),
        hLen', hZero'⟩
  exact hMeas (n.toInt + 1 - i.toInt).toNat arr i hi_0 hi_1 rfl hLen hZero

private theorem mark_inner_exec (n i : I32) (len0 : Nat) (extra : Env)
    (hExtra : onlyJ extra)
    (hn0 : 0 ≤ n.toInt) (hnMax : n.toInt ≤ 100000) (hnLen : n.toInt < len0)
    (hi2 : 2 ≤ i.toInt) (hii : i.toInt * i.toInt ≤ n.toInt)
    (iInit : I32) (tail : Env)
    (arr : List I32) (j : I32)
    (hj0 : i.toInt * i.toInt ≤ j.toInt)
    (hj1 : j.toInt ≤ n.toInt + i.toInt)
    (hjMod : j.toInt % i.toInt = 0)
    (hLen : arr.length = len0)
    (hSound : ∀ (k : Nat) (hk : k < arr.length), 2 ≤ k → k ≤ n.toNat → arr[k].toInt ≠ 0 → ¬ isPrimeProp (k : Int))
    (hPrev : ∀ (k : Nat) (hk : k < arr.length), 2 ≤ k → k ≤ n.toNat →
      (∃ d : Int, 2 ≤ d ∧ d < i.toInt ∧ d * d ≤ (k : Int) ∧ (k : Int) % d = 0) → arr[k].toInt ≠ 0)
    (hCur : ∀ (k : Nat) (hk : k < arr.length), i.toInt * i.toInt ≤ (k : Int) → (k : Int) < j.toInt →
      (k : Int) % i.toInt = 0 → arr[k].toInt ≠ 0) :
    ∃ (arr' : List I32) (j' : I32) (cost : Nat),
      ExecStmt
        ([("j", .i32 j)] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail)
        (.whileLoop (.le (.var "j") (.var "n"))
          (.seq (.arrayAssign "is_comp" (.var "j") (.litI32 (BitVec.ofInt 32 1)))
                (.assign "j" (.add (.var "j") (.var "i")))))
        (.normal ([("j", .i32 j')] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr'), ("n", .i32 n)] ++ tail))
        cost ∧
      arr'.length = len0 ∧
      (∀ (k : Nat) (hk : k < arr'.length), 2 ≤ k → k ≤ n.toNat → arr'[k].toInt ≠ 0 → ¬ isPrimeProp (k : Int)) ∧
      (∀ (k : Nat) (hk : k < arr'.length), 2 ≤ k → k ≤ n.toNat →
        (∃ d : Int, 2 ≤ d ∧ d < i.toInt + 1 ∧ d * d ≤ (k : Int) ∧ (k : Int) % d = 0) → arr'[k].toInt ≠ 0) := by
  have hnNat := i32_toInt_eq_toNat n hn0
  have hiBound : i.toInt ≤ 316 := le_316_of_sq_le_100000 (by omega) (by omega)
  have hStrong : ∀ (m : Nat),
      ∀ (arr : List I32) (j : I32),
        i.toInt * i.toInt ≤ j.toInt →
        j.toInt ≤ n.toInt + i.toInt →
        j.toInt % i.toInt = 0 →
        (n.toInt + i.toInt - j.toInt).toNat = m →
        arr.length = len0 →
        (∀ (k : Nat) (hk : k < arr.length), 2 ≤ k → k ≤ n.toNat → arr[k].toInt ≠ 0 → ¬ isPrimeProp (k : Int)) →
        (∀ (k : Nat) (hk : k < arr.length), 2 ≤ k → k ≤ n.toNat →
          (∃ d : Int, 2 ≤ d ∧ d < i.toInt ∧ d * d ≤ (k : Int) ∧ (k : Int) % d = 0) → arr[k].toInt ≠ 0) →
        (∀ (k : Nat) (hk : k < arr.length), i.toInt * i.toInt ≤ (k : Int) → (k : Int) < j.toInt →
          (k : Int) % i.toInt = 0 → arr[k].toInt ≠ 0) →
        ∃ (arr' : List I32) (j' : I32) (cost : Nat),
          ExecStmt
            ([("j", .i32 j)] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail)
            (.whileLoop (.le (.var "j") (.var "n"))
              (.seq (.arrayAssign "is_comp" (.var "j") (.litI32 (BitVec.ofInt 32 1)))
                    (.assign "j" (.add (.var "j") (.var "i")))))
            (.normal ([("j", .i32 j')] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr'), ("n", .i32 n)] ++ tail))
            cost ∧
          arr'.length = len0 ∧
          (∀ (k : Nat) (hk : k < arr'.length), 2 ≤ k → k ≤ n.toNat → arr'[k].toInt ≠ 0 → ¬ isPrimeProp (k : Int)) ∧
          (∀ (k : Nat) (hk : k < arr'.length), 2 ≤ k → k ≤ n.toNat →
            (∃ d : Int, 2 ≤ d ∧ d < i.toInt + 1 ∧ d * d ≤ (k : Int) ∧ (k : Int) % d = 0) → arr'[k].toInt ≠ 0) := by
    intro m
    refine Nat.strongRecOn (motive := fun m => ∀ (arr : List I32) (j : I32), i.toInt * i.toInt ≤ j.toInt → j.toInt ≤ n.toInt + i.toInt → j.toInt % i.toInt = 0 → (n.toInt + i.toInt - j.toInt).toNat = m → arr.length = len0 → (∀ (k : Nat) (hk : k < arr.length), 2 ≤ k → k ≤ n.toNat → arr[k].toInt ≠ 0 → ¬ isPrimeProp (k : Int)) → (∀ (k : Nat) (hk : k < arr.length), 2 ≤ k → k ≤ n.toNat → (∃ d : Int, 2 ≤ d ∧ d < i.toInt ∧ d * d ≤ (k : Int) ∧ (k : Int) % d = 0) → arr[k].toInt ≠ 0) → (∀ (k : Nat) (hk : k < arr.length), i.toInt * i.toInt ≤ (k : Int) → (k : Int) < j.toInt → (k : Int) % i.toInt = 0 → arr[k].toInt ≠ 0) → ∃ (arr' : List I32) (j' : I32) (cost : Nat), ExecStmt ([("j", .i32 j)] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail) (.whileLoop (.le (.var "j") (.var "n")) (.seq (.arrayAssign "is_comp" (.var "j") (.litI32 (BitVec.ofInt 32 1))) (.assign "j" (.add (.var "j") (.var "i"))))) (.normal ([("j", .i32 j')] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr'), ("n", .i32 n)] ++ tail)) cost ∧ arr'.length = len0 ∧ (∀ (k : Nat) (hk : k < arr'.length), 2 ≤ k → k ≤ n.toNat → arr'[k].toInt ≠ 0 → ¬ isPrimeProp (k : Int)) ∧ (∀ (k : Nat) (hk : k < arr'.length), 2 ≤ k → k ≤ n.toNat → (∃ d : Int, 2 ≤ d ∧ d < i.toInt + 1 ∧ d * d ≤ (k : Int) ∧ (k : Int) % d = 0) → arr'[k].toInt ≠ 0)) m ?_
    intro m ih arr j hj0 hj1 hjMod hm hLen hSound hPrev hCur
    have hPreJ : onlyJ ([("j", .i32 j)] ++ extra) := fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · simp at hp; rw [hp]
      · exact hExtra p hp
    have hLkN : Env.lookup (([("j", .i32 j)] ++ extra) ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail) "n" = some (.i32 n) := by
      rw [List.append_assoc, lookup_append_onlyJ hPreJ (by decide)]; simp [Env.lookup]
    by_cases hLe : j.toInt ≤ n.toInt
    · have hjNonNeg : 0 ≤ j.toInt := by have : 0 ≤ i.toInt * i.toInt := Int.mul_nonneg (by omega) (by omega); omega
      have hjNat := i32_toInt_eq_toNat j hjNonNeg
      have hjLtLen : j.toNat < arr.length := by omega
      let arr1 := arr.set j.toNat 1#32
      have harr1_len : arr1.length = len0 := by simp [arr1, hLen]
      let j1 : I32 := BitVec.ofInt 32 (j.toInt + i.toInt)
      have hj1_toInt : j1.toInt = j.toInt + i.toInt := ofInt_toInt_eq _ (by omega) (by omega)
      have hj1_mod : j1.toInt % i.toInt = 0 := by rw [hj1_toInt, Int.add_emod_right]; exact hjMod
      have hAdd : i32AddChecked j i = .ok (.i32 j1) := by
        have := i32_add_ok j i (by omega) (by omega)
        simpa [j1] using this
      let envCur := [("j", .i32 j)] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail
      have hLkComp : Env.lookup envCur "is_comp" = some (.arrI32 arr) := by
        rw [show envCur = ([("j", .i32 j)] ++ extra) ++ ([("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail) by
          dsimp [envCur]; simp only [List.append_assoc, List.cons_append, List.nil_append]]
        rw [lookup_append_onlyJ hPreJ (k := "is_comp") (by decide)]; simp [Env.lookup]
      have hUpdComp : Env.update envCur "is_comp" (.arrI32 arr1) =
          .ok ([("j", .i32 j)] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail) := by
        dsimp [envCur]; rw [List.append_assoc, List.append_assoc]
        exact update_append_onlyJ hPreJ (by decide) _ _ _ (by simp [Env.update, Val.type, show (CType.arrI32 == CType.arrI32) = true by rfl, bind, Except.bind])
      have hSet : arraySetChecked (.arrI32 arr) (.i32 j) (.i32 1#32) = .ok (.arrI32 arr1) := by
        have hEq : j.toInt.toNat = j.toNat := by omega
        simp [arraySetChecked, hjNonNeg, hEq, hjLtLen, arr1]
      have hArr : ExecStmt envCur
          (.arrayAssign "is_comp" (.var "j") (.litI32 (BitVec.ofInt 32 1)))
          (.normal ([("j", .i32 j)] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail))
          (1 + 1 + 2) := by
        exact ExecStmt.arrayAssign (idx := .var "j") (ci := 1) (cr := 1)
          (hLookup := hLkComp) (hIdx := by simp [evalExpr, envCur, Env.lookup])
          (hRhs := by simp [evalExpr]) (hSet := hSet) (hUpd := hUpdComp)
      have hLkI1 : Env.lookup (extra ++ ("i", .i32 i) :: ("i", .i32 iInit) :: ("is_comp", .arrI32 arr1) :: ("n", .i32 n) :: tail) "i" = some (.i32 i) := by
        rw [lookup_append_onlyJ hExtra (k := "i") (by decide)]; simp [Env.lookup]
      have hStep : ExecStmt
          ([("j", .i32 j)] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail)
          (.assign "j" (.add (.var "j") (.var "i")))
          (.normal ([("j", .i32 j1)] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail))
          (1 + 1 + 1 + 1) := by
        exact ExecStmt.assign (v := .i32 j1)
          (hEval := by
            have hLkI1' : Env.lookup (extra ++ ("i", .i32 i) :: ("i", .i32 iInit) :: ("is_comp", .arrI32 arr1) :: ("n", .i32 n) :: tail) "i" = some (.i32 i) := hLkI1
            have hLkJ' : Env.lookup ([("j", .i32 j)] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail) "j" = some (.i32 j) := by
              simp [Env.lookup]
            have hLkI_full : Env.lookup ([("j", .i32 j)] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail) "i" = some (.i32 i) := by
              rw [show ([("j", .i32 j)] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail) =
                    (("j", .i32 j) :: (extra ++ ("i", .i32 i) :: ("i", .i32 iInit) :: ("is_comp", .arrI32 arr1) :: ("n", .i32 n) :: tail)) by
                    simp only [List.append_assoc, List.cons_append, List.nil_append]]
              simp only [Env.lookup, show ("j" == "i") = false by decide, Bool.false_eq_true, ↓reduceIte]
              exact hLkI1'
            simp only [evalExpr, hLkJ', hLkI_full, evalBinOpAll, bind, Except.bind, hAdd])
          (hUpd := by simp [Env.update, Val.type, show (CType.i32 == CType.i32) = true by rfl])
      have hSound1 : ∀ (k : Nat) (hk : k < arr1.length), 2 ≤ k → k ≤ n.toNat → arr1[k].toInt ≠ 0 → ¬ isPrimeProp (k : Int) := by
        intro k hk hk2 hkN hne
        by_cases hkeq : j.toNat = k
        · subst hkeq
          exact not_isPrime_of_dvd_lt hi2 (by omega) (by rw [← hjNat]; exact hjMod)
        · have hk' : k < arr.length := by simpa [arr1] using hk
          rw [show arr1[k] = arr[k] from List.getElem_set_ne (by omega) _] at hne
          exact hSound k hk' hk2 hkN hne
      have hPrev1 : ∀ (k : Nat) (hk : k < arr1.length), 2 ≤ k → k ≤ n.toNat →
          (∃ d : Int, 2 ≤ d ∧ d < i.toInt ∧ d * d ≤ (k : Int) ∧ (k : Int) % d = 0) → arr1[k].toInt ≠ 0 := by
        intro k hk hk2 hkN hex
        by_cases hkeq : j.toNat = k
        · subst hkeq; simp [arr1, List.getElem_set_self]
        · have hk' : k < arr.length := by simpa [arr1] using hk
          rw [show arr1[k] = arr[k] from List.getElem_set_ne (by omega) _]
          exact hPrev k hk' hk2 hkN hex
      have hCur1 : ∀ (k : Nat) (hk : k < arr1.length), i.toInt * i.toInt ≤ (k : Int) → (k : Int) < j1.toInt →
          (k : Int) % i.toInt = 0 → arr1[k].toInt ≠ 0 := by
        intro k hk hlow hhigh hmod
        by_cases hkeq : j.toNat = k
        · subst hkeq; simp [arr1, List.getElem_set_self]
        · have hk' : k < arr.length := by simpa [arr1] using hk
          rw [show arr1[k] = arr[k] from List.getElem_set_ne (by omega) _]
          have hltj : (k : Int) < j.toInt := by
            have hne : (k : Int) ≠ j.toInt := by omega
            have hsubMod : ((k : Int) - j.toInt) % i.toInt = 0 := by
              rw [Int.sub_emod, hmod, hjMod]; simp
            have hd : i.toInt ∣ ((k : Int) - j.toInt) := Int.dvd_of_emod_eq_zero hsubMod
            rcases hd with ⟨q, hq⟩
            have hq_neg : q < 0 := by
              apply Classical.byContradiction; intro h0
              by_cases hq0 : q = 0
              · rw [hq0, Int.mul_zero] at hq; omega
              · have h1 : 1 ≤ q := by omega
                have hge : i.toInt * 1 ≤ i.toInt * q := Int.mul_le_mul_of_nonneg_left h1 (by omega)
                rw [Int.mul_one, ← hq] at hge; omega
            have hq_le : q ≤ -1 := by omega
            have hmul : i.toInt * q ≤ i.toInt * (-1) := Int.mul_le_mul_of_nonneg_left hq_le (by omega)
            rw [← hq, Int.mul_neg_one] at hmul; omega
          exact hCur k hk' hlow hltj hmod
      let m1 := (n.toInt + i.toInt - j1.toInt).toNat
      have hm1_lt : m1 < m := by dsimp [m1]; omega
      obtain ⟨arr', j', cost', hExec', hLen', hSound', hPrev'⟩ :=
        ih m1 hm1_lt arr1 j1 (by omega) (by omega) hj1_mod rfl harr1_len hSound1 hPrev1 hCur1
      exact ⟨arr', j', _, ExecStmt.whileTrueNormal
        (hCond := eval_i32_le_true _ _ _ j n 1 1 (by simp [evalExpr, Env.lookup]) (by simp only [evalExpr, hLkN]) hLe)
        (hTrue := by simp [Val.isTruthy])
        (hBody := ExecStmt.seqNormal hArr hStep)
        (hRest := hExec'),
        hLen', hSound', hPrev'⟩
    · refine ⟨arr, j, _, ExecStmt.whileFalse
        (hCond := eval_i32_le_false _ _ _ j n 1 1 (by simp [evalExpr, Env.lookup]) (by simp only [evalExpr, hLkN]) hLe)
        (hFalse := by simp [Val.isTruthy]),
        hLen, hSound, ?_⟩
      intro k hk hk2 hkN ⟨d, hd2, hdlt, hdd, hmod⟩
      by_cases hdeq : d = i.toInt
      · subst hdeq; exact hCur k hk hdd (by omega) hmod
      · exact hPrev k hk hk2 hkN ⟨d, hd2, by omega, hdd, hmod⟩
  exact hStrong (n.toInt + i.toInt - j.toInt).toNat arr j hj0 hj1 hjMod rfl hLen hSound hPrev hCur

private theorem mark_outer_exec (n : I32) (len0 : Nat) (iInit : I32) (tail : Env)
    (hn0 : 0 ≤ n.toInt) (hnMax : n.toInt ≤ 100000) (hnLen : n.toInt < len0)
    (extra : Env) (hExtra : onlyJ extra)
    (arr : List I32) (i : I32)
    (hi2 : 2 ≤ i.toInt) (hiBound : i.toInt ≤ 317)
    (hLen : arr.length = len0)
    (hSound : ∀ (k : Nat) (hk : k < arr.length), 2 ≤ k → k ≤ n.toNat → arr[k].toInt ≠ 0 → ¬ isPrimeProp (k : Int))
    (hPrev : ∀ (k : Nat) (hk : k < arr.length), 2 ≤ k → k ≤ n.toNat →
      (∃ d : Int, 2 ≤ d ∧ d < i.toInt ∧ d * d ≤ (k : Int) ∧ (k : Int) % d = 0) → arr[k].toInt ≠ 0) :
    ∃ (extra' : Env) (arr' : List I32) (i' : I32) (cost : Nat),
      onlyJ extra' ∧
      ExecStmt
        (extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail)
        (.whileLoop (.le (.mul (.var "i") (.var "i")) (.var "n"))
          (.seq (.ite (.eq (.index "is_comp" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                      (.seq (.decl .i32 "j" (some (.mul (.var "i") (.var "i"))))
                            (.whileLoop (.le (.var "j") (.var "n"))
                              (.seq (.arrayAssign "is_comp" (.var "j") (.litI32 (BitVec.ofInt 32 1)))
                                    (.assign "j" (.add (.var "j") (.var "i"))))))
                      .skip)
                (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
        (.normal (extra' ++ [("i", .i32 i'), ("i", .i32 iInit), ("is_comp", .arrI32 arr'), ("n", .i32 n)] ++ tail))
        cost ∧
      arr'.length = len0 ∧
      (∀ (k : Nat) (hk : k < arr'.length), 2 ≤ k → k ≤ n.toNat → (arr'[k].toInt = 0 ↔ isPrimeProp (k : Int))) := by
  have hnNat := i32_toInt_eq_toNat n hn0
  have hMeas : ∀ (m : Nat) (extra : Env) (arr : List I32) (i : I32),
      onlyJ extra →
      2 ≤ i.toInt → i.toInt ≤ 317 →
      (317 - i.toInt).toNat = m →
      arr.length = len0 →
      (∀ (k : Nat) (hk : k < arr.length), 2 ≤ k → k ≤ n.toNat → arr[k].toInt ≠ 0 → ¬ isPrimeProp (k : Int)) →
      (∀ (k : Nat) (hk : k < arr.length), 2 ≤ k → k ≤ n.toNat →
        (∃ d : Int, 2 ≤ d ∧ d < i.toInt ∧ d * d ≤ (k : Int) ∧ (k : Int) % d = 0) → arr[k].toInt ≠ 0) →
      ∃ (extra' : Env) (arr' : List I32) (i' : I32) (cost : Nat),
        onlyJ extra' ∧
        ExecStmt
          (extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail)
          (.whileLoop (.le (.mul (.var "i") (.var "i")) (.var "n"))
            (.seq (.ite (.eq (.index "is_comp" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                        (.seq (.decl .i32 "j" (some (.mul (.var "i") (.var "i"))))
                              (.whileLoop (.le (.var "j") (.var "n"))
                                (.seq (.arrayAssign "is_comp" (.var "j") (.litI32 (BitVec.ofInt 32 1)))
                                      (.assign "j" (.add (.var "j") (.var "i"))))))
                        .skip)
                  (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
          (.normal (extra' ++ [("i", .i32 i'), ("i", .i32 iInit), ("is_comp", .arrI32 arr'), ("n", .i32 n)] ++ tail))
          cost ∧
        arr'.length = len0 ∧
        (∀ (k : Nat) (hk : k < arr'.length), 2 ≤ k → k ≤ n.toNat → (arr'[k].toInt = 0 ↔ isPrimeProp (k : Int))) := by
    intro m
    induction m with
    | zero =>
      intro extra arr i hExtra hi2 hiBound hm hLen hSound hPrev
      have hGt : ¬ i.toInt * i.toInt ≤ n.toInt := by have := sq_gt_100000_of_ge_317 (x := i.toInt) (by omega); omega
      let envCur := extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail
      have hLkI : envCur.lookup "i" = some (.i32 i) := by
        dsimp [envCur]; rw [List.append_assoc, lookup_append_onlyJ hExtra (by decide)]; simp [Env.lookup]
      have hLkN : envCur.lookup "n" = some (.i32 n) := by
        dsimp [envCur]; rw [List.append_assoc, lookup_append_onlyJ hExtra (by decide)]; simp [Env.lookup]
      let ii : I32 := BitVec.ofInt 32 (i.toInt * i.toInt)
      have hii_toInt : ii.toInt = i.toInt * i.toInt := ofInt_toInt_eq _ (by have := Int.mul_nonneg (show 0 ≤ i.toInt by omega) (show 0 ≤ i.toInt by omega); omega) (by have := Int.mul_le_mul hiBound hiBound (show 0 ≤ i.toInt by omega) (by decide); omega)
      have hMul : i32MulChecked i i = .ok (.i32 ii) := by
        have := i32_mul_ok i i (by have := Int.mul_nonneg (show 0 ≤ i.toInt by omega) (show 0 ≤ i.toInt by omega); omega) (by have := Int.mul_le_mul hiBound hiBound (show 0 ≤ i.toInt by omega) (by decide); omega)
        simpa [ii] using this
      have hEvalMul : evalExpr envCur (.mul (.var "i") (.var "i")) = .ok (.i32 ii, 1 + 1 + 1) := by
        simp [evalExpr, hLkI, evalBinOpAll, bind, Except.bind, hMul]
      refine ⟨extra, arr, i, _, hExtra, ExecStmt.whileFalse
        (hCond := eval_i32_le_false envCur _ _ ii n (1 + 1 + 1) 1 hEvalMul (by simp only [evalExpr, hLkN]) (by omega))
        (hFalse := by simp [Val.isTruthy]),
        hLen, ?_⟩
      intro k hk hk2 hkN
      constructor
      · intro h0
        refine ⟨by omega, ?_⟩
        intro d hd2 hdd hmod
        have hdlt : d < i.toInt := lt_of_sq_le_lt_sq (by omega) (by omega) hdd (by omega)
        have hne := hPrev k hk hk2 hkN ⟨d, hd2, hdlt, hdd, hmod⟩
        exact hne h0
      · intro hP
        apply Classical.byContradiction; intro hne
        exact hSound k hk hk2 hkN hne hP
    | succ m ih =>
      intro extra arr i hExtra hi2 hiBound hm hLen hSound hPrev
      let envCur := extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail
      have hLkI : envCur.lookup "i" = some (.i32 i) := by
        dsimp [envCur]; rw [List.append_assoc, lookup_append_onlyJ hExtra (by decide)]; simp [Env.lookup]
      have hLkN : envCur.lookup "n" = some (.i32 n) := by
        dsimp [envCur]; rw [List.append_assoc, lookup_append_onlyJ hExtra (by decide)]; simp [Env.lookup]
      have hLkComp : envCur.lookup "is_comp" = some (.arrI32 arr) := by
        dsimp [envCur]; rw [List.append_assoc, lookup_append_onlyJ hExtra (by decide)]; simp [Env.lookup]
      let ii : I32 := BitVec.ofInt 32 (i.toInt * i.toInt)
      have hii_toInt : ii.toInt = i.toInt * i.toInt := ofInt_toInt_eq _ (by have := Int.mul_nonneg (show 0 ≤ i.toInt by omega) (show 0 ≤ i.toInt by omega); omega) (by have := Int.mul_le_mul hiBound hiBound (show 0 ≤ i.toInt by omega) (by decide); omega)
      have hMul : i32MulChecked i i = .ok (.i32 ii) := by
        have := i32_mul_ok i i (by have := Int.mul_nonneg (show 0 ≤ i.toInt by omega) (show 0 ≤ i.toInt by omega); omega) (by have := Int.mul_le_mul hiBound hiBound (show 0 ≤ i.toInt by omega) (by decide); omega)
        simpa [ii] using this
      have hEvalMul : evalExpr envCur (.mul (.var "i") (.var "i")) = .ok (.i32 ii, 1 + 1 + 1) := by
        simp [evalExpr, hLkI, evalBinOpAll, bind, Except.bind, hMul]
      by_cases hii : i.toInt * i.toInt ≤ n.toInt
      · have hiNat := i32_toInt_eq_toNat i (by omega)
        have hiLtLen : i.toNat < arr.length := by
          have hle : i.toInt ≤ i.toInt * i.toInt := by
            have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ i.toInt by omega) (show 0 ≤ i.toInt by omega)
            rw [Int.mul_one] at this
            exact this
          have h1 : i.toInt ≤ n.toInt := by omega
          have h2 : (i.toNat : Int) < (arr.length : Int) := by omega
          omega
        have hGet : arrayGetChecked (.arrI32 arr) (.i32 i) = .ok (.i32 arr[i.toNat]) := by
          have hEq : i.toInt.toNat = i.toNat := by omega
          simp [arrayGetChecked, show 0 ≤ i.toInt by omega, hEq, hiLtLen]
        have hEvalIdx : evalExpr envCur (.index "is_comp" (.var "i")) = .ok (.i32 arr[i.toNat], 1 + 2) := by
          simp [evalExpr, hLkComp, hLkI, hGet, bind, Except.bind]
        let i1 : I32 := BitVec.ofInt 32 (i.toInt + 1)
        have hi1_toInt : i1.toInt = i.toInt + 1 := ofInt_toInt_eq _ (by omega) (by omega)
        have hAddI : i32AddChecked i 1#32 = .ok (.i32 i1) := by
          have := i32_add_ok i 1#32 (by change -2147483648 ≤ i.toInt + 1; omega) (by change i.toInt + 1 ≤ 2147483647; omega)
          simpa [i1] using this
        by_cases hIsZero : arr[i.toNat].toInt = 0
        · have hDeclJ : ExecStmt envCur
              (.decl .i32 "j" (some (.mul (.var "i") (.var "i"))))
              (.normal ([("j", .i32 ii)] ++ extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail))
              (1 + 1 + 1 + 1) := by
            exact ExecStmt.declSome (v := .i32 ii) (hEval := hEvalMul) (hTy := rfl)
          obtain ⟨arr1, j1, costInner, hInner, hLen1, hSound1, hPrev1⟩ :=
            mark_inner_exec n i len0 extra hExtra hn0 hnMax hnLen hi2 hii iInit tail arr ii
              (by omega) (by omega) (by rw [hii_toInt]; simp) hLen hSound hPrev
              (fun _ _ hlow hhigh _ => by omega)
          have hExtra1 : onlyJ ([("j", .i32 j1)] ++ extra) := fun p hp => by
            rcases List.mem_append.mp hp with hp | hp
            · simp at hp; rw [hp]
            · exact hExtra p hp
          have hLkI_after : Env.lookup (([("j", .i32 j1)] ++ extra) ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail) "i" = some (.i32 i) := by
            rw [List.append_assoc, lookup_append_onlyJ hExtra1 (k := "i") (by decide)]; simp [Env.lookup]
          have hUpdI_after : Env.update (([("j", .i32 j1)] ++ extra) ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail) "i" (.i32 i1) =
              .ok (([("j", .i32 j1)] ++ extra) ++ [("i", .i32 i1), ("i", .i32 iInit), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail) := by
            have hT : Env.update (("i", .i32 i) :: ("i", .i32 iInit) :: ("is_comp", .arrI32 arr1) :: ("n", .i32 n) :: tail) "i" (.i32 i1) =
                .ok (("i", .i32 i1) :: ("i", .i32 iInit) :: ("is_comp", .arrI32 arr1) :: ("n", .i32 n) :: tail) := by
              simp [Env.update, Val.type, show (CType.i32 == CType.i32) = true by rfl]
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using
              update_append_onlyJ hExtra1 (k := "i") (by decide)
                (("i", .i32 i) :: ("i", .i32 iInit) :: ("is_comp", .arrI32 arr1) :: ("n", .i32 n) :: tail)
                (("i", .i32 i1) :: ("i", .i32 iInit) :: ("is_comp", .arrI32 arr1) :: ("n", .i32 n) :: tail)
                (.i32 i1) hT
          have hStep : ExecStmt
              (([("j", .i32 j1)] ++ extra) ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail)
              (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))
              (.normal (([("j", .i32 j1)] ++ extra) ++ [("i", .i32 i1), ("i", .i32 iInit), ("is_comp", .arrI32 arr1), ("n", .i32 n)] ++ tail))
              (1 + 1 + 1 + 1) := by
            exact ExecStmt.assign (v := .i32 i1)
              (hEval := by simp only [evalExpr, hLkI_after, evalBinOpAll, bind, Except.bind, show BitVec.ofInt 32 1 = 1#32 by rfl, hAddI])
              (hUpd := hUpdI_after)
          have hIte := ExecStmt.iteTrue (f := .skip)
            (hCond := eval_i32_eq_true envCur (.index "is_comp" (.var "i")) (.litI32 (BitVec.ofInt 32 0)) arr[i.toNat] (BitVec.ofInt 32 0) (1 + 2) 1 hEvalIdx (by simp [evalExpr]) hIsZero)
            (hTrue := by simp [Val.isTruthy])
            (hBody := ExecStmt.seqNormal hDeclJ hInner)
          obtain ⟨extra', arr', i', cost', hExtra', hExec', hLen', hRes'⟩ :=
            ih ([("j", .i32 j1)] ++ extra) arr1 i1 hExtra1 (by omega) (by omega) (by omega) hLen1 hSound1 (by simpa [hi1_toInt] using hPrev1)
          exact ⟨extra', arr', i', _, hExtra', ExecStmt.whileTrueNormal
            (hCond := eval_i32_le_true envCur _ _ ii n (1 + 1 + 1) 1 hEvalMul (by simp only [evalExpr, hLkN]) (by omega))
            (hTrue := by simp [Val.isTruthy])
            (hBody := ExecStmt.seqNormal hIte hStep)
            (hRest := hExec'),
            hLen', hRes'⟩
        · have hIte := ExecStmt.iteFalse
            (t := .seq (.decl .i32 "j" (some (.mul (.var "i") (.var "i"))))
                       (.whileLoop (.le (.var "j") (.var "n"))
                         (.seq (.arrayAssign "is_comp" (.var "j") (.litI32 (BitVec.ofInt 32 1)))
                               (.assign "j" (.add (.var "j") (.var "i"))))))
            (hCond := eval_i32_eq_false envCur (.index "is_comp" (.var "i")) (.litI32 (BitVec.ofInt 32 0)) arr[i.toNat] (BitVec.ofInt 32 0) (1 + 2) 1 hEvalIdx (by simp [evalExpr]) hIsZero)
            (hFalse := by simp [Val.isTruthy])
            (hBody := ExecStmt.skip)
          have hUpdI_after : Env.update (extra ++ [("i", .i32 i), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail) "i" (.i32 i1) =
              .ok (extra ++ [("i", .i32 i1), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail) := by
            rw [List.append_assoc, List.append_assoc]
            exact update_append_onlyJ hExtra (by decide) _ _ _ (by simp [Env.update, Val.type, show (CType.i32 == CType.i32) = true by rfl])
          have hStep : ExecStmt envCur
              (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))
              (.normal (extra ++ [("i", .i32 i1), ("i", .i32 iInit), ("is_comp", .arrI32 arr), ("n", .i32 n)] ++ tail))
              (1 + 1 + 1 + 1) := by
            exact ExecStmt.assign (v := .i32 i1)
              (hEval := by simp only [evalExpr, hLkI, evalBinOpAll, bind, Except.bind]; rw [show BitVec.ofInt 32 1 = 1#32 by rfl, hAddI])
              (hUpd := hUpdI_after)
          have hPrev1 : ∀ (k : Nat) (hk : k < arr.length), 2 ≤ k → k ≤ n.toNat →
              (∃ d : Int, 2 ≤ d ∧ d < i1.toInt ∧ d * d ≤ (k : Int) ∧ (k : Int) % d = 0) → arr[k].toInt ≠ 0 := by
            intro k hk hk2 hkN ⟨d, hd2, hdlt, hdd, hmod⟩
            by_cases hdeq : d = i.toInt
            · subst hdeq
              have hiNotP : ¬ isPrimeProp i.toInt := by
                have hle : i.toInt ≤ i.toInt * i.toInt := by
                  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ i.toInt by omega) (show 0 ≤ i.toInt by omega)
                  rw [Int.mul_one] at this; exact this
                rw [hiNat]
                exact hSound i.toNat hiLtLen (by omega) (by omega) hIsZero
              -- i is composite, so i has a divisor e with 2 ≤ e, e * e ≤ i < i*i ≤ k, e ∣ i ∣ k
              have hEx : ∃ e : Int, 2 ≤ e ∧ e * e ≤ i.toInt ∧ i.toInt % e = 0 := by
                apply Classical.byContradiction; intro hno
                apply hiNotP
                refine ⟨by omega, ?_⟩
                intro e he2 hee heem
                exact hno ⟨e, he2, hee, heem⟩
              rcases hEx with ⟨e, he2, hee, hiem⟩
              have hiSqGe : i.toInt < i.toInt * i.toInt := by
                have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ i.toInt by omega) (show 0 ≤ i.toInt by omega)
                omega
              have heLt : e < i.toInt := lt_of_sq_le_lt_sq (by omega) (by omega) hee (by omega)
              have hee_k : e * e ≤ (k : Int) := by
                have hle : i.toInt ≤ i.toInt * i.toInt := by
                  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ i.toInt by omega) (show 0 ≤ i.toInt by omega)
                  rw [Int.mul_one] at this; exact this
                omega
              have hkm : (k : Int) % e = 0 := by
                have h1 : e ∣ i.toInt := Int.dvd_of_emod_eq_zero hiem
                have h2 : i.toInt ∣ (k : Int) := Int.dvd_of_emod_eq_zero hmod
                exact Int.emod_eq_zero_of_dvd (Int.dvd_trans h1 h2)
              exact hPrev k hk hk2 hkN ⟨e, he2, heLt, hee_k, hkm⟩
            · exact hPrev k hk hk2 hkN ⟨d, hd2, by omega, hdd, hmod⟩
          obtain ⟨extra', arr', i', cost', hExtra', hExec', hLen', hRes'⟩ :=
            ih extra arr i1 hExtra (by omega) (by omega) (by omega) hLen hSound hPrev1
          exact ⟨extra', arr', i', _, hExtra', ExecStmt.whileTrueNormal
            (hCond := eval_i32_le_true envCur _ _ ii n (1 + 1 + 1) 1 hEvalMul (by simp only [evalExpr, hLkN]) (by omega))
            (hTrue := by simp [Val.isTruthy])
            (hBody := ExecStmt.seqNormal hIte hStep)
            (hRest := hExec'),
            hLen', hRes'⟩
      · refine ⟨extra, arr, i, _, hExtra, ExecStmt.whileFalse
          (hCond := eval_i32_le_false envCur _ _ ii n (1 + 1 + 1) 1 hEvalMul (by simp only [evalExpr, hLkN]) (by omega))
          (hFalse := by simp [Val.isTruthy]),
          hLen, ?_⟩
        intro k hk hk2 hkN
        constructor
        · intro h0
          refine ⟨by omega, ?_⟩
          intro d hd2 hdd hmod
          have hdlt : d < i.toInt := lt_of_sq_le_lt_sq (by omega) (by omega) hdd (by omega)
          exact hPrev k hk hk2 hkN ⟨d, hd2, hdlt, hdd, hmod⟩ h0
        · intro hP
          apply Classical.byContradiction; intro hne
          exact hSound k hk hk2 hkN hne hP
  exact hMeas (317 - i.toInt).toNat extra arr i hExtra hi2 hiBound rfl hLen hSound hPrev

private def onlyJIC (e : Env) : Prop :=
  ∀ p ∈ e, p.1 = "j" ∨ p.1 = "i" ∨ p.1 = "cnt"

private theorem lookup_append_onlyJIC {e1 : Env} (h : onlyJIC e1) {k : String}
    (hk1 : k ≠ "j") (hk2 : k ≠ "i") (hk3 : k ≠ "cnt") (e2 : Env) :
    Env.lookup (e1 ++ e2) k = Env.lookup e2 k := by
  induction e1 with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have hps : onlyJIC ps := fun q hq => h q (by simp [hq])
    have hne : (p.1 == k) = false := by
      simp [beq_eq_false_iff_ne]
      intro heq
      rcases hp with hp | hp | hp
      · exact hk1 (heq.symm.trans hp)
      · exact hk2 (heq.symm.trans hp)
      · exact hk3 (heq.symm.trans hp)
    simp [Env.lookup, hne, ih hps]

private theorem countPrimes_le (k : Nat) : countPrimes k ≤ k := by
  induction k with
  | zero => simp [countPrimes]
  | succ k ih =>
    cases k with
    | zero => simp [countPrimes]
    | succ k' =>
      simp only [countPrimes]
      split <;> omega

open Classical in
private theorem count_loop_exec (n : I32) (arr : List I32) (tail : Env)
    (hTail : onlyJIC tail)
    (hn0 : 0 ≤ n.toInt) (hnMax : n.toInt ≤ 100000) (hnLen : n.toInt < arr.length)
    (hPrimeIff : ∀ (k : Nat) (hk : k < arr.length), 2 ≤ k → k ≤ n.toNat → (arr[k].toInt = 0 ↔ isPrimeProp (k : Int)))
    (cnt i : I32)
    (hi2 : 2 ≤ i.toInt) (hi1 : i.toInt ≤ n.toInt + 1)
    (hCnt : cnt.toInt = (countPrimes (i.toNat - 1) : Int)) :
    ∃ (cnt' i' : I32) (cost : Nat),
      ExecStmt
        ([("i", .i32 i), ("cnt", .i32 cnt)] ++ tail ++ [("is_comp", .arrI32 arr), ("n", .i32 n)])
        (.whileLoop (.le (.var "i") (.var "n"))
          (.seq (.ite (.eq (.index "is_comp" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                      (.assign "cnt" (.add (.var "cnt") (.litI32 (BitVec.ofInt 32 1))))
                      .skip)
                (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
        (.normal ([("i", .i32 i'), ("cnt", .i32 cnt')] ++ tail ++ [("is_comp", .arrI32 arr), ("n", .i32 n)]))
        cost ∧
      cnt'.toInt = (countPrimes n.toNat : Int) := by
  have hnNat := i32_toInt_eq_toNat n hn0
  have hMeas : ∀ (m : Nat) (cnt i : I32),
      2 ≤ i.toInt → i.toInt ≤ n.toInt + 1 →
      (n.toInt + 1 - i.toInt).toNat = m →
      cnt.toInt = (countPrimes (i.toNat - 1) : Int) →
      ∃ (cnt' i' : I32) (cost : Nat),
        ExecStmt
          ([("i", .i32 i), ("cnt", .i32 cnt)] ++ tail ++ [("is_comp", .arrI32 arr), ("n", .i32 n)])
          (.whileLoop (.le (.var "i") (.var "n"))
            (.seq (.ite (.eq (.index "is_comp" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                        (.assign "cnt" (.add (.var "cnt") (.litI32 (BitVec.ofInt 32 1))))
                        .skip)
                  (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
          (.normal ([("i", .i32 i'), ("cnt", .i32 cnt')] ++ tail ++ [("is_comp", .arrI32 arr), ("n", .i32 n)]))
          cost ∧
        cnt'.toInt = (countPrimes n.toNat : Int) := by
    intro m
    induction m with
    | zero =>
      intro cnt i hi2 hi1 hm hCnt
      have hiNat := i32_toInt_eq_toNat i (by omega)
      have hNotLe : ¬ i.toInt ≤ n.toInt := by omega
      have hPre : onlyJIC ([("i", .i32 i), ("cnt", .i32 cnt)] ++ tail) := fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · simp at hp; rcases hp with h | h <;> simp [h]
        · exact hTail p hp
      have hLkN : Env.lookup ([("i", .i32 i), ("cnt", .i32 cnt)] ++ tail ++ [("is_comp", .arrI32 arr), ("n", .i32 n)]) "n" = some (.i32 n) := by
        rw [lookup_append_onlyJIC hPre (by decide) (by decide) (by decide)]; simp [Env.lookup]
      exact ⟨cnt, i, _, ExecStmt.whileFalse
        (hCond := eval_i32_le_false _ _ _ i n 1 1 (by simp [evalExpr, Env.lookup]) (by simp only [evalExpr, hLkN]) hNotLe)
        (hFalse := by simp [Val.isTruthy]),
        by rw [← (show i.toNat - 1 = n.toNat by omega)]; exact hCnt⟩
    | succ m ih =>
      intro cnt i hi2 hi1 hm hCnt
      have hiNat := i32_toInt_eq_toNat i (by omega)
      have hLe : i.toInt ≤ n.toInt := by omega
      have hiLtLen : i.toNat < arr.length := by omega
      have hPre : onlyJIC ([("i", .i32 i), ("cnt", .i32 cnt)] ++ tail) := fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · simp at hp; rcases hp with h | h <;> simp [h]
        · exact hTail p hp
      let envCur := [("i", .i32 i), ("cnt", .i32 cnt)] ++ tail ++ [("is_comp", .arrI32 arr), ("n", .i32 n)]
      have hLkN : Env.lookup envCur "n" = some (.i32 n) := by
        change Env.lookup (([("i", .i32 i), ("cnt", .i32 cnt)] ++ tail) ++ [("is_comp", .arrI32 arr), ("n", .i32 n)]) "n" = some (.i32 n)
        rw [lookup_append_onlyJIC hPre (by decide) (by decide) (by decide)]; simp [Env.lookup]
      have hLkComp : Env.lookup envCur "is_comp" = some (.arrI32 arr) := by
        change Env.lookup (([("i", .i32 i), ("cnt", .i32 cnt)] ++ tail) ++ [("is_comp", .arrI32 arr), ("n", .i32 n)]) "is_comp" = some (.arrI32 arr)
        rw [lookup_append_onlyJIC hPre (by decide) (by decide) (by decide)]; simp [Env.lookup]
      have hLkI : Env.lookup envCur "i" = some (.i32 i) := by simp [envCur, Env.lookup]
      have hLkCnt : Env.lookup envCur "cnt" = some (.i32 cnt) := by simp [envCur, Env.lookup]
      have hGet : arrayGetChecked (.arrI32 arr) (.i32 i) = .ok (.i32 arr[i.toNat]) := by
        have hEq : i.toInt.toNat = i.toNat := by omega
        simp [arrayGetChecked, show 0 ≤ i.toInt by omega, hEq, hiLtLen]
      have hEvalIdx : evalExpr envCur (.index "is_comp" (.var "i")) = .ok (.i32 arr[i.toNat], 1 + 2) := by
        simp only [evalExpr, hLkComp, hLkI, hGet, bind, Except.bind]
      let i1 : I32 := BitVec.ofInt 32 (i.toInt + 1)
      have hi1_toInt : i1.toInt = i.toInt + 1 := ofInt_toInt_eq _ (by omega) (by omega)
      have hi1_nat := i32_toInt_eq_toNat i1 (by omega)
      have hAddI : i32AddChecked i 1#32 = .ok (.i32 i1) := by
        have := i32_add_ok i 1#32 (by change -2147483648 ≤ i.toInt + 1; omega) (by change i.toInt + 1 ≤ 2147483647; omega)
        simpa [i1] using this
      have hCntLe : countPrimes (i.toNat - 1) ≤ i.toNat - 1 := countPrimes_le (i.toNat - 1)
      have hSuccEq : countPrimes (i1.toNat - 1) = countPrimes (i.toNat - 1) + (@ite _ (isPrimeProp (i.toNat : Int)) (Classical.propDecidable _) 1 0) := by
        have hEq1 : i1.toNat - 1 = (i.toNat - 1) + 1 := by omega
        have hEq2 : i.toNat - 1 = (i.toNat - 2) + 1 := by omega
        rw [hEq1, hEq2]
        simp only [countPrimes, show ((i.toNat - 2 + 1 : Nat) : Int) + 1 = (i.toNat : Int) by omega]
      by_cases hIsZero : arr[i.toNat].toInt = 0
      · have hIsPrime : isPrimeProp (i.toNat : Int) := (hPrimeIff i.toNat hiLtLen (by omega) (by omega)).mp hIsZero
        let cnt1 : I32 := BitVec.ofInt 32 (cnt.toInt + 1)
        have hcnt1_toInt : cnt1.toInt = cnt.toInt + 1 := ofInt_toInt_eq _ (by omega) (by omega)
        have hAddC : i32AddChecked cnt 1#32 = .ok (.i32 cnt1) := by
          have := i32_add_ok cnt 1#32 (by change -2147483648 ≤ cnt.toInt + 1; omega) (by change cnt.toInt + 1 ≤ 2147483647; omega)
          simpa [cnt1] using this
        have hAssignC : ExecStmt envCur
            (.assign "cnt" (.add (.var "cnt") (.litI32 (BitVec.ofInt 32 1))))
            (.normal ([("i", .i32 i), ("cnt", .i32 cnt1)] ++ tail ++ [("is_comp", .arrI32 arr), ("n", .i32 n)]))
            (1 + 1 + 1 + 1) := by
          exact ExecStmt.assign (v := .i32 cnt1)
            (hEval := by simp only [evalExpr, hLkCnt, evalBinOpAll, bind, Except.bind, show BitVec.ofInt 32 1 = 1#32 by rfl, hAddC])
            (hUpd := by simp [envCur, Env.update, Val.type, show (CType.i32 == CType.i32) = true by rfl, bind, Except.bind])
        have hIte := ExecStmt.iteTrue (f := .skip)
          (hCond := eval_i32_eq_true envCur (.index "is_comp" (.var "i")) (.litI32 (BitVec.ofInt 32 0)) arr[i.toNat] (BitVec.ofInt 32 0) (1 + 2) 1 hEvalIdx (by simp [evalExpr]) hIsZero)
          (hTrue := by simp [Val.isTruthy])
          (hBody := hAssignC)
        have hStep : ExecStmt
            ([("i", .i32 i), ("cnt", .i32 cnt1)] ++ tail ++ [("is_comp", .arrI32 arr), ("n", .i32 n)])
            (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))
            (.normal ([("i", .i32 i1), ("cnt", .i32 cnt1)] ++ tail ++ [("is_comp", .arrI32 arr), ("n", .i32 n)]))
            (1 + 1 + 1 + 1) := by
          exact ExecStmt.assign (v := .i32 i1)
            (hEval := by simp [evalExpr, Env.lookup, evalBinOpAll, bind, Except.bind, hAddI])
            (hUpd := by simp [Env.update, Val.type, show (CType.i32 == CType.i32) = true by rfl])
        have hCnt1 : cnt1.toInt = (countPrimes (i1.toNat - 1) : Int) := by
          rw [hcnt1_toInt, hCnt, hSuccEq, ite_eq_left hIsPrime]; omega
        obtain ⟨cnt', i', cost', hExec', hRes'⟩ :=
          ih cnt1 i1 (by omega) (by omega) (by omega) hCnt1
        exact ⟨cnt', i', _, ExecStmt.whileTrueNormal
          (hCond := eval_i32_le_true envCur _ _ i n 1 1 (by simp only [evalExpr, hLkI]) (by simp only [evalExpr, hLkN]) hLe)
          (hTrue := by simp [Val.isTruthy])
          (hBody := ExecStmt.seqNormal hIte hStep)
          (hRest := hExec'),
          hRes'⟩
      · have hNotPrime : ¬ isPrimeProp (i.toNat : Int) := fun hp => hIsZero ((hPrimeIff i.toNat hiLtLen (by omega) (by omega)).mpr hp)
        have hIte := ExecStmt.iteFalse
          (t := .assign "cnt" (.add (.var "cnt") (.litI32 (BitVec.ofInt 32 1))))
          (hCond := eval_i32_eq_false envCur (.index "is_comp" (.var "i")) (.litI32 (BitVec.ofInt 32 0)) arr[i.toNat] (BitVec.ofInt 32 0) (1 + 2) 1 hEvalIdx (by simp [evalExpr]) hIsZero)
          (hFalse := by simp [Val.isTruthy])
          (hBody := ExecStmt.skip)
        have hStep : ExecStmt envCur
            (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))
            (.normal ([("i", .i32 i1), ("cnt", .i32 cnt)] ++ tail ++ [("is_comp", .arrI32 arr), ("n", .i32 n)]))
            (1 + 1 + 1 + 1) := by
          exact ExecStmt.assign (v := .i32 i1)
            (hEval := by simp only [evalExpr, hLkI, evalBinOpAll, bind, Except.bind]; rw [show BitVec.ofInt 32 1 = 1#32 by rfl, hAddI])
            (hUpd := by simp [envCur, Env.update, Val.type, show (CType.i32 == CType.i32) = true by rfl])
        have hCnt1 : cnt.toInt = (countPrimes (i1.toNat - 1) : Int) := by
          rw [hCnt, hSuccEq, ite_eq_right hNotPrime]; omega
        obtain ⟨cnt', i', cost', hExec', hRes'⟩ :=
          ih cnt i1 (by omega) (by omega) (by omega) hCnt1
        exact ⟨cnt', i', _, ExecStmt.whileTrueNormal
          (hCond := eval_i32_le_true envCur _ _ i n 1 1 (by simp only [evalExpr, hLkI]) (by simp only [evalExpr, hLkN]) hLe)
          (hTrue := by simp [Val.isTruthy])
          (hBody := ExecStmt.seqNormal hIte hStep)
          (hRest := hExec'),
          hRes'⟩
  exact hMeas (n.toInt + 1 - i.toInt).toNat cnt i hi2 hi1 rfl hCnt

end C2Prop.Proof

open C2Prop C2Prop.Proof in
theorem verified : C2Prop.Generated.obligation := by
  intro is_comp n hPre
  rcases hPre with ⟨hn0, hnMax, hnLen⟩
  have hDeclI1 : ExecStmt
      [("is_comp", .arrI32 is_comp), ("n", .i32 n)]
      (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 0))))
      (.normal [("i", .i32 0#32), ("is_comp", .arrI32 is_comp), ("n", .i32 n)])
      (1 + 1) := ExecStmt.declSome (hEval := by simp [evalExpr]) (hTy := rfl)
  obtain ⟨arr1, i1, costInit, hInit, hLen1, hZero1⟩ :=
    init_loop_exec n is_comp 0#32 [] hn0 hnMax hnLen (by decide) (by change (0 : Int) ≤ _; omega)
      is_comp 0#32 (by decide) (by change (0 : Int) ≤ _; omega) rfl (fun k _ h => by simp at h)
  have hDeclI2 : ExecStmt
      [("i", .i32 i1), ("is_comp", .arrI32 arr1), ("n", .i32 n)]
      (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 2))))
      (.normal [("i", .i32 2#32), ("i", .i32 i1), ("is_comp", .arrI32 arr1), ("n", .i32 n)])
      (1 + 1) := ExecStmt.declSome (hEval := by simp [evalExpr]) (hTy := rfl)
  obtain ⟨extra', arr2, i2, costMark, hExtra', hMark, hLen2, hPrimeIff⟩ :=
    mark_outer_exec n is_comp.length i1 [] hn0 hnMax hnLen [] (fun _ h => by simp at h)
      arr1 2#32 (by decide) (by decide) hLen1
      (fun k hk hk2 hkN hne => False.elim (hne (hZero1 k hk hkN)))
      (fun _ _ _ _ ⟨d, hd2, hdlt, _, _⟩ => by change d < 2 at hdlt; omega)
  have hDeclCnt : ExecStmt
      (extra' ++ [("i", .i32 i2), ("i", .i32 i1), ("is_comp", .arrI32 arr2), ("n", .i32 n)] ++ [])
      (.decl .i32 "cnt" (some (.litI32 (BitVec.ofInt 32 0))))
      (.normal (("cnt", .i32 0#32) :: extra' ++ [("i", .i32 i2), ("i", .i32 i1), ("is_comp", .arrI32 arr2), ("n", .i32 n)] ++ []))
      (1 + 1) := ExecStmt.declSome (hEval := by simp [evalExpr]) (hTy := rfl)
  have hDeclI3 : ExecStmt
      (("cnt", .i32 0#32) :: extra' ++ [("i", .i32 i2), ("i", .i32 i1), ("is_comp", .arrI32 arr2), ("n", .i32 n)])
      (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 2))))
      (.normal ([("i", .i32 2#32), ("cnt", .i32 0#32)] ++ (extra' ++ [("i", .i32 i2), ("i", .i32 i1)]) ++ [("is_comp", .arrI32 arr2), ("n", .i32 n)]))
      (1 + 1) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (ExecStmt.declSome (env := ("cnt", .i32 0#32) :: (extra' ++ [("i", .i32 i2), ("i", .i32 i1), ("is_comp", .arrI32 arr2), ("n", .i32 n)]))
        (ty := .i32) (name := "i") (e := .litI32 (BitVec.ofInt 32 2)) (v := .i32 2#32) (c := 1)
        (hEval := by simp [evalExpr]) (hTy := rfl))
  have hTailJIC : onlyJIC (extra' ++ [("i", .i32 i2), ("i", .i32 i1)]) := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · left; exact hExtra' p hp
    · simp at hp; rcases hp with h | h <;> right <;> left <;> simp [h]
  have hCntEx : ∃ (cnt' i3 : I32) (costCnt : Nat),
      ExecStmt
        ([("i", .i32 2#32), ("cnt", .i32 0#32)] ++ (extra' ++ [("i", .i32 i2), ("i", .i32 i1)]) ++ [("is_comp", .arrI32 arr2), ("n", .i32 n)])
        (.whileLoop (.le (.var "i") (.var "n"))
          (.seq (.ite (.eq (.index "is_comp" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                      (.assign "cnt" (.add (.var "cnt") (.litI32 (BitVec.ofInt 32 1))))
                      .skip)
                (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
        (.normal ([("i", .i32 i3), ("cnt", .i32 cnt')] ++ (extra' ++ [("i", .i32 i2), ("i", .i32 i1)]) ++ [("is_comp", .arrI32 arr2), ("n", .i32 n)]))
        costCnt ∧
      cnt'.toInt = (countPrimes n.toNat : Int) := by
    by_cases hnPos : 1 ≤ n.toInt
    · exact count_loop_exec n arr2 (extra' ++ [("i", .i32 i2), ("i", .i32 i1)]) hTailJIC
        hn0 hnMax (by rw [hLen2]; exact hnLen) hPrimeIff 0#32 2#32 (by decide) (by change (2 : Int) ≤ _; omega)
        (by simp [countPrimes])
    · have hnEq0 : n.toNat = 0 := by have := i32_toInt_eq_toNat n hn0; omega
      have hPre0 : onlyJIC ([("i", .i32 2#32), ("cnt", .i32 0#32)] ++ (extra' ++ [("i", .i32 i2), ("i", .i32 i1)])) := fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · simp at hp; rcases hp with h | h <;> simp [h]
        · exact hTailJIC p hp
      have hLkN0 : Env.lookup (([("i", .i32 2#32), ("cnt", .i32 0#32)] ++ (extra' ++ [("i", .i32 i2), ("i", .i32 i1)])) ++ [("is_comp", .arrI32 arr2), ("n", .i32 n)]) "n" = some (.i32 n) := by
        rw [lookup_append_onlyJIC hPre0 (by decide) (by decide) (by decide)]; simp [Env.lookup]
      exact ⟨0#32, 2#32, _, ExecStmt.whileFalse
        (hCond := eval_i32_le_false _ _ _ 2#32 n 1 1 (by simp [evalExpr, Env.lookup]) (by simp only [evalExpr, hLkN0]) (by change ¬ (2 : Int) ≤ n.toInt; omega))
        (hFalse := by simp [Val.isTruthy]),
        by simp [hnEq0, countPrimes]⟩
  obtain ⟨cnt', i3, costCnt, hCount, hRes⟩ := hCntEx
  have hRet : ExecStmt
      ([("i", .i32 i3), ("cnt", .i32 cnt')] ++ (extra' ++ [("i", .i32 i2), ("i", .i32 i1)]) ++ [("is_comp", .arrI32 arr2), ("n", .i32 n)])
      (.ret (.var "cnt"))
      (.returned (.i32 cnt'))
      2 := by
    exact ExecStmt.ret (v := .i32 cnt') (hEval := by simp [evalExpr, Env.lookup])
  have hBody : ExecStmt
      [("is_comp", .arrI32 is_comp), ("n", .i32 n)]
      Generated.compiled.body
      (.returned (.i32 cnt'))
      (((((1 + 1) + costInit) + ((1 + 1) + costMark)) + (1 + 1)) + ((1 + 1) + costCnt) + 2) := by
    exact ExecStmt.seqNormal
      (ExecStmt.seqNormal
        (ExecStmt.seqNormal
          (ExecStmt.seqNormal (ExecStmt.seqNormal hDeclI1 hInit) (ExecStmt.seqNormal hDeclI2 hMark))
          (by simpa only [List.append_nil] using hDeclCnt))
        (ExecStmt.seqNormal
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hDeclI3)
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hCount)))
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hRet)
  exact ⟨.i32 cnt', _, Exec.call rfl hBody rfl, by simpa [Val.toBitVec, sieve_countSpec] using hRes⟩
