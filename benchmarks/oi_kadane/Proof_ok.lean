import C2Prop
import Spec
import Generated

private def kadaneCond : C2Prop.CExpr :=
  .lt (.var "i") (.var "n")

private def kadaneBody : C2Prop.CStmt :=
  .seq
    (.seq
      (.seq
        (.decl .i32 "cand" (some (.add (.var "cur") (.index "a" (.var "i")))))
        (.assign "cur" (.cond (.gt (.var "cand") (.index "a" (.var "i")))
                              (.var "cand")
                              (.index "a" (.var "i")))))
      (.assign "best" (.cond (.gt (.var "cur") (.var "best"))
                             (.var "cur")
                             (.var "best"))))
    (.assign "i" (.add (.var "i") (.litI32 1#32)))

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

private def onlyCand (e : C2Prop.Env) : Prop :=
  ∀ p ∈ e, p.1 = "cand"

private theorem lookup_append_onlyCand {e : C2Prop.Env} (he : onlyCand e) {k : String}
    (hk : k ≠ "cand") (rest : C2Prop.Env) :
    C2Prop.Env.lookup (e ++ rest) k = C2Prop.Env.lookup rest k := by
  induction e with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : hd.1 = "cand" := he hd (by simp)
    have htl : onlyCand tl := fun p hp => he p (by simp [hp])
    have hne : (hd.1 == k) = false := by rw [hhd]; exact beq_false_of_ne (Ne.symm hk)
    simp only [List.cons_append, C2Prop.Env.lookup, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih htl

private theorem update_append_onlyCand {e : C2Prop.Env} (he : onlyCand e) {k : String}
    (hk : k ≠ "cand") (rest rest' : C2Prop.Env) (v : C2Prop.Val)
    (hUpd : C2Prop.Env.update rest k v = .ok rest') :
    C2Prop.Env.update (e ++ rest) k v = .ok (e ++ rest') := by
  induction e with
  | nil => exact hUpd
  | cons hd tl ih =>
    have hhd : hd.1 = "cand" := he hd (by simp)
    have htl : onlyCand tl := fun p hp => he p (by simp [hp])
    have hne : (hd.1 == k) = false := by rw [hhd]; exact beq_false_of_ne (Ne.symm hk)
    simp only [List.cons_append, C2Prop.Env.update, hne, Bool.false_eq_true, ↓reduceIte,
               ih htl, bind, Except.bind]

private theorem maxEndAt_bound (a : List C2Prop.I32) (n : Nat)
    (hBnd : ∀ (i : Nat) (hi : i < a.length), i < n → (-10000 : Int) ≤ a[i].toInt ∧ a[i].toInt ≤ 10000) :
    ∀ (k : Nat), k < n →
      (-10000 : Int) * (k + 1) ≤ maxEndAt a k ∧ maxEndAt a k ≤ 10000 * (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro h0
    unfold maxEndAt
    split
    · rename_i hlt; have := hBnd 0 hlt h0; omega
    · omega
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    unfold maxEndAt
    by_cases hlt : k + 1 < a.length
    · have hai := hBnd (k + 1) hlt hk
      simp only [hlt, ↓reduceDIte, Int.max_def]
      split <;> omega
    · simp only [hlt, ↓reduceDIte, Int.max_def]
      split <;> omega

private theorem kadane_loop (a : List C2Prop.I32) (n : C2Prop.I32)
    (hNLo : 1 ≤ n.toInt) (hNHi : n.toInt ≤ a.length) (hNMax : n.toInt ≤ 10000)
    (hBnd : ∀ (i : Nat) (hi : i < a.length), i < n.toNat → (-10000 : Int) ≤ a[i].toInt ∧ a[i].toInt ≤ 10000) :
    ∀ (k : Nat) (extra : C2Prop.Env) (i cur best : C2Prop.I32),
      onlyCand extra →
      1 ≤ i.toInt →
      i.toInt ≤ n.toInt →
      n.toNat - i.toNat ≤ k →
      cur.toInt = maxEndAt a (i.toNat - 1) →
      best.toInt = maxSubUpTo a (i.toNat - 1) →
      ∃ (extra' : C2Prop.Env) (cur' best' : C2Prop.I32) (cost : Nat),
        C2Prop.ExecStmt
          (extra ++ [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur), ("a", .arrI32 a), ("n", .i32 n)])
          (.whileLoop kadaneCond kadaneBody)
          (.normal (extra' ++ [("i", .i32 n), ("best", .i32 best'), ("cur", .i32 cur'), ("a", .arrI32 a), ("n", .i32 n)]))
          cost ∧
        onlyCand extra' ∧
        best'.toInt = maxSubUpTo a (n.toNat - 1) := by
  have h1Int : (1#32 : C2Prop.I32).toInt = 1 := rfl
  have hNtoNat : n.toInt = (n.toNat : Int) := i32_toInt_eq_toNat n (by omega)
  intro k
  induction k with
  | zero =>
    intro extra i cur best hEC hiLo hiHi hk hCur hBest
    have hItoNat : i.toInt = (i.toNat : Int) := i32_toInt_eq_toNat i (by omega)
    have hiEq : i = n := BitVec.eq_of_toNat_eq (by omega)
    subst hiEq
    refine ⟨extra, cur, best, 4, ?_, hEC, hBest⟩
    apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 3)
    · have hLkI := lookup_append_onlyCand hEC (k := "i") (by decide)
        [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur), ("a", .arrI32 a), ("n", .i32 i)]
      have hLkN := lookup_append_onlyCand hEC (k := "n") (by decide)
        [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur), ("a", .arrI32 a), ("n", .i32 i)]
      simp [kadaneCond, C2Prop.evalExpr, hLkI, hLkN, C2Prop.Env.lookup,
            C2Prop.boolToI32, bind, Except.bind]
    · rfl
  | succ k ih =>
    intro extra i cur best hEC hiLo hiHi hk hCur hBest
    have hItoNat : i.toInt = (i.toNat : Int) := i32_toInt_eq_toNat i (by omega)
    by_cases hLt : i.toInt < n.toInt
    · have hINatLt : i.toNat < n.toNat := by omega
      have hINatLtA : i.toNat < a.length := by omega
      let ai : C2Prop.I32 := a[i.toNat]
      have hGetAi : C2Prop.arrayGetChecked (.arrI32 a) (.i32 i) = .ok (.i32 ai) := by
        simp [C2Prop.arrayGetChecked, show 0 ≤ i.toInt by omega,
              show i.toInt.toNat = i.toNat by omega, ai, hINatLtA]
      have hCurB := maxEndAt_bound a n.toNat hBnd (i.toNat - 1) (by omega)
      have hAiB : (-10000 : Int) ≤ ai.toInt ∧ ai.toInt ≤ 10000 := hBnd i.toNat hINatLtA hINatLt
      have hCandLo : (-2147483648 : Int) ≤ cur.toInt + ai.toInt := by omega
      have hCandHi : cur.toInt + ai.toInt ≤ 2147483647 := by omega
      let cand : C2Prop.I32 := BitVec.ofInt 32 (cur.toInt + ai.toInt)
      have hCandInt : cand.toInt = cur.toInt + ai.toInt := i32_ofInt_toInt _ hCandLo hCandHi
      have hAddCand : C2Prop.i32AddChecked cur ai = .ok (.i32 cand) :=
        i32_add_ok cur ai hCandLo hCandHi
      let cur1 : C2Prop.I32 := if cand.toInt > ai.toInt then cand else ai
      let best1 : C2Prop.I32 := if cur1.toInt > best.toInt then cur1 else best
      let i1 : C2Prop.I32 := BitVec.ofInt 32 (i.toInt + 1)
      have hI1Int : i1.toInt = i.toInt + 1 := i32_ofInt_toInt _ (by omega) (by omega)
      have hI1toNat : i1.toInt = (i1.toNat : Int) := i32_toInt_eq_toNat i1 (by omega)
      have hAddI : C2Prop.i32AddChecked i 1#32 = .ok (.i32 i1) := i32_add_ok i 1#32 (by omega) (by omega)
      have hCur1Eq : cur1.toInt = maxEndAt a i.toNat := by
        have hSucc : i.toNat = (i.toNat - 1) + 1 := by omega
        conv => rhs; rw [hSucc]
        rw [maxEndAt]
        have hIn : (i.toNat - 1) + 1 < a.length := by omega
        simp only [show (i.toNat - 1) + 1 = i.toNat by omega, hINatLtA, ↓reduceDIte]
        dsimp only [cur1]
        have hEqAi : a[i.toNat] = ai := rfl
        rw [hEqAi, ← hCur]
        simp only [Int.max_def]
        split <;> split <;> omega
      have hBest1Eq : best1.toInt = maxSubUpTo a i.toNat := by
        have hSucc : i.toNat = (i.toNat - 1) + 1 := by omega
        conv => rhs; rw [hSucc]
        rw [maxSubUpTo]
        rw [← hBest, show (i.toNat - 1) + 1 = i.toNat by omega, ← hCur1Eq]
        dsimp only [best1]
        simp only [Int.max_def]
        split <;> split <;> omega
      let extra1 : C2Prop.Env := ("cand", .i32 cand) :: extra
      have hEC1 : onlyCand extra1 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hEC p hp'
      rcases ih extra1 i1 cur1 best1 hEC1 (by omega) (by omega) (by omega)
        (by rw [show i1.toNat - 1 = i.toNat by omega]; exact hCur1Eq)
        (by rw [show i1.toNat - 1 = i.toNat by omega]; exact hBest1Eq) with
        ⟨extra', cur', best', costRest, hRest, hEC', hPost⟩
      have hLkI0 := lookup_append_onlyCand hEC (k := "i") (by decide)
        [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkN0 := lookup_append_onlyCand hEC (k := "n") (by decide)
        [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkC0 := lookup_append_onlyCand hEC (k := "cur") (by decide)
        [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkA0 := lookup_append_onlyCand hEC (k := "a") (by decide)
        [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkI1 := lookup_append_onlyCand hEC1 (k := "i") (by decide)
        [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkA1 := lookup_append_onlyCand hEC1 (k := "a") (by decide)
        [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkC2 := lookup_append_onlyCand hEC1 (k := "cur") (by decide)
        [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur1), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkB2 := lookup_append_onlyCand hEC1 (k := "best") (by decide)
        [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur1), ("a", .arrI32 a), ("n", .i32 n)]
      have hLkI3 := lookup_append_onlyCand hEC1 (k := "i") (by decide)
        [("i", .i32 i), ("best", .i32 best1), ("cur", .i32 cur1), ("a", .arrI32 a), ("n", .i32 n)]
      let cCur : Nat := if cand.toInt > ai.toInt then 5 + 1 + 1 else 5 + 3 + 1
      let cBest : Nat := if cur1.toInt > best.toInt then 3 + 1 + 1 else 3 + 1 + 1
      refine ⟨extra', cur', best', 3 + (((6 + (cCur + 1)) + (cBest + 1)) + 4) + costRest + 1,
              ?_, hEC', hPost⟩
      apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 1#32)
        (env1 := extra1 ++ [("i", .i32 i1), ("best", .i32 best1), ("cur", .i32 cur1), ("a", .arrI32 a), ("n", .i32 n)])
      · simp [kadaneCond, C2Prop.evalExpr, hLkI0, hLkN0, C2Prop.Env.lookup,
              C2Prop.boolToI32, hLt, bind, Except.bind]
      · rfl
      · apply C2Prop.ExecStmt.seqNormal
          (env1 := extra1 ++ [("i", .i32 i), ("best", .i32 best1), ("cur", .i32 cur1), ("a", .arrI32 a), ("n", .i32 n)])
        · apply C2Prop.ExecStmt.seqNormal
            (env1 := extra1 ++ [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur1), ("a", .arrI32 a), ("n", .i32 n)])
          · apply C2Prop.ExecStmt.seqNormal
              (env1 := extra1 ++ [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur), ("a", .arrI32 a), ("n", .i32 n)])
            · apply C2Prop.ExecStmt.declSome (v := .i32 cand) (c := 5)
              · simp [C2Prop.evalExpr, hLkC0, hLkA0, hLkI0, C2Prop.Env.lookup,
                      hGetAi, hAddCand, bind, Except.bind]
              · rfl
            · apply C2Prop.ExecStmt.assign (v := .i32 cur1) (c := cCur)
              · dsimp only [C2Prop.evalExpr, bind, Except.bind]
                rw [hLkA1, hLkI1]
                by_cases hGt : cand.toInt > ai.toInt
                · simp [extra1, C2Prop.Env.lookup, hGetAi,
                        C2Prop.boolToI32, C2Prop.Val.isTruthy, hGt, cur1, cCur]
                · simp [extra1, C2Prop.Env.lookup, hGetAi,
                        C2Prop.boolToI32, C2Prop.Val.isTruthy, hGt, cur1, cCur]
              · exact update_append_onlyCand hEC1 (by decide) _ _ _ (by rfl)
          · apply C2Prop.ExecStmt.assign (v := .i32 best1) (c := cBest)
            · dsimp only [C2Prop.evalExpr, bind, Except.bind]
              rw [hLkC2, hLkB2]
              by_cases hGt : cur1.toInt > best.toInt
              · simp [C2Prop.Env.lookup, C2Prop.boolToI32, C2Prop.Val.isTruthy,
                      hGt, best1, cBest]
              · simp [C2Prop.Env.lookup, C2Prop.boolToI32, C2Prop.Val.isTruthy,
                      hGt, best1, cBest]
            · exact update_append_onlyCand hEC1 (by decide) _ _ _ (by rfl)
        · apply C2Prop.ExecStmt.assign (v := .i32 i1) (c := 3)
          · simp [C2Prop.evalExpr, hLkI3, C2Prop.Env.lookup, hAddI, bind, Except.bind]
          · exact update_append_onlyCand hEC1 (by decide) _ _ _ (by rfl)
      · exact hRest
    · have hiEq : i = n := BitVec.eq_of_toNat_eq (by omega)
      subst hiEq
      refine ⟨extra, cur, best, 4, ?_, hEC, hBest⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 0#32) (c1 := 3)
      · have hLkI := lookup_append_onlyCand hEC (k := "i") (by decide)
          [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur), ("a", .arrI32 a), ("n", .i32 i)]
        have hLkN := lookup_append_onlyCand hEC (k := "n") (by decide)
          [("i", .i32 i), ("best", .i32 best), ("cur", .i32 cur), ("a", .arrI32 a), ("n", .i32 i)]
        simp [kadaneCond, C2Prop.evalExpr, hLkI, hLkN, C2Prop.Env.lookup,
              C2Prop.boolToI32, bind, Except.bind]
      · rfl

theorem verified : C2Prop.Generated.obligation := by
  intro a n hPre
  rcases hPre with ⟨hNLo, hNHi, hBndFull⟩
  have hNtoNat : n.toInt = (n.toNat : Int) := i32_toInt_eq_toNat n (by omega)
  have hNMax : n.toInt ≤ 10000 := (hBndFull 0 (by omega) (by omega)).2.2
  have hBnd : ∀ (i : Nat) (hi : i < a.length), i < n.toNat → (-10000 : Int) ≤ a[i].toInt ∧ a[i].toInt ≤ 10000 :=
    fun i hi hlt => ⟨(hBndFull i hi hlt).1, (hBndFull i hi hlt).2.1⟩
  have h0Lt : 0 < a.length := by omega
  let a0 : C2Prop.I32 := a[0]
  have hGet0 : C2Prop.arrayGetChecked (.arrI32 a) (.i32 0#32) = .ok (.i32 a0) := by
    simp [C2Prop.arrayGetChecked, h0Lt, a0]
  have hCur0 : a0.toInt = maxEndAt a 0 := by simp [maxEndAt, h0Lt, a0]
  have hBest0 : a0.toInt = maxSubUpTo a 0 := by simp [maxSubUpTo, maxEndAt, h0Lt, a0]
  rcases kadane_loop a n hNLo hNHi hNMax hBnd n.toNat [] 1#32 a0 a0
    (by intro p hp; nomatch hp) (by decide) hNLo (by omega) hCur0 hBest0 with
    ⟨extra', cur', best', cost, hLoop, hEC', hPost⟩
  refine ⟨.i32 best', (((4 + 4) + 2) + cost) + 2, ?_, ?_⟩
  · apply C2Prop.Exec.call (env := [("a", .arrI32 a), ("n", .i32 n)])
    · rfl
    · apply C2Prop.ExecStmt.seqNormal
        (env1 := extra' ++ [("i", .i32 n), ("best", .i32 best'), ("cur", .i32 cur'), ("a", .arrI32 a), ("n", .i32 n)])
      · apply C2Prop.ExecStmt.seqNormal
          (env1 := [("i", .i32 1#32), ("best", .i32 a0), ("cur", .i32 a0), ("a", .arrI32 a), ("n", .i32 n)])
        · apply C2Prop.ExecStmt.seqNormal
            (env1 := [("best", .i32 a0), ("cur", .i32 a0), ("a", .arrI32 a), ("n", .i32 n)])
          · apply C2Prop.ExecStmt.seqNormal
              (env1 := [("cur", .i32 a0), ("a", .arrI32 a), ("n", .i32 n)])
            · apply C2Prop.ExecStmt.declSome (v := .i32 a0) (c := 3)
              · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hGet0, bind, Except.bind]
              · rfl
            · apply C2Prop.ExecStmt.declSome (v := .i32 a0) (c := 3)
              · simp [C2Prop.evalExpr, C2Prop.Env.lookup, hGet0, bind, Except.bind]
              · rfl
          · apply C2Prop.ExecStmt.declSome (v := .i32 1#32) (c := 1)
            · rfl
            · rfl
        · exact hLoop
      · apply C2Prop.ExecStmt.ret (v := .i32 best') (c := 1)
        have hLkB := lookup_append_onlyCand hEC' (k := "best") (by decide)
          [("i", .i32 n), ("best", .i32 best'), ("cur", .i32 cur'), ("a", .arrI32 a), ("n", .i32 n)]
        simp [C2Prop.evalExpr, hLkB, C2Prop.Env.lookup]
    · rfl
  · simp [C2Prop.Val.toBitVec, kadaneSpec, hPost]
