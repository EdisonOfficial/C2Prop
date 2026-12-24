import Generated

namespace C2Prop.Proof

open C2Prop

private def onlyWVC (extra : Env) : Prop :=
  ∀ p ∈ extra, p.1 = "w" ∨ p.1 = "v" ∨ p.1 = "c"

private theorem lookup_append_onlyWVC (extra tail : Env) (h : onlyWVC extra)
    (k : String) (hw : k ≠ "w") (hv : k ≠ "v") (hc : k ≠ "c") :
    Env.lookup (extra ++ tail) k = Env.lookup tail k := by
  induction extra with
  | nil => rfl
  | cons p rest ih =>
    have hp := h p (by simp)
    have hne : (p.1 == k) = false := by
      rcases hp with h1 | h1 | h1 <;> rw [h1] <;> simp [Ne.symm hw, Ne.symm hv, Ne.symm hc]
    have hrest : onlyWVC rest := fun q hq => h q (by simp [hq])
    simp [Env.lookup, hne]
    exact ih hrest

private theorem update_append_onlyWVC (extra tail tail' : Env) (h : onlyWVC extra)
    (k : String) (v : Val) (hw : k ≠ "w") (hv : k ≠ "v") (hc : k ≠ "c")
    (hUpd : Env.update tail k v = .ok tail') :
    Env.update (extra ++ tail) k v = .ok (extra ++ tail') := by
  induction extra with
  | nil => simpa using hUpd
  | cons p rest ih =>
    have hp := h p (by simp)
    have hne : (p.1 == k) = false := by
      rcases hp with h1 | h1 | h1 <;> rw [h1] <;> simp [Ne.symm hw, Ne.symm hv, Ne.symm hc]
    have hrest : onlyWVC rest := fun q hq => h q (by simp [hq])
    have ih' := ih hrest
    simp [Env.update, hne, ih', bind, Except.bind]

private theorem i32_toInt_eq_toNat (x : I32) (h : 0 ≤ x.toInt) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_msb_cond] at h ⊢
  split at h
  · have := x.isLt
    omega
  · simp_all

private theorem inI32Range_of_bounds (x : Int) (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    C2Prop.inI32Range x = true := by
  simp [C2Prop.inI32Range, C2Prop.I32_MIN, C2Prop.I32_MAX]
  exact decide_eq_true ⟨hlo, hhi⟩

private theorem ofInt_toInt_eq (x : Int) (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  simp only [Int.bmod]
  omega

private theorem knapVal_bounds (wt val : List I32) (n : I32)
    (hVal : ∀ (i : Nat) (h2 : i < val.length), i < n.toNat → 0 ≤ val[i].toInt ∧ val[i].toInt ≤ 1000000)
    (i c : Nat) (hi : i ≤ n.toNat) :
    0 ≤ knapVal wt val i c ∧ knapVal wt val i c ≤ (i : Int) * 1000000 := by
  induction i generalizing c with
  | zero => simp [knapVal]
  | succ i ih =>
    have hi' : i ≤ n.toNat := by omega
    have hPrev := ih c hi'
    rw [knapVal.eq_2]
    by_cases h1 : i < wt.length
    · by_cases h2 : i < val.length
      · have hvi := hVal i h2 (by omega)
        simp only [dite_eq_left h1, dite_eq_left h2]
        by_cases hw : wt[i].toNat ≤ c
        · simp only [ite_eq_left hw]
          have hSub := ih (c - wt[i].toNat) hi'
          constructor <;> omega
        · simp only [ite_eq_right hw]
          constructor <;> omega
      · simp only [dite_eq_left h1, dite_eq_right h2]
        constructor <;> omega
    · simp only [dite_eq_right h1]
      constructor <;> omega

private theorem knapVal_succ_eq_of_lt (wt val : List I32) (i c : Nat)
    (h1 : i < wt.length) (h2 : i < val.length) (h : c < wt[i].toNat) :
    knapVal wt val (i + 1) c = knapVal wt val i c := by
  rw [knapVal.eq_2]
  simp only [dite_eq_left h1, dite_eq_left h2, ite_eq_right (by omega : ¬ wt[i].toNat ≤ c)]

private theorem knapVal_succ_eq_of_ge (wt val : List I32) (i c : Nat)
    (h1 : i < wt.length) (h2 : i < val.length) (h : wt[i].toNat ≤ c) :
    knapVal wt val (i + 1) c = max (knapVal wt val i c) (knapVal wt val i (c - wt[i].toNat) + val[i].toInt) := by
  rw [knapVal.eq_2]
  simp only [dite_eq_left h1, dite_eq_left h2, ite_eq_left h]

private theorem eval_i32_le_false (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1))
    (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (hlt : ¬ a.toInt ≤ b.toInt) :
    evalExpr env (.le e1 e2) = .ok (.i32 0#32, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, boolToI32, bind, Except.bind, decide_eq_false hlt]

private theorem eval_i32_le_true (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1))
    (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (hle : a.toInt ≤ b.toInt) :
    evalExpr env (.le e1 e2) = .ok (.i32 1#32, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, boolToI32, bind, Except.bind, decide_eq_true hle]

private theorem eval_i32_lt_false (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1))
    (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (h : ¬ a.toInt < b.toInt) :
    evalExpr env (.lt e1 e2) = .ok (.i32 0#32, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, boolToI32, bind, Except.bind, decide_eq_false h]

private theorem eval_i32_lt_true (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1))
    (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (h : a.toInt < b.toInt) :
    evalExpr env (.lt e1 e2) = .ok (.i32 1#32, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, boolToI32, bind, Except.bind, decide_eq_true h]

private theorem eval_i32_ge_false (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1))
    (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (h : ¬ a.toInt ≥ b.toInt) :
    evalExpr env (.ge e1 e2) = .ok (.i32 0#32, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, boolToI32, bind, Except.bind, decide_eq_false h]

private theorem eval_i32_ge_true (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1))
    (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (h : a.toInt ≥ b.toInt) :
    evalExpr env (.ge e1 e2) = .ok (.i32 1#32, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, boolToI32, bind, Except.bind, decide_eq_true h]

private theorem eval_i32_gt_false (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1))
    (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (h : ¬ a.toInt > b.toInt) :
    evalExpr env (.gt e1 e2) = .ok (.i32 0#32, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, boolToI32, bind, Except.bind, decide_eq_false h]

private theorem eval_i32_gt_true (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1))
    (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (h : a.toInt > b.toInt) :
    evalExpr env (.gt e1 e2) = .ok (.i32 1#32, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, boolToI32, bind, Except.bind, decide_eq_true h]

private theorem eval_index_i32 (env : Env) (arrName : VarName) (idx : CExpr)
    (arr : List I32) (k : I32) (ci : Nat)
    (hLk : Env.lookup env arrName = some (.arrI32 arr))
    (hIdx : evalExpr env idx = .ok (.i32 k, ci))
    (hk0 : 0 ≤ k.toInt) (hkLt : k.toNat < arr.length) :
    evalExpr env (.index arrName idx) = .ok (.i32 arr[k.toNat], ci + 2) := by
  have hkEq : k.toInt.toNat = k.toNat := by
    have := i32_toInt_eq_toNat k hk0
    omega
  simp [evalExpr, hLk, hIdx, arrayGetChecked, bind, Except.bind, hk0, hkEq, hkLt]

private theorem init_loop_exec (wt val : List I32) (n cap : I32) (dp0 : List I32)
    (hCap0 : 0 ≤ cap.toInt) (hCapMax : cap.toInt ≤ 1000000) (hDpLen : cap.toInt < dp0.length)
    (c : I32) (dp : List I32)
    (hc0 : 0 ≤ c.toInt) (hc1 : c.toInt ≤ cap.toInt + 1)
    (hLen : dp.length = dp0.length)
    (hZero : ∀ (k : Nat) (hk : k < dp.length), k < c.toNat → dp[k].toInt = 0)
    (hTail : ∀ (k : Nat) (h1 : k < dp.length) (h2 : k < dp0.length), cap.toNat < k → dp[k] = dp0[k]) :
    ∃ (dp' : List I32) (c' : I32) (cost : Nat),
      ExecStmt
        [("c", .i32 c), ("wt", .arrI32 wt), ("val", .arrI32 val), ("n", .i32 n), ("dp", .arrI32 dp), ("cap", .i32 cap)]
        (.whileLoop (.le (.var "c") (.var "cap"))
          (.seq (.arrayAssign "dp" (.var "c") (.litI32 (BitVec.ofInt 32 (0))))
                (.assign "c" (.add (.var "c") (.litI32 (BitVec.ofInt 32 (1)))))))
        (.normal [("c", .i32 c'), ("wt", .arrI32 wt), ("val", .arrI32 val), ("n", .i32 n), ("dp", .arrI32 dp'), ("cap", .i32 cap)])
        cost ∧
      dp'.length = dp0.length ∧
      (∀ (k : Nat) (hk : k < dp'.length), k ≤ cap.toNat → dp'[k].toInt = 0) ∧
      (∀ (k : Nat) (h1 : k < dp'.length) (h2 : k < dp0.length), cap.toNat < k → dp'[k] = dp0[k]) := by
  have hCapNat : cap.toInt = (cap.toNat : Int) := i32_toInt_eq_toNat cap hCap0
  have hMeas : ∀ (m : Nat) (c : I32) (dp : List I32),
      0 ≤ c.toInt → c.toInt ≤ cap.toInt + 1 →
      (cap.toInt + 1 - c.toInt).toNat = m →
      dp.length = dp0.length →
      (∀ (k : Nat) (hk : k < dp.length), k < c.toNat → dp[k].toInt = 0) →
      (∀ (k : Nat) (h1 : k < dp.length) (h2 : k < dp0.length), cap.toNat < k → dp[k] = dp0[k]) →
      ∃ (dp' : List I32) (c' : I32) (cost : Nat),
        ExecStmt
          [("c", .i32 c), ("wt", .arrI32 wt), ("val", .arrI32 val), ("n", .i32 n), ("dp", .arrI32 dp), ("cap", .i32 cap)]
          (.whileLoop (.le (.var "c") (.var "cap"))
            (.seq (.arrayAssign "dp" (.var "c") (.litI32 (BitVec.ofInt 32 (0))))
                  (.assign "c" (.add (.var "c") (.litI32 (BitVec.ofInt 32 (1)))))))
          (.normal [("c", .i32 c'), ("wt", .arrI32 wt), ("val", .arrI32 val), ("n", .i32 n), ("dp", .arrI32 dp'), ("cap", .i32 cap)])
          cost ∧
        dp'.length = dp0.length ∧
        (∀ (k : Nat) (hk : k < dp'.length), k ≤ cap.toNat → dp'[k].toInt = 0) ∧
        (∀ (k : Nat) (h1 : k < dp'.length) (h2 : k < dp0.length), cap.toNat < k → dp'[k] = dp0[k]) := by
    intro m
    induction m with
    | zero =>
      intro c dp hc0 hc1 hm hLen hZero hTail
      have hgt : cap.toInt < c.toInt := by omega
      have hCNat : c.toInt = (c.toNat : Int) := i32_toInt_eq_toNat c hc0
      refine ⟨dp, c, (1 + 1 + 1) + 1, ?_, hLen, ?_, hTail⟩
      · exact ExecStmt.whileFalse
          (hCond := eval_i32_le_false _ _ _ c cap 1 1 (by simp [evalExpr, Env.lookup]) (by simp [evalExpr, Env.lookup]) (by omega))
          (hFalse := by simp [Val.isTruthy])
      · intro k hk hkle
        exact hZero k hk (by omega)
    | succ m ih =>
      intro c dp hc0 hc1 hm hLen hZero hTail
      have hle : c.toInt ≤ cap.toInt := by omega
      have hCNat : c.toInt = (c.toNat : Int) := i32_toInt_eq_toNat c hc0
      have hcLtDp : c.toNat < dp.length := by omega
      let dp1 := dp.set c.toNat 0#32
      let c1 : I32 := BitVec.ofInt 32 (c.toInt + 1)
      have hc1_toInt : c1.toInt = c.toInt + 1 := ofInt_toInt_eq (c.toInt + 1) (by omega) (by omega)
      have hc1_0 : 0 ≤ c1.toInt := by omega
      have hc1_1 : c1.toInt ≤ cap.toInt + 1 := by omega
      have hc1_nat : c1.toInt = (c1.toNat : Int) := i32_toInt_eq_toNat c1 hc1_0
      have hdp1_len : dp1.length = dp0.length := by simp [dp1, hLen]
      have hAdd : i32AddChecked c 1#32 = .ok (.i32 c1) := by
        have hRange : inI32Range (c.toInt + 1) = true := inI32Range_of_bounds _ (by omega) (by omega)
        simp [i32AddChecked, hRange, c1]
      have hSet : arraySetChecked (.arrI32 dp) (.i32 c) (.i32 0#32) = .ok (.arrI32 dp1) := by
        have hcEq : c.toInt.toNat = c.toNat := by omega
        simp [arraySetChecked, hc0, hcEq, hcLtDp, dp1]
      have hArr : ExecStmt
          [("c", .i32 c), ("wt", .arrI32 wt), ("val", .arrI32 val), ("n", .i32 n), ("dp", .arrI32 dp), ("cap", .i32 cap)]
          (.arrayAssign "dp" (.var "c") (.litI32 (BitVec.ofInt 32 (0))))
          (.normal [("c", .i32 c), ("wt", .arrI32 wt), ("val", .arrI32 val), ("n", .i32 n), ("dp", .arrI32 dp1), ("cap", .i32 cap)])
          (1 + 1 + 2) := by
        exact ExecStmt.arrayAssign
          (hLookup := by simp [Env.lookup])
          (hIdx := by simp [evalExpr, Env.lookup])
          (hRhs := by simp [evalExpr])
          (hSet := hSet)
          (hUpd := by simp [Env.update, Val.type, show (CType.arrI32 == CType.arrI32) = true by rfl, show (CType.i32 == CType.i32) = true by rfl, bind, Except.bind])
      have hStep : ExecStmt
          [("c", .i32 c), ("wt", .arrI32 wt), ("val", .arrI32 val), ("n", .i32 n), ("dp", .arrI32 dp1), ("cap", .i32 cap)]
          (.assign "c" (.add (.var "c") (.litI32 (BitVec.ofInt 32 (1)))))
          (.normal [("c", .i32 c1), ("wt", .arrI32 wt), ("val", .arrI32 val), ("n", .i32 n), ("dp", .arrI32 dp1), ("cap", .i32 cap)])
          (1 + 1 + 1 + 1) := by
        exact ExecStmt.assign (v := .i32 c1)
          (hEval := by simp [evalExpr, Env.lookup, evalBinOpAll, bind, Except.bind, hAdd])
          (hUpd := by simp [Env.update, Val.type, show (CType.arrI32 == CType.arrI32) = true by rfl, show (CType.i32 == CType.i32) = true by rfl, bind, Except.bind])
      have hZero1 : ∀ (k : Nat) (hk : k < dp1.length), k < c1.toNat → dp1[k].toInt = 0 := by
        intro k hk hlt
        by_cases hkeq : c.toNat = k
        · subst hkeq
          simp [dp1, List.getElem_set_self]
        · have hk' : k < dp.length := by simpa [dp1] using hk
          rw [show dp1[k] = dp[k] from List.getElem_set_ne (by omega) _]
          exact hZero k hk' (by omega)
      have hTail1 : ∀ (k : Nat) (h1 : k < dp1.length) (h2 : k < dp0.length), cap.toNat < k → dp1[k] = dp0[k] := by
        intro k h1 h2 hgt
        have h1' : k < dp.length := by simpa [dp1] using h1
        rw [show dp1[k] = dp[k] from List.getElem_set_ne (by omega) _]
        exact hTail k h1' h2 hgt
      obtain ⟨dp', c', cost', hExec', hLen', hZero', hTail'⟩ :=
        ih c1 dp1 hc1_0 hc1_1 (by omega) hdp1_len hZero1 hTail1
      refine ⟨dp', c', (1 + 1 + 1) + ((1 + 1 + 2) + (1 + 1 + 1 + 1)) + cost' + 1, ?_, hLen', hZero', hTail'⟩
      exact ExecStmt.whileTrueNormal
        (hCond := eval_i32_le_true _ _ _ c cap 1 1 (by simp [evalExpr, Env.lookup]) (by simp [evalExpr, Env.lookup]) hle)
        (hTrue := by simp [Val.isTruthy])
        (hBody := ExecStmt.seqNormal hArr hStep)
        (hRest := hExec')
  exact hMeas (cap.toInt + 1 - c.toInt).toNat c dp hc0 hc1 rfl hLen hZero hTail

private theorem inner_loop_exec (wt val : List I32) (n cap i w v cInit : I32) (dp0 : List I32) (extra : Env)
    (hExtra : onlyWVC extra)
    (hi0 : 0 ≤ i.toInt) (hiLt : i.toInt < n.toInt)
    (hnMax : n.toInt ≤ 1000)
    (hCap0 : 0 ≤ cap.toInt) (hCapMax : cap.toInt ≤ 1000000) (hDpLen : cap.toInt < dp0.length)
    (hWtB : ∀ (j : Nat) (h1 : j < wt.length), j < n.toNat → 0 ≤ wt[j].toInt ∧ wt[j].toInt ≤ cap.toInt)
    (hValB : ∀ (j : Nat) (h2 : j < val.length), j < n.toNat → 0 ≤ val[j].toInt ∧ val[j].toInt ≤ 1000000)
    (hiWt : i.toNat < wt.length) (hiVal : i.toNat < val.length)
    (hwEq : w = wt[i.toNat]) (hvEq : v = val[i.toNat])
    (c : I32) (dp : List I32)
    (hc0 : w.toInt - 1 ≤ c.toInt) (hc1 : c.toInt ≤ cap.toInt)
    (hLen : dp.length = dp0.length)
    (hOld : ∀ (k : Nat) (hk : k < dp.length), (k : Int) ≤ c.toInt →
      dp[k].toInt = knapVal wt val i.toNat k)
    (hNew : ∀ (k : Nat) (hk : k < dp.length), c.toInt < (k : Int) → k ≤ cap.toNat →
      dp[k].toInt = knapVal wt val (i.toNat + 1) k)
    (hTail : ∀ (k : Nat) (h1 : k < dp.length) (h2 : k < dp0.length), cap.toNat < k →
      dp[k] = dp0[k]) :
    ∃ (dp' : List I32) (c' : I32) (cost : Nat),
      ExecStmt
        ([("c", Val.i32 c), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra ++
          [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)])
        (.whileLoop (.ge (.var "c") (.var "w"))
          (.seq
            (.ite (.gt (.add (.index "dp" (.sub (.var "c") (.var "w"))) (.var "v")) (.index "dp" (.var "c")))
              (.arrayAssign "dp" (.var "c") (.add (.index "dp" (.sub (.var "c") (.var "w"))) (.var "v")))
              .skip)
            (.assign "c" (.sub (.var "c") (.litI32 (BitVec.ofInt 32 (1)))))))
        (.normal ([("c", Val.i32 c'), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra ++
          [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp'), ("cap", Val.i32 cap)]))
        cost ∧
      dp'.length = dp0.length ∧
      (∀ (k : Nat) (hk : k < dp'.length), k ≤ cap.toNat →
        dp'[k].toInt = knapVal wt val (i.toNat + 1) k) ∧
      (∀ (k : Nat) (h1 : k < dp'.length) (h2 : k < dp0.length), cap.toNat < k →
        dp'[k] = dp0[k]) := by
  have hiNat : i.toInt = (i.toNat : Int) := i32_toInt_eq_toNat i hi0
  have hnNat : n.toInt = (n.toNat : Int) := i32_toInt_eq_toNat n (by omega)
  have hCapNat : cap.toInt = (cap.toNat : Int) := i32_toInt_eq_toNat cap hCap0
  have hwB : 0 ≤ w.toInt ∧ w.toInt ≤ cap.toInt := by rw [hwEq]; exact hWtB i.toNat hiWt (by omega)
  have hvB : 0 ≤ v.toInt ∧ v.toInt ≤ 1000000 := by rw [hvEq]; exact hValB i.toNat hiVal (by omega)
  have hwNat : w.toInt = (w.toNat : Int) := i32_toInt_eq_toNat w hwB.1
  have hMeas : ∀ (m : Nat) (c : I32) (dp : List I32),
      w.toInt - 1 ≤ c.toInt → c.toInt ≤ cap.toInt →
      (c.toInt - (w.toInt - 1)).toNat = m →
      dp.length = dp0.length →
      (∀ (k : Nat) (hk : k < dp.length), (k : Int) ≤ c.toInt →
        dp[k].toInt = knapVal wt val i.toNat k) →
      (∀ (k : Nat) (hk : k < dp.length), c.toInt < (k : Int) → k ≤ cap.toNat →
        dp[k].toInt = knapVal wt val (i.toNat + 1) k) →
      (∀ (k : Nat) (h1 : k < dp.length) (h2 : k < dp0.length), cap.toNat < k →
        dp[k] = dp0[k]) →
      ∃ (dp' : List I32) (c' : I32) (cost : Nat),
        ExecStmt
          ([("c", Val.i32 c), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra ++
            [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)])
          (.whileLoop (.ge (.var "c") (.var "w"))
            (.seq
              (.ite (.gt (.add (.index "dp" (.sub (.var "c") (.var "w"))) (.var "v")) (.index "dp" (.var "c")))
                (.arrayAssign "dp" (.var "c") (.add (.index "dp" (.sub (.var "c") (.var "w"))) (.var "v")))
                .skip)
              (.assign "c" (.sub (.var "c") (.litI32 (BitVec.ofInt 32 (1)))))))
          (.normal ([("c", Val.i32 c'), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra ++
            [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp'), ("cap", Val.i32 cap)]))
          cost ∧
        dp'.length = dp0.length ∧
        (∀ (k : Nat) (hk : k < dp'.length), k ≤ cap.toNat →
          dp'[k].toInt = knapVal wt val (i.toNat + 1) k) ∧
        (∀ (k : Nat) (h1 : k < dp'.length) (h2 : k < dp0.length), cap.toNat < k →
          dp'[k] = dp0[k]) := by
    intro m
    induction m with
    | zero =>
      intro c dp hc0 hc1 hm hLen hOld hNew hTail
      have hlt : c.toInt < w.toInt := by omega
      refine ⟨dp, c, (1 + 1 + 1) + 1, ?_, hLen, ?_, hTail⟩
      · exact ExecStmt.whileFalse
          (hCond := eval_i32_ge_false _ _ _ c w 1 1 (by simp [evalExpr, Env.lookup]) (by simp [evalExpr, Env.lookup]) (by omega))
          (hFalse := by simp [Val.isTruthy])
      · intro k hk hkle
        by_cases hkc : (k : Int) ≤ c.toInt
        · rw [hOld k hk hkc]
          symm
          have hwt_nat : wt[i.toNat].toNat = w.toNat := by rw [hwEq]
          exact knapVal_succ_eq_of_lt wt val i.toNat k hiWt hiVal (by omega)
        · exact hNew k hk (by omega) hkle
    | succ m ih =>
      intro c dp hc0 hc1 hm hLen hOld hNew hTail
      have hge : w.toInt ≤ c.toInt := by omega
      have hcNonNeg : 0 ≤ c.toInt := by omega
      have hCNat : c.toInt = (c.toNat : Int) := i32_toInt_eq_toNat c hcNonNeg
      have hcLtDp : c.toNat < dp.length := by omega
      let cmw : I32 := BitVec.ofInt 32 (c.toInt - w.toInt)
      have hcmw_toInt : cmw.toInt = c.toInt - w.toInt := ofInt_toInt_eq (c.toInt - w.toInt) (by omega) (by omega)
      have hcmw_nonNeg : 0 ≤ cmw.toInt := by omega
      have hcmw_nat : cmw.toInt = (cmw.toNat : Int) := i32_toInt_eq_toNat cmw hcmw_nonNeg
      have hcmwLtDp : cmw.toNat < dp.length := by omega
      have hSubCW : i32SubChecked c w = .ok (.i32 cmw) := by
        have hRange : inI32Range (c.toInt - w.toInt) = true := inI32Range_of_bounds _ (by omega) (by omega)
        simp [i32SubChecked, hRange, cmw]
      have hOldC : dp[c.toNat].toInt = knapVal wt val i.toNat c.toNat :=
        hOld c.toNat hcLtDp (by omega)
      have hOldCMW : dp[cmw.toNat].toInt = knapVal wt val i.toNat cmw.toNat :=
        hOld cmw.toNat hcmwLtDp (by omega)
      have hKV_bounds := knapVal_bounds wt val n hValB i.toNat cmw.toNat (by omega)
      let cand : I32 := BitVec.ofInt 32 (dp[cmw.toNat].toInt + v.toInt)
      have hcand_toInt : cand.toInt = dp[cmw.toNat].toInt + v.toInt :=
        ofInt_toInt_eq (dp[cmw.toNat].toInt + v.toInt) (by omega) (by omega)
      have hAddCand : i32AddChecked dp[cmw.toNat] v = .ok (.i32 cand) := by
        have hRange : inI32Range (dp[cmw.toNat].toInt + v.toInt) = true := inI32Range_of_bounds _ (by omega) (by omega)
        simp [i32AddChecked, hRange, cand]
      have hPreWVC : onlyWVC ([("c", Val.i32 c), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra) := by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl | rfl | h'
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact hExtra p h'
      let envCur : Env :=
        [("c", Val.i32 c), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra ++
          [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)]
      have hLkDp : Env.lookup envCur "dp" = some (.arrI32 dp) := by
        change Env.lookup (([("c", Val.i32 c), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra) ++
          [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)]) "dp" = _
        rw [lookup_append_onlyWVC _ _ hPreWVC "dp" (by decide) (by decide) (by decide)]
        simp [Env.lookup]
      have hEvalSub : evalExpr envCur (.sub (.var "c") (.var "w")) = .ok (.i32 cmw, 1 + 1 + 1) := by
        simp [evalExpr, envCur, Env.lookup, evalBinOpAll, bind, Except.bind, hSubCW]
      have hEvalIdxCMW : evalExpr envCur (.index "dp" (.sub (.var "c") (.var "w"))) =
          .ok (.i32 dp[cmw.toNat], (1 + 1 + 1) + 2) :=
        eval_index_i32 envCur "dp" (.sub (.var "c") (.var "w")) dp cmw _ hLkDp hEvalSub hcmw_nonNeg hcmwLtDp
      have hEvalRhs : evalExpr envCur (.add (.index "dp" (.sub (.var "c") (.var "w"))) (.var "v")) =
          .ok (.i32 cand, ((1 + 1 + 1) + 2) + 1 + 1) := by
        have hLkV : Env.lookup envCur "v" = some (.i32 v) := by simp [envCur, Env.lookup]
        change (do
          let (v1, c1) ← evalExpr envCur (.index "dp" (.sub (.var "c") (.var "w")))
          let (v2, c2) ← evalExpr envCur (.var "v")
          let r ← evalBinOpAll (fun a b => .ok (.u32 (u32Add a b))) i32AddChecked
            (fun a b => .ok (.u64 (u64Add a b))) (fun a b => .i64 <$> i64AddChecked a b)
            (fun a b => .ok (.f64 (f64Add a b))) v1 v2
          .ok (r, c1 + c2 + 1)) = _
        rw [hEvalIdxCMW]
        simp [evalExpr, hLkV, bind, Except.bind, hAddCand]
      have hEvalIdxC : evalExpr envCur (.index "dp" (.var "c")) =
          .ok (.i32 dp[c.toNat], 1 + 2) :=
        eval_index_i32 envCur "dp" (.var "c") dp c 1 hLkDp (by simp [evalExpr, envCur, Env.lookup]) hcNonNeg hcLtDp
      let c1 : I32 := BitVec.ofInt 32 (c.toInt - 1)
      have hc1_toInt : c1.toInt = c.toInt - 1 := ofInt_toInt_eq (c.toInt - 1) (by omega) (by omega)
      have hSubC1 : i32SubChecked c 1#32 = .ok (.i32 c1) := by
        have hRange : inI32Range (c.toInt - 1) = true := inI32Range_of_bounds _ (by omega) (by omega)
        simp [i32SubChecked, hRange, c1]
      have hcmw_eq_sub : cmw.toNat = c.toNat - wt[i.toNat].toNat := by
        have : wt[i.toNat].toNat = w.toNat := by rw [hwEq]
        omega
      have hKV_succ : knapVal wt val (i.toNat + 1) c.toNat =
          max dp[c.toNat].toInt cand.toInt := by
        rw [knapVal_succ_eq_of_ge wt val i.toNat c.toNat hiWt hiVal (by rw [← hwEq]; omega)]
        rw [hOldC, hcand_toInt, hOldCMW, hcmw_eq_sub, hvEq]
      by_cases hgt : dp[c.toNat].toInt < cand.toInt
      · let dp1 := dp.set c.toNat cand
        have hdp1_len : dp1.length = dp0.length := by simp [dp1, hLen]
        have hUpdDp : Env.update envCur "dp" (.arrI32 dp1) =
            .ok ([("c", Val.i32 c), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra ++
              [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp1), ("cap", Val.i32 cap)]) := by
          exact update_append_onlyWVC ([("c", Val.i32 c), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra) _ _
            hPreWVC "dp" (.arrI32 dp1) (by decide) (by decide) (by decide) (by simp [Env.update, Val.type, show (CType.arrI32 == CType.arrI32) = true by rfl, show (CType.i32 == CType.i32) = true by rfl, bind, Except.bind])
        have hSet : arraySetChecked (.arrI32 dp) (.i32 c) (.i32 cand) = .ok (.arrI32 dp1) := by
          have hcEq : c.toInt.toNat = c.toNat := by omega
          simp [arraySetChecked, hcNonNeg, hcEq, hcLtDp, dp1]
        have hArr := ExecStmt.arrayAssign
          (idx := .var "c")
          (ci := 1)
          (hLookup := hLkDp)
          (hIdx := by simp [evalExpr, envCur, Env.lookup])
          (hRhs := hEvalRhs)
          (hSet := hSet)
          (hUpd := hUpdDp)
        have hIte := ExecStmt.iteTrue
          (f := .skip)
          (hCond := eval_i32_gt_true envCur _ _ cand dp[c.toNat] _ _ hEvalRhs hEvalIdxC hgt)
          (hTrue := by simp [Val.isTruthy])
          (hBody := hArr)
        have hStep : ExecStmt
            ([("c", Val.i32 c), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra ++
              [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp1), ("cap", Val.i32 cap)])
            (.assign "c" (.sub (.var "c") (.litI32 (BitVec.ofInt 32 (1)))))
            (.normal ([("c", Val.i32 c1), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra ++
              [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp1), ("cap", Val.i32 cap)]))
            ((1 + 1 + 1) + 1) := by
          exact ExecStmt.assign (v := .i32 c1)
            (hEval := by simp [evalExpr, Env.lookup, evalBinOpAll, bind, Except.bind, hSubC1])
            (hUpd := by simp [Env.update, Val.type, show (CType.arrI32 == CType.arrI32) = true by rfl, show (CType.i32 == CType.i32) = true by rfl, bind, Except.bind])
        have hOld1 : ∀ (k : Nat) (hk : k < dp1.length), (k : Int) ≤ c1.toInt →
            dp1[k].toInt = knapVal wt val i.toNat k := by
          intro k hk hkle
          have hk' : k < dp.length := by simpa [dp1] using hk
          rw [show dp1[k] = dp[k] from List.getElem_set_ne (by omega) _]
          exact hOld k hk' (by omega)
        have hNew1 : ∀ (k : Nat) (hk : k < dp1.length), c1.toInt < (k : Int) → k ≤ cap.toNat →
            dp1[k].toInt = knapVal wt val (i.toNat + 1) k := by
          intro k hk hkgt hkle
          by_cases hkeq : c.toNat = k
          · subst hkeq
            simp [dp1, List.getElem_set_self, hKV_succ]
            omega
          · have hk' : k < dp.length := by simpa [dp1] using hk
            rw [show dp1[k] = dp[k] from List.getElem_set_ne (by omega) _]
            exact hNew k hk' (by omega) hkle
        have hTail1 : ∀ (k : Nat) (h1 : k < dp1.length) (h2 : k < dp0.length), cap.toNat < k →
            dp1[k] = dp0[k] := by
          intro k h1 h2 hgt'
          have h1' : k < dp.length := by simpa [dp1] using h1
          rw [show dp1[k] = dp[k] from List.getElem_set_ne (by omega) _]
          exact hTail k h1' h2 hgt'
        obtain ⟨dp', c', cost', hExec', hLen', hRes', hTail'⟩ :=
          ih c1 dp1 (by omega) (by omega) (by omega) hdp1_len hOld1 hNew1 hTail1
        exact ⟨dp', c', _, ExecStmt.whileTrueNormal
          (hCond := eval_i32_ge_true envCur _ _ c w 1 1 (by simp [evalExpr, envCur, Env.lookup]) (by simp [evalExpr, envCur, Env.lookup]) hge)
          (hTrue := by simp [Val.isTruthy])
          (hBody := ExecStmt.seqNormal hIte hStep)
          (hRest := hExec'), hLen', hRes', hTail'⟩
      · have hIte := ExecStmt.iteFalse
          (t := .arrayAssign "dp" (.var "c") (.add (.index "dp" (.sub (.var "c") (.var "w"))) (.var "v")))
          (hCond := eval_i32_gt_false envCur _ _ cand dp[c.toNat] _ _ hEvalRhs hEvalIdxC hgt)
          (hFalse := by simp [Val.isTruthy])
          (hBody := ExecStmt.skip)
        have hStep : ExecStmt envCur
            (.assign "c" (.sub (.var "c") (.litI32 (BitVec.ofInt 32 (1)))))
            (.normal ([("c", Val.i32 c1), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra ++
              [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)]))
            ((1 + 1 + 1) + 1) := by
          exact ExecStmt.assign (v := .i32 c1)
            (hEval := by simp [evalExpr, envCur, Env.lookup, evalBinOpAll, bind, Except.bind, hSubC1])
            (hUpd := by simp [envCur, Env.update, Val.type, show (CType.i32 == CType.i32) = true by rfl])
        have hOld1 : ∀ (k : Nat) (hk : k < dp.length), (k : Int) ≤ c1.toInt →
            dp[k].toInt = knapVal wt val i.toNat k := by
          intro k hk hkle
          exact hOld k hk (by omega)
        have hNew1 : ∀ (k : Nat) (hk : k < dp.length), c1.toInt < (k : Int) → k ≤ cap.toNat →
            dp[k].toInt = knapVal wt val (i.toNat + 1) k := by
          intro k hk hkgt hkle
          by_cases hkeq : c.toNat = k
          · subst hkeq
            rw [hKV_succ]
            omega
          · exact hNew k hk (by omega) hkle
        obtain ⟨dp', c', cost', hExec', hLen', hRes', hTail'⟩ :=
          ih c1 dp (by omega) (by omega) (by omega) hLen hOld1 hNew1 hTail
        exact ⟨dp', c', _, ExecStmt.whileTrueNormal
          (hCond := eval_i32_ge_true envCur _ _ c w 1 1 (by simp [evalExpr, envCur, Env.lookup]) (by simp [evalExpr, envCur, Env.lookup]) hge)
          (hTrue := by simp [Val.isTruthy])
          (hBody := ExecStmt.seqNormal hIte hStep)
          (hRest := hExec'), hLen', hRes', hTail'⟩
  exact hMeas (c.toInt - (w.toInt - 1)).toNat c dp hc0 hc1 rfl hLen hOld hNew hTail

private theorem outer_loop_exec (wt val : List I32) (n cap cInit : I32) (dp0 : List I32)
    (hn0 : 0 ≤ n.toInt) (hnMax : n.toInt ≤ 1000)
    (hnWt : n.toInt ≤ wt.length) (hnVal : n.toInt ≤ val.length)
    (hCap0 : 0 ≤ cap.toInt) (hCapMax : cap.toInt ≤ 1000000) (hDpLen : cap.toInt < dp0.length)
    (hWtB : ∀ (j : Nat) (h1 : j < wt.length), j < n.toNat → 0 ≤ wt[j].toInt ∧ wt[j].toInt ≤ cap.toInt)
    (hValB : ∀ (j : Nat) (h2 : j < val.length), j < n.toNat → 0 ≤ val[j].toInt ∧ val[j].toInt ≤ 1000000)
    (extra : Env) (hExtra : onlyWVC extra)
    (i : I32) (dp : List I32)
    (hi0 : 0 ≤ i.toInt) (hi1 : i.toInt ≤ n.toInt)
    (hLen : dp.length = dp0.length)
    (hDP : ∀ (k : Nat) (hk : k < dp.length), k ≤ cap.toNat →
      dp[k].toInt = knapVal wt val i.toNat k)
    (hTail : ∀ (k : Nat) (h1 : k < dp.length) (h2 : k < dp0.length), cap.toNat < k →
      dp[k] = dp0[k]) :
    ∃ (envOut : Env) (dp' : List I32) (cost : Nat),
      ExecStmt
        (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)])
        (.whileLoop (.lt (.var "i") (.var "n"))
          (.seq
            (.seq
              (.seq (.decl .i32 "w" (some (.index "wt" (.var "i")))) (.decl .i32 "v" (some (.index "val" (.var "i")))))
              (.seq (.decl .i32 "c" (some (.var "cap")))
                (.whileLoop (.ge (.var "c") (.var "w"))
                  (.seq
                    (.ite (.gt (.add (.index "dp" (.sub (.var "c") (.var "w"))) (.var "v")) (.index "dp" (.var "c")))
                      (.arrayAssign "dp" (.var "c") (.add (.index "dp" (.sub (.var "c") (.var "w"))) (.var "v")))
                      .skip)
                    (.assign "c" (.sub (.var "c") (.litI32 (BitVec.ofInt 32 (1)))))))))
            (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 (1)))))))
        (.normal envOut)
        cost ∧
      envOut.lookup "dp" = some (.arrI32 dp') ∧
      dp'.length = dp0.length ∧
      (∀ (k : Nat) (hk : k < dp'.length), k ≤ cap.toNat →
        dp'[k].toInt = knapVal wt val n.toNat k) ∧
      (∀ (k : Nat) (h1 : k < dp'.length) (h2 : k < dp0.length), cap.toNat < k →
        dp'[k] = dp0[k]) := by
  have hnNat : n.toInt = (n.toNat : Int) := i32_toInt_eq_toNat n hn0
  have hCapNat : cap.toInt = (cap.toNat : Int) := i32_toInt_eq_toNat cap hCap0
  have hMeas : ∀ (m : Nat) (extra : Env) (i : I32) (dp : List I32),
      onlyWVC extra →
      0 ≤ i.toInt → i.toInt ≤ n.toInt →
      (n.toInt - i.toInt).toNat = m →
      dp.length = dp0.length →
      (∀ (k : Nat) (hk : k < dp.length), k ≤ cap.toNat →
        dp[k].toInt = knapVal wt val i.toNat k) →
      (∀ (k : Nat) (h1 : k < dp.length) (h2 : k < dp0.length), cap.toNat < k →
        dp[k] = dp0[k]) →
      ∃ (envOut : Env) (dp' : List I32) (cost : Nat),
        ExecStmt
          (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)])
          (.whileLoop (.lt (.var "i") (.var "n"))
            (.seq
              (.seq
                (.seq (.decl .i32 "w" (some (.index "wt" (.var "i")))) (.decl .i32 "v" (some (.index "val" (.var "i")))))
                (.seq (.decl .i32 "c" (some (.var "cap")))
                  (.whileLoop (.ge (.var "c") (.var "w"))
                    (.seq
                      (.ite (.gt (.add (.index "dp" (.sub (.var "c") (.var "w"))) (.var "v")) (.index "dp" (.var "c")))
                        (.arrayAssign "dp" (.var "c") (.add (.index "dp" (.sub (.var "c") (.var "w"))) (.var "v")))
                        .skip)
                      (.assign "c" (.sub (.var "c") (.litI32 (BitVec.ofInt 32 (1)))))))))
              (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 (1)))))))
          (.normal envOut)
          cost ∧
        envOut.lookup "dp" = some (.arrI32 dp') ∧
        dp'.length = dp0.length ∧
        (∀ (k : Nat) (hk : k < dp'.length), k ≤ cap.toNat →
          dp'[k].toInt = knapVal wt val n.toNat k) ∧
        (∀ (k : Nat) (h1 : k < dp'.length) (h2 : k < dp0.length), cap.toNat < k →
          dp'[k] = dp0[k]) := by
    intro m
    induction m with
    | zero =>
      intro extra i dp hExtra hi0 hi1 hm hLen hDP hTail
      have hINat : i.toInt = (i.toNat : Int) := i32_toInt_eq_toNat i hi0
      have hiNatEq : i.toNat = n.toNat := by omega
      have hLkI : Env.lookup (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)]) "i" = some (.i32 i) := by
        rw [lookup_append_onlyWVC extra _ hExtra "i" (by decide) (by decide) (by decide)]; simp [Env.lookup]
      have hLkN : Env.lookup (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)]) "n" = some (.i32 n) := by
        rw [lookup_append_onlyWVC extra _ hExtra "n" (by decide) (by decide) (by decide)]; simp [Env.lookup]
      have hLkDp : Env.lookup (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)]) "dp" = some (.arrI32 dp) := by
        rw [lookup_append_onlyWVC extra _ hExtra "dp" (by decide) (by decide) (by decide)]; simp [Env.lookup]
      refine ⟨_, dp, (1 + 1 + 1) + 1, ?_, hLkDp, hLen, ?_, hTail⟩
      · exact ExecStmt.whileFalse
          (hCond := eval_i32_lt_false _ _ _ i n 1 1 (by simp [evalExpr, hLkI]) (by simp [evalExpr, hLkN]) (by omega))
          (hFalse := by simp [Val.isTruthy])
      · intro k hk hkle
        rw [← hiNatEq]
        exact hDP k hk hkle
    | succ m ih =>
      intro extra i dp hExtra hi0 hi1 hm hLen hDP hTail
      have hiLt : i.toInt < n.toInt := by omega
      have hINat : i.toInt = (i.toNat : Int) := i32_toInt_eq_toNat i hi0
      have hiWt : i.toNat < wt.length := by omega
      have hiVal : i.toNat < val.length := by omega
      let w := wt[i.toNat]
      let v := val[i.toNat]
      have hwB : 0 ≤ w.toInt ∧ w.toInt ≤ cap.toInt := hWtB i.toNat hiWt (by omega)
      have hLkI : Env.lookup (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)]) "i" = some (.i32 i) := by
        rw [lookup_append_onlyWVC extra _ hExtra "i" (by decide) (by decide) (by decide)]; simp [Env.lookup]
      have hLkN : Env.lookup (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)]) "n" = some (.i32 n) := by
        rw [lookup_append_onlyWVC extra _ hExtra "n" (by decide) (by decide) (by decide)]; simp [Env.lookup]
      have hLkWt : Env.lookup (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)]) "wt" = some (.arrI32 wt) := by
        rw [lookup_append_onlyWVC extra _ hExtra "wt" (by decide) (by decide) (by decide)]; simp [Env.lookup]
      have hDeclW : ExecStmt
          (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)])
          (.decl .i32 "w" (some (.index "wt" (.var "i"))))
          (.normal (("w", Val.i32 w) :: (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)])))
          (1 + 2 + 1) := by
        exact ExecStmt.declSome
          (hEval := eval_index_i32 _ "wt" (.var "i") wt i 1 hLkWt (by simp [evalExpr, hLkI]) hi0 hiWt)
          (hTy := rfl)
      have hExtraW : onlyWVC (("w", Val.i32 w) :: extra) := fun p hp => by
        simp at hp
        rcases hp with rfl | h'
        · exact Or.inl rfl
        · exact hExtra p h'
      have hLkValW : Env.lookup (("w", Val.i32 w) :: (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)])) "val" = some (.arrI32 val) := by
        change Env.lookup ((("w", Val.i32 w) :: extra) ++ _) "val" = _
        rw [lookup_append_onlyWVC _ _ hExtraW "val" (by decide) (by decide) (by decide)]; simp [Env.lookup]
      have hLkIW : Env.lookup (("w", Val.i32 w) :: (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)])) "i" = some (.i32 i) := by
        change Env.lookup ((("w", Val.i32 w) :: extra) ++ _) "i" = _
        rw [lookup_append_onlyWVC _ _ hExtraW "i" (by decide) (by decide) (by decide)]; simp [Env.lookup]
      have hDeclV : ExecStmt
          (("w", Val.i32 w) :: (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)]))
          (.decl .i32 "v" (some (.index "val" (.var "i"))))
          (.normal (("v", Val.i32 v) :: ("w", Val.i32 w) :: (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)])))
          (1 + 2 + 1) := by
        exact ExecStmt.declSome
          (hEval := eval_index_i32 _ "val" (.var "i") val i 1 hLkValW (by simp [evalExpr, hLkIW]) hi0 hiVal)
          (hTy := rfl)
      have hExtraVW : onlyWVC (("v", Val.i32 v) :: ("w", Val.i32 w) :: extra) := fun p hp => by
        simp at hp; rcases hp with rfl | rfl | h'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact hExtra p h'
      have hLkCapVW : Env.lookup (("v", Val.i32 v) :: ("w", Val.i32 w) :: (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)])) "cap" = some (.i32 cap) := by
        change Env.lookup ((("v", Val.i32 v) :: ("w", Val.i32 w) :: extra) ++ _) "cap" = _
        rw [lookup_append_onlyWVC _ _ hExtraVW "cap" (by decide) (by decide) (by decide)]; simp [Env.lookup]
      have hDeclC : ExecStmt
          (("v", Val.i32 v) :: ("w", Val.i32 w) :: (extra ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)]))
          (.decl .i32 "c" (some (.var "cap")))
          (.normal ([("c", Val.i32 cap), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra ++
            [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp), ("cap", Val.i32 cap)]))
          (1 + 1) := by
        exact ExecStmt.declSome
          (hEval := by simp [evalExpr, hLkCapVW])
          (hTy := rfl)
      obtain ⟨dp1, c', costIn, hExecIn, hLen1, hDP1, hTail1⟩ :=
        inner_loop_exec wt val n cap i w v cInit dp0 extra hExtra hi0 hiLt hnMax hCap0 hCapMax hDpLen hWtB hValB
          hiWt hiVal rfl rfl cap dp (by omega) (by omega) hLen
          (fun k hk _ => hDP k hk (by omega))
          (fun _ _ h1 h2 => by omega)
          hTail
      let extra1 : Env := [("c", Val.i32 c'), ("v", Val.i32 v), ("w", Val.i32 w)] ++ extra
      have hExtra1 : onlyWVC extra1 := fun p hp => by
        simp [extra1] at hp
        rcases hp with rfl | rfl | rfl | h'
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact hExtra p h'
      let i1 : I32 := BitVec.ofInt 32 (i.toInt + 1)
      have hi1_toInt : i1.toInt = i.toInt + 1 := ofInt_toInt_eq (i.toInt + 1) (by omega) (by omega)
      have hi1_0 : 0 ≤ i1.toInt := by omega
      have hi1_nat : i1.toInt = (i1.toNat : Int) := i32_toInt_eq_toNat i1 hi1_0
      have hAddI : i32AddChecked i 1#32 = .ok (.i32 i1) := by
        have hRange : inI32Range (i.toInt + 1) = true := inI32Range_of_bounds _ (by omega) (by omega)
        simp [i32AddChecked, hRange, i1]
      have hLkI1 : Env.lookup (extra1 ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp1), ("cap", Val.i32 cap)]) "i" = some (.i32 i) := by
        rw [lookup_append_onlyWVC extra1 _ hExtra1 "i" (by decide) (by decide) (by decide)]; simp [Env.lookup]
      have hUpdI1 : Env.update (extra1 ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp1), ("cap", Val.i32 cap)]) "i" (.i32 i1)
          = .ok (extra1 ++ [("i", Val.i32 i1), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp1), ("cap", Val.i32 cap)]) := by
        exact update_append_onlyWVC extra1 _ _ hExtra1 "i" (.i32 i1) (by decide) (by decide) (by decide) (by simp [Env.update, Val.type, show (CType.arrI32 == CType.arrI32) = true by rfl, show (CType.i32 == CType.i32) = true by rfl, bind, Except.bind])
      have hStepI : ExecStmt
          (extra1 ++ [("i", Val.i32 i), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp1), ("cap", Val.i32 cap)])
          (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 (1)))))
          (.normal (extra1 ++ [("i", Val.i32 i1), ("c", Val.i32 cInit), ("wt", Val.arrI32 wt), ("val", Val.arrI32 val), ("n", Val.i32 n), ("dp", Val.arrI32 dp1), ("cap", Val.i32 cap)]))
          ((1 + 1 + 1) + 1) := by
        exact ExecStmt.assign (v := .i32 i1)
          (hEval := by simp [evalExpr, hLkI1, evalBinOpAll, bind, Except.bind, hAddI])
          (hUpd := hUpdI1)
      have hDP1' : ∀ (k : Nat) (hk : k < dp1.length), k ≤ cap.toNat →
          dp1[k].toInt = knapVal wt val i1.toNat k := by
        intro k hk hkle
        have : i1.toNat = i.toNat + 1 := by omega
        rw [this]
        exact hDP1 k hk hkle
      obtain ⟨envOut, dp', costRest, hExecRest, hLkOut, hLenOut, hDPOut, hTailOut⟩ :=
        ih extra1 i1 dp1 hExtra1 hi1_0 (by omega) (by omega) hLen1 hDP1' hTail1
      refine ⟨envOut, dp', (1 + 1 + 1) + (((1 + 2 + 1) + (1 + 2 + 1)) + ((1 + 1) + costIn) + (1 + 1 + 1 + 1)) + costRest + 1, ?_, hLkOut, hLenOut, hDPOut, hTailOut⟩
      exact ExecStmt.whileTrueNormal
        (hCond := eval_i32_lt_true _ _ _ i n 1 1 (by simp [evalExpr, hLkI]) (by simp [evalExpr, hLkN]) hiLt)
        (hTrue := by simp [Val.isTruthy])
        (hBody := ExecStmt.seqNormal (ExecStmt.seqNormal (ExecStmt.seqNormal hDeclW hDeclV) (ExecStmt.seqNormal hDeclC hExecIn)) hStepI)
        (hRest := hExecRest)
  exact hMeas (n.toInt - i.toInt).toNat extra i dp hExtra hi0 hi1 rfl hLen hDP hTail

end C2Prop.Proof

open C2Prop C2Prop.Proof in
theorem verified : C2Prop.Generated.obligation := by
  intro wt val n dp cap hPre
  rcases hPre with ⟨hn0, hnMax, hnWt, hnVal, hCap0, hCapMax, hDpLen, hWtB, hValB⟩
  have hCapNat : cap.toInt = (cap.toNat : Int) := i32_toInt_eq_toNat cap hCap0
  have hDeclC : ExecStmt
      [("wt", .arrI32 wt), ("val", .arrI32 val), ("n", .i32 n), ("dp", .arrI32 dp), ("cap", .i32 cap)]
      (.decl .i32 "c" (some (.litI32 (BitVec.ofInt 32 (0)))))
      (.normal [("c", .i32 0#32), ("wt", .arrI32 wt), ("val", .arrI32 val), ("n", .i32 n), ("dp", .arrI32 dp), ("cap", .i32 cap)])
      (1 + 1) := by
    exact ExecStmt.declSome (hEval := by simp [evalExpr]) (hTy := rfl)
  obtain ⟨dp1, c1, costInit, hInit, hLen1, hZero1, hTail1⟩ :=
    init_loop_exec wt val n cap dp hCap0 hCapMax hDpLen 0#32 dp
      (by decide) (by change (0 : Int) ≤ _; omega) rfl (fun k _ h => by simp at h) (fun _ _ _ _ => rfl)
  have hDeclI : ExecStmt
      [("c", .i32 c1), ("wt", .arrI32 wt), ("val", .arrI32 val), ("n", .i32 n), ("dp", .arrI32 dp1), ("cap", .i32 cap)]
      (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 (0)))))
      (.normal [("i", .i32 0#32), ("c", .i32 c1), ("wt", .arrI32 wt), ("val", .arrI32 val), ("n", .i32 n), ("dp", .arrI32 dp1), ("cap", .i32 cap)])
      (1 + 1) := by
    exact ExecStmt.declSome (hEval := by simp [evalExpr]) (hTy := rfl)
  obtain ⟨envOut, dp', costOuter, hOuter, hLkDp, hLenOut, hDPOut, hTailOut⟩ :=
    outer_loop_exec wt val n cap c1 dp hn0 hnMax hnWt hnVal hCap0 hCapMax hDpLen hWtB hValB
      [] (fun _ h => by simp at h) 0#32 dp1 (by decide) (by change (0 : Int) ≤ _; omega) hLen1
      (fun k hk _ => by simp [knapVal]; exact hZero1 k hk (by omega))
      hTail1
  refine ⟨envOut, ((1 + 1) + costInit) + ((1 + 1) + costOuter), ?_, dp', hLkDp, hLenOut, hDPOut, hTailOut⟩
  exact ExecVoid.normalEnd rfl rfl (ExecStmt.seqNormal (ExecStmt.seqNormal hDeclC hInit) (ExecStmt.seqNormal hDeclI hOuter))


