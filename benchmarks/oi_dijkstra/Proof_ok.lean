import C2Prop
import Spec
import Generated

namespace C2Prop.Proof

open C2Prop

private theorem i32_toInt_eq_toNat (x : I32) (h : 0 ≤ x.toInt) : x.toInt = (x.toNat : Int) := by
  have h1 : x.toInt = if (x.toNat : Int) < 2 ^ 31 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  by_cases hlt : (x.toNat : Int) < 2 ^ 31
  · rw [h1, if_pos hlt]
  · rw [h1, if_neg hlt] at h; omega

private theorem ofInt_toInt_eq (z : Int) (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    (BitVec.ofInt 32 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  have hb : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem i32_add_ok (a b : I32)
    (hlo : -2147483648 ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt ≤ 2147483647) :
    i32AddChecked a b = .ok (.i32 (BitVec.ofInt 32 (a.toInt + b.toInt))) := by
  simp [i32AddChecked, inI32Range, I32_MIN, I32_MAX, hlo, hhi]

private theorem i32_mul_ok (a b : I32)
    (hlo : -2147483648 ≤ a.toInt * b.toInt) (hhi : a.toInt * b.toInt ≤ 2147483647) :
    i32MulChecked a b = .ok (.i32 (BitVec.ofInt 32 (a.toInt * b.toInt))) := by
  simp [i32MulChecked, inI32Range, I32_MIN, I32_MAX, hlo, hhi]

private theorem i32_neg_one_eval (env : Env) :
    evalExpr env (.neg (.litI32 (BitVec.ofInt 32 1))) = .ok (.i32 (BitVec.ofInt 32 (-1)), 2) := by
  simp [evalExpr, i32NegChecked, inI32Range, I32_MIN, I32_MAX, show (BitVec.ofInt 32 1).toInt = 1 by decide]
  rfl

private theorem eval_i32_lt_true (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1)) (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (hlt : a.toInt < b.toInt) :
    evalExpr env (.lt e1 e2) = .ok (boolToI32 true, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, hlt, bind, Except.bind]

private theorem eval_i32_lt_false (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1)) (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (hge : ¬ a.toInt < b.toInt) :
    evalExpr env (.lt e1 e2) = .ok (boolToI32 false, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, hge, bind, Except.bind]

private theorem eval_i32_ge_true (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1)) (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (hge : b.toInt ≤ a.toInt) :
    evalExpr env (.ge e1 e2) = .ok (boolToI32 true, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, hge, bind, Except.bind]

private theorem eval_i32_ge_false (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1)) (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (hlt : ¬ b.toInt ≤ a.toInt) :
    evalExpr env (.ge e1 e2) = .ok (boolToI32 false, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, hlt, bind, Except.bind]

private theorem eval_i32_eq_true (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1)) (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (heq : a.toInt = b.toInt) :
    evalExpr env (.eq e1 e2) = .ok (boolToI32 true, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, heq, bind, Except.bind]

private theorem eval_i32_eq_false (env : Env) (e1 e2 : CExpr) (a b : I32) (c1 c2 : Nat)
    (h1 : evalExpr env e1 = .ok (.i32 a, c1)) (h2 : evalExpr env e2 = .ok (.i32 b, c2))
    (hne : a.toInt ≠ b.toInt) :
    evalExpr env (.eq e1 e2) = .ok (boolToI32 false, c1 + c2 + 1) := by
  simp [evalExpr, h1, h2, evalCmpOpAll, bind, Except.bind]; simp [boolToI32, hne]


private theorem isTruthy_bool_true : Val.isTruthy (boolToI32 true) = true := by decide
private theorem isTruthy_bool_false : Val.isTruthy (boolToI32 false) = false := by decide

private theorem eval_land_true {env : Env} {l r : CExpr} {cl cr : Nat}
    (hl : evalExpr env l = .ok (boolToI32 true, cl))
    (hr : evalExpr env r = .ok (boolToI32 true, cr)) :
    evalExpr env (.land l r) = .ok (boolToI32 true, cl + cr + 1) := by
  simp [evalExpr, hl, hr, isTruthy_bool_true, bind, Except.bind]

private theorem eval_land_false_r {env : Env} {l r : CExpr} {cl cr : Nat}
    (hl : evalExpr env l = .ok (boolToI32 true, cl))
    (hr : evalExpr env r = .ok (boolToI32 false, cr)) :
    evalExpr env (.land l r) = .ok (boolToI32 false, cl + cr + 1) := by
  simp [evalExpr, hl, hr, isTruthy_bool_true, isTruthy_bool_false, bind, Except.bind]

private theorem eval_land_false_l {env : Env} {l r : CExpr} {cl : Nat}
    (hl : evalExpr env l = .ok (boolToI32 false, cl)) :
    evalExpr env (.land l r) = .ok (boolToI32 false, cl + 1) := by
  simp [evalExpr, hl, isTruthy_bool_false, bind, Except.bind]

private theorem eval_lor_true_l {env : Env} {l r : CExpr} {cl : Nat}
    (hl : evalExpr env l = .ok (boolToI32 true, cl)) :
    evalExpr env (.lor l r) = .ok (boolToI32 true, cl + 1) := by
  simp [evalExpr, hl, isTruthy_bool_true, bind, Except.bind]

private theorem eval_lor_true_r {env : Env} {l r : CExpr} {cl cr : Nat}
    (hl : evalExpr env l = .ok (boolToI32 false, cl))
    (hr : evalExpr env r = .ok (boolToI32 true, cr)) :
    evalExpr env (.lor l r) = .ok (boolToI32 true, cl + cr + 1) := by
  simp [evalExpr, hl, hr, isTruthy_bool_true, isTruthy_bool_false, bind, Except.bind]

private theorem eval_lor_false {env : Env} {l r : CExpr} {cl cr : Nat}
    (hl : evalExpr env l = .ok (boolToI32 false, cl))
    (hr : evalExpr env r = .ok (boolToI32 false, cr)) :
    evalExpr env (.lor l r) = .ok (boolToI32 false, cl + cr + 1) := by
  simp [evalExpr, hl, hr, isTruthy_bool_false, bind, Except.bind]

private def isLocal (s : String) : Prop :=
  s = "u" ∨ s = "i" ∨ s = "v" ∨ s = "alt"

private def isLocalOrIter (s : String) : Prop :=
  s = "iter" ∨ isLocal s

private theorem lookup_append_pred {e1 e2 : Env} {P : String → Prop}
    (he1 : ∀ p ∈ e1, P p.1) {k : String} (hk : ¬ P k) :
    Env.lookup (e1 ++ e2) k = Env.lookup e2 k := by
  induction e1 with
  | nil => rfl
  | cons p ps ih =>
    have hne : (p.1 == k) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact hk (heq ▸ he1 p List.mem_cons_self)
    change (if p.1 == k then some p.2 else Env.lookup (ps ++ e2) k) = Env.lookup e2 k
    rw [hne, if_neg Bool.false_ne_true]
    exact ih (fun q hq => he1 q (List.mem_cons_of_mem _ hq))

private theorem update_append_pred {e1 e2 e2' : Env} {P : String → Prop}
    (he1 : ∀ p ∈ e1, P p.1) {k : String} (hk : ¬ P k) (v : Val)
    (hUpd : Env.update e2 k v = .ok e2') :
    Env.update (e1 ++ e2) k v = .ok (e1 ++ e2') := by
  induction e1 with
  | nil => exact hUpd
  | cons p ps ih =>
    rcases p with ⟨pk, pv⟩
    have hne : (pk == k) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact hk (heq ▸ he1 (pk, pv) List.mem_cons_self)
    have ih' := ih (fun q hq => he1 q (List.mem_cons_of_mem _ hq))
    change (if pk == k then _ else (Env.update (ps ++ e2) k v).bind fun rest' => .ok ((pk, pv) :: rest')) = _
    rw [hne, if_neg Bool.false_ne_true, ih']; rfl

/-- Count of indices `k < m` with `vis[k].toInt = 1`. -/
private def visCount (vis : List I32) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    visCount vis k + (if h : k < vis.length then (if vis[k].toInt = 1 then 1 else 0) else 0)

private theorem visCount_le (vis : List I32) : ∀ m : Nat, visCount vis m ≤ m
  | 0 => Nat.le_refl 0
  | k + 1 => by
    simp only [visCount]
    have := visCount_le vis k
    split
    · split <;> omega
    · omega

private theorem visCount_eq_zero_of_all_zero (vis : List I32) :
    ∀ m : Nat, (∀ (k : Nat) (hk : k < vis.length), k < m → vis[k].toInt = 0) → visCount vis m = 0
  | 0, _ => rfl
  | k + 1, h => by
    simp only [visCount]
    have ih := visCount_eq_zero_of_all_zero vis k (fun j hj hjm => h j hj (by omega))
    rw [ih]
    split
    · rename_i hk
      have := h k hk (by omega)
      simp [this]
    · rfl

private theorem visCount_eq_all_one (vis : List I32) :
    ∀ m : Nat, m ≤ vis.length → visCount vis m = m →
      ∀ (k : Nat) (hk : k < vis.length), k < m → vis[k].toInt = 1
  | 0, _, _, _, _, hk => by omega
  | m + 1, hmLen, hCnt, k, hkLen, hkLt => by
    simp only [visCount] at hCnt
    have hle := visCount_le vis m
    have hmLt : m < vis.length := by omega
    rw [dif_pos hmLt] at hCnt
    have hLast : vis[m].toInt = 1 := by
      split at hCnt <;> omega
    have hPrev : visCount vis m = m := by
      rw [if_pos hLast] at hCnt; omega
    by_cases hkm : k = m
    · subst hkm; exact hLast
    · exact visCount_eq_all_one vis m (by omega) hPrev k hkLen (by omega)

private theorem visCount_set_eq_of_le (vis : List I32) (u : Nat) :
    ∀ r : Nat, r ≤ u → visCount (vis.set u 1#32) r = visCount vis r
  | 0, _ => rfl
  | t + 1, htr => by
    simp only [visCount, visCount_set_eq_of_le vis u t (by omega)]
    by_cases ht : t < vis.length
    · rw [dif_pos (by simpa using ht), dif_pos ht, List.getElem_set_ne (by omega) _]
    · rw [dif_neg (by simpa using ht), dif_neg ht]

private theorem visCount_set_one (vis : List I32) (u : Nat) (hu : u < vis.length)
    (hZero : vis[u].toInt = 0) :
    ∀ m : Nat, u < m → visCount (vis.set u 1#32) m = visCount vis m + 1
  | 0, h => by omega
  | k + 1, h => by
    simp only [visCount]
    by_cases huk : u = k
    · subst huk
      rw [visCount_set_eq_of_le vis u u (Nat.le_refl u)]
      rw [dif_pos (by rw [List.length_set]; exact hu), dif_pos hu, List.getElem_set_self]
      have h1 : (1#32 : I32).toInt = 1 := by decide
      rw [if_pos h1, if_neg (by omega)]
    · rw [visCount_set_one vis u hu hZero k (by omega)]
      by_cases hk : k < vis.length
      · rw [dif_pos (by simpa using hk), dif_pos hk, List.getElem_set_ne (by omega) _]; omega
      · rw [dif_neg (by simpa using hk), dif_neg hk]

/-- Invariant for the init loop `for (i = 0; i < n; i++) { dist[i] = inf; vis[i] = 0; }`. -/
private theorem init_loop_exec
    (w : List I32) (n src inf : I32) (lenDist lenVis : Nat)
    (hn1 : 1 ≤ n.toInt) (hnMax : n.toInt ≤ 1000)
    (hDistLen : n.toInt ≤ lenDist) (hVisLen : n.toInt ≤ lenVis) :
    ∀ (dist vis : List I32) (i : I32),
      0 ≤ i.toInt → i.toInt ≤ n.toInt →
      dist.length = lenDist → vis.length = lenVis →
      (∀ (k : Nat) (hk : k < dist.length), k < i.toNat → dist[k].toInt = inf.toInt) →
      (∀ (k : Nat) (hk : k < vis.length), k < i.toNat → vis[k].toInt = 0) →
      ∃ (dist' vis' : List I32) (i' : I32) (cost : Nat),
        ExecStmt
          [("i", .i32 i), ("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis),
           ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
          (.whileLoop (.lt (.var "i") (.var "n"))
            (.seq (.seq (.arrayAssign "dist" (.var "i") (.var "inf"))
                        (.arrayAssign "vis" (.var "i") (.litI32 (BitVec.ofInt 32 0))))
                  (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
          (.normal [("i", .i32 i'), ("w", .arrI32 w), ("dist", .arrI32 dist'), ("vis", .arrI32 vis'),
                    ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
          cost ∧
        dist'.length = lenDist ∧ vis'.length = lenVis ∧
        dist'.drop n.toNat = dist.drop n.toNat ∧ vis'.drop n.toNat = vis.drop n.toNat ∧
        (∀ (k : Nat) (hk : k < dist'.length), k < n.toNat → dist'[k].toInt = inf.toInt) ∧
        (∀ (k : Nat) (hk : k < vis'.length), k < n.toNat → vis'[k].toInt = 0) := by
  have hnNat : n.toInt = (n.toNat : Int) := i32_toInt_eq_toNat n (by omega)
  intro dist vis i hi0 hiN hDL hVL hD hV
  have hMeas : ∀ m : Nat, ∀ (dist vis : List I32) (i : I32),
      0 ≤ i.toInt → i.toInt ≤ n.toInt → (n.toInt - i.toInt).toNat = m →
      dist.length = lenDist → vis.length = lenVis →
      (∀ (k : Nat) (hk : k < dist.length), k < i.toNat → dist[k].toInt = inf.toInt) →
      (∀ (k : Nat) (hk : k < vis.length), k < i.toNat → vis[k].toInt = 0) →
      ∃ (dist' vis' : List I32) (i' : I32) (cost : Nat),
        ExecStmt
          [("i", .i32 i), ("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis),
           ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
          (.whileLoop (.lt (.var "i") (.var "n"))
            (.seq (.seq (.arrayAssign "dist" (.var "i") (.var "inf"))
                        (.arrayAssign "vis" (.var "i") (.litI32 (BitVec.ofInt 32 0))))
                  (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
          (.normal [("i", .i32 i'), ("w", .arrI32 w), ("dist", .arrI32 dist'), ("vis", .arrI32 vis'),
                    ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
          cost ∧
        dist'.length = lenDist ∧ vis'.length = lenVis ∧
        dist'.drop n.toNat = dist.drop n.toNat ∧ vis'.drop n.toNat = vis.drop n.toNat ∧
        (∀ (k : Nat) (hk : k < dist'.length), k < n.toNat → dist'[k].toInt = inf.toInt) ∧
        (∀ (k : Nat) (hk : k < vis'.length), k < n.toNat → vis'[k].toInt = 0) := by
    intro m
    induction m with
    | zero =>
      intro dist vis i hi0 hiN hm hDL hVL hD hV
      have hNatEq : i.toNat = n.toNat := by have := i32_toInt_eq_toNat i hi0; omega
      exact ⟨dist, vis, i, _, ExecStmt.whileFalse
        (hCond := eval_i32_lt_false _ _ _ i n 1 1 (by simp [evalExpr, Env.lookup]) (by simp [evalExpr, Env.lookup]) (by omega))
        (hFalse := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]),
        hDL, hVL, rfl, rfl, fun k hk hkn => hD k hk (by omega), fun k hk hkn => hV k hk (by omega)⟩
    | succ m ih =>
      intro dist vis i hi0 hiN hm hDL hVL hD hV
      have hiNat : i.toInt = (i.toNat : Int) := i32_toInt_eq_toNat i hi0
      have hlt : i.toInt < n.toInt := by omega
      have hiDL : i.toNat < dist.length := by omega
      have hiVL : i.toNat < vis.length := by omega
      let dist1 := dist.set i.toNat inf
      let vis1 := vis.set i.toNat 0#32
      let i1 : I32 := BitVec.ofInt 32 (i.toInt + 1)
      have hi1_toInt : i1.toInt = i.toInt + 1 := ofInt_toInt_eq _ (by omega) (by omega)
      have hi1_nat : i1.toInt = (i1.toNat : Int) := i32_toInt_eq_toNat i1 (by omega)
      have hAdd : i32AddChecked i 1#32 = .ok (.i32 i1) := by
        have h1 : (1#32 : I32).toInt = 1 := by decide
        simpa [i1, h1] using i32_add_ok i 1#32 (by omega) (by omega)
      have hSetD : arraySetChecked (.arrI32 dist) (.i32 i) (.i32 inf) = .ok (.arrI32 dist1) := by
        have hEq : i.toInt.toNat = i.toNat := by omega
        simp [arraySetChecked, hi0, hEq, hiDL, dist1]
      have hSetV : arraySetChecked (.arrI32 vis) (.i32 i) (.i32 0#32) = .ok (.arrI32 vis1) := by
        have hEq : i.toInt.toNat = i.toNat := by omega
        simp [arraySetChecked, hi0, hEq, hiVL, vis1]
      have hA1 : ExecStmt
          [("i", .i32 i), ("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis),
           ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
          (.arrayAssign "dist" (.var "i") (.var "inf"))
          (.normal [("i", .i32 i), ("w", .arrI32 w), ("dist", .arrI32 dist1), ("vis", .arrI32 vis),
                    ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
          (1 + 1 + 2) :=
        ExecStmt.arrayAssign (idx := .var "i") (ci := 1) (cr := 1)
          (hLookup := by simp [Env.lookup]) (hIdx := by simp [evalExpr, Env.lookup])
          (hRhs := by simp [evalExpr, Env.lookup]) (hSet := hSetD)
          (hUpd := by simp [Env.update, Val.type, bind, Except.bind, show (CType.arrI32 == CType.arrI32) = true by rfl])
      have hA2 : ExecStmt
          [("i", .i32 i), ("w", .arrI32 w), ("dist", .arrI32 dist1), ("vis", .arrI32 vis),
           ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
          (.arrayAssign "vis" (.var "i") (.litI32 (BitVec.ofInt 32 0)))
          (.normal [("i", .i32 i), ("w", .arrI32 w), ("dist", .arrI32 dist1), ("vis", .arrI32 vis1),
                    ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
          (1 + 1 + 2) :=
        ExecStmt.arrayAssign (idx := .var "i") (ci := 1) (cr := 1)
          (hLookup := by simp [Env.lookup]) (hIdx := by simp [evalExpr, Env.lookup])
          (hRhs := by simp [evalExpr]) (hSet := hSetV)
          (hUpd := by simp [Env.update, Val.type, bind, Except.bind, show (CType.arrI32 == CType.arrI32) = true by rfl])
      have hStep : ExecStmt
          [("i", .i32 i), ("w", .arrI32 w), ("dist", .arrI32 dist1), ("vis", .arrI32 vis1),
           ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
          (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))
          (.normal [("i", .i32 i1), ("w", .arrI32 w), ("dist", .arrI32 dist1), ("vis", .arrI32 vis1),
                    ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
          (1 + 1 + 1 + 1) :=
        ExecStmt.assign (v := .i32 i1)
          (hEval := by simp [evalExpr, Env.lookup, evalBinOpAll, bind, Except.bind, hAdd])
          (hUpd := by simp [Env.update, Val.type, bind, Except.bind, show (CType.i32 == CType.i32) = true by rfl])
      have hD1 : ∀ (k : Nat) (hk : k < dist1.length), k < i1.toNat → dist1[k].toInt = inf.toInt := by
        intro k hk hki
        by_cases hkeq : i.toNat = k
        · subst hkeq; simp [dist1, List.getElem_set_self]
        · have hk' : k < dist.length := by simpa [dist1] using hk
          rw [show dist1[k] = dist[k] from List.getElem_set_ne (by omega) _]
          exact hD k hk' (by omega)
      have hV1 : ∀ (k : Nat) (hk : k < vis1.length), k < i1.toNat → vis1[k].toInt = 0 := by
        intro k hk hki
        by_cases hkeq : i.toNat = k
        · subst hkeq; simp [vis1, List.getElem_set_self]
        · have hk' : k < vis.length := by simpa [vis1] using hk
          rw [show vis1[k] = vis[k] from List.getElem_set_ne (by omega) _]
          exact hV k hk' (by omega)
      obtain ⟨dist', vis', i', cost', hRest, hDL', hVL', hDT, hVT, hD', hV'⟩ :=
        ih dist1 vis1 i1 (by omega) (by omega) (by omega) (by simp [dist1, hDL]) (by simp [vis1, hVL]) hD1 hV1
      exact ⟨dist', vis', i', _, ExecStmt.whileTrueNormal
        (hCond := eval_i32_lt_true _ _ _ i n 1 1 (by simp [evalExpr, Env.lookup]) (by simp [evalExpr, Env.lookup]) hlt)
        (hTrue := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false])
        (hBody := ExecStmt.seqNormal (ExecStmt.seqNormal hA1 hA2) hStep)
        (hRest := hRest),
        hDL', hVL', hDT.trans (List.drop_set_of_lt (by omega)),
        hVT.trans (List.drop_set_of_lt (by omega)), hD', hV'⟩
  exact hMeas (n.toInt - i.toInt).toNat dist vis i hi0 hiN rfl hDL hVL hD hV

/-- Inner loop selecting unvisited vertex `u` with minimum `dist[u]`.
    Environment shape: `[("i", i), ("u", u)] ++ mid ++ [("iter", iter), ...]`. -/
private theorem select_u_loop_exec
    (w dist vis : List I32) (n src inf iter : I32) (mid : Env) (i0Init : I32)
    (hMid : ∀ p ∈ mid, isLocal p.1)
    (hn1 : 1 ≤ n.toInt) (hnMax : n.toInt ≤ 1000)
    (hDistLen : n.toInt ≤ dist.length) (hVisLen : n.toInt ≤ vis.length) :
    ∀ (u i : I32),
      0 ≤ i.toInt → i.toInt ≤ n.toInt →
      (u.toInt = -1 ∨ (0 ≤ u.toInt ∧ u.toInt < i.toInt ∧
        (∀ h : u.toNat < vis.length, vis[u.toNat].toInt = 0) ∧
        (∀ (k : Nat) (hkv : k < vis.length) (hkd : k < dist.length) (hud : u.toNat < dist.length),
          k < i.toNat → vis[k].toInt = 0 → dist[u.toNat].toInt ≤ dist[k].toInt))) →
      (u.toInt = -1 → ∀ (k : Nat) (hkv : k < vis.length), k < i.toNat → vis[k].toInt ≠ 0) →
      ∃ (u' i' : I32) (cost : Nat),
        ExecStmt
          ([("i", .i32 i), ("u", .i32 u)] ++ mid ++
           [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
            ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
          (.whileLoop (.lt (.var "i") (.var "n"))
            (.seq (.ite (.land (.eq (.index "vis" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                               (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                                     (.lt (.index "dist" (.var "i")) (.index "dist" (.var "u")))))
                        (.assign "u" (.var "i"))
                        .skip)
                  (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
          (.normal ([("i", .i32 i'), ("u", .i32 u')] ++ mid ++
                    [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                     ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
          cost ∧
        (u'.toInt = -1 ∨ (0 ≤ u'.toInt ∧ u'.toInt < n.toInt ∧
          (∀ h : u'.toNat < vis.length, vis[u'.toNat].toInt = 0) ∧
          (∀ (k : Nat) (hkv : k < vis.length) (hkd : k < dist.length) (hud : u'.toNat < dist.length),
            k < n.toNat → vis[k].toInt = 0 → dist[u'.toNat].toInt ≤ dist[k].toInt))) ∧
        (u'.toInt = -1 → ∀ (k : Nat) (hkv : k < vis.length), k < n.toNat → vis[k].toInt ≠ 0) := by
  have hnNat : n.toInt = (n.toNat : Int) := i32_toInt_eq_toNat n (by omega)
  have hPre : ∀ (u i : I32), ∀ p ∈ ([("i", .i32 i), ("u", .i32 u)] ++ mid ++ [("iter", .i32 iter), ("i", .i32 i0Init)]), isLocalOrIter p.1 := by
    intro u i p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · simp at hp; rcases hp with h | h <;> simp [isLocalOrIter, isLocal, h]
      · right; exact hMid p hp
    · simp at hp; rcases hp with h | h <;> simp [isLocalOrIter, isLocal, h]
  intro u i hi0 hiN hU hNeg
  have hMeas : ∀ m : Nat, ∀ (u i : I32),
      0 ≤ i.toInt → i.toInt ≤ n.toInt → (n.toInt - i.toInt).toNat = m →
      (u.toInt = -1 ∨ (0 ≤ u.toInt ∧ u.toInt < i.toInt ∧
        (∀ h : u.toNat < vis.length, vis[u.toNat].toInt = 0) ∧
        (∀ (k : Nat) (hkv : k < vis.length) (hkd : k < dist.length) (hud : u.toNat < dist.length),
          k < i.toNat → vis[k].toInt = 0 → dist[u.toNat].toInt ≤ dist[k].toInt))) →
      (u.toInt = -1 → ∀ (k : Nat) (hkv : k < vis.length), k < i.toNat → vis[k].toInt ≠ 0) →
      ∃ (u' i' : I32) (cost : Nat),
        ExecStmt
          ([("i", .i32 i), ("u", .i32 u)] ++ mid ++
           [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
            ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
          (.whileLoop (.lt (.var "i") (.var "n"))
            (.seq (.ite (.land (.eq (.index "vis" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                               (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                                     (.lt (.index "dist" (.var "i")) (.index "dist" (.var "u")))))
                        (.assign "u" (.var "i"))
                        .skip)
                  (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))
          (.normal ([("i", .i32 i'), ("u", .i32 u')] ++ mid ++
                    [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                     ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
          cost ∧
        (u'.toInt = -1 ∨ (0 ≤ u'.toInt ∧ u'.toInt < n.toInt ∧
          (∀ h : u'.toNat < vis.length, vis[u'.toNat].toInt = 0) ∧
          (∀ (k : Nat) (hkv : k < vis.length) (hkd : k < dist.length) (hud : u'.toNat < dist.length),
            k < n.toNat → vis[k].toInt = 0 → dist[u'.toNat].toInt ≤ dist[k].toInt))) ∧
        (u'.toInt = -1 → ∀ (k : Nat) (hkv : k < vis.length), k < n.toNat → vis[k].toInt ≠ 0) := by
    intro m
    induction m with
    | zero =>
      intro u i hi0 hiN hm hU hNeg
      have hNatEq : i.toNat = n.toNat := by have := i32_toInt_eq_toNat i hi0; omega
      let envCur := [("i", .i32 i), ("u", .i32 u)] ++ mid ++
        [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
         ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      have hLkN : Env.lookup envCur "n" = some (.i32 n) := by
        have hLk := lookup_append_pred (e2 := [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) (k := "n") (hPre u i) (by simp [isLocalOrIter, isLocal])
        have hEqEnv : envCur = ([("i", .i32 i), ("u", .i32 u)] ++ mid ++ [("iter", .i32 iter), ("i", .i32 i0Init)]) ++ [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] := by dsimp [envCur]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hEqEnv, hLk]; simp [Env.lookup]
      refine ⟨u, i, _, ExecStmt.whileFalse
        (hCond := eval_i32_lt_false envCur _ _ i n 1 1 (by simp [evalExpr, envCur, Env.lookup]) (by simp [evalExpr, hLkN]) (by omega))
        (hFalse := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]), ?_, ?_⟩
      · rcases hU with h | ⟨h0, hlt, hv, hm'⟩
        · left; exact h
        · right; exact ⟨h0, by omega, hv, fun k hkv hkd hud hkn hvk => hm' k hkv hkd hud (by omega) hvk⟩
      · intro h k hkv hkn; exact hNeg h k hkv (by omega)
    | succ m ih =>
      intro u i hi0 hiN hm hU hNeg
      have hiNat : i.toInt = (i.toNat : Int) := i32_toInt_eq_toNat i hi0
      have hlt : i.toInt < n.toInt := by omega
      have hiVL : i.toNat < vis.length := by omega
      have hiDL : i.toNat < dist.length := by omega
      let envCur := [("i", .i32 i), ("u", .i32 u)] ++ mid ++
        [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
         ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      have hLkN : Env.lookup envCur "n" = some (.i32 n) := by
        have hLk := lookup_append_pred (e2 := [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) (k := "n") (hPre u i) (by simp [isLocalOrIter, isLocal])
        have hEqEnv : envCur = ([("i", .i32 i), ("u", .i32 u)] ++ mid ++ [("iter", .i32 iter), ("i", .i32 i0Init)]) ++ [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] := by dsimp [envCur]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hEqEnv, hLk]; simp [Env.lookup]
      have hLkVis : Env.lookup envCur "vis" = some (.arrI32 vis) := by
        have hLk := lookup_append_pred (e2 := [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) (k := "vis") (hPre u i) (by simp [isLocalOrIter, isLocal])
        have hEqEnv : envCur = ([("i", .i32 i), ("u", .i32 u)] ++ mid ++ [("iter", .i32 iter), ("i", .i32 i0Init)]) ++ [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] := by dsimp [envCur]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hEqEnv, hLk]; simp [Env.lookup]
      have hLkDist : Env.lookup envCur "dist" = some (.arrI32 dist) := by
        have hLk := lookup_append_pred (e2 := [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) (k := "dist") (hPre u i) (by simp [isLocalOrIter, isLocal])
        have hEqEnv : envCur = ([("i", .i32 i), ("u", .i32 u)] ++ mid ++ [("iter", .i32 iter), ("i", .i32 i0Init)]) ++ [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] := by dsimp [envCur]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hEqEnv, hLk]; simp [Env.lookup]
      have hLkI : Env.lookup envCur "i" = some (.i32 i) := by simp [envCur, Env.lookup]
      have hLkU : Env.lookup envCur "u" = some (.i32 u) := by simp [envCur, Env.lookup]
      have hGetVis : arrayGetChecked (.arrI32 vis) (.i32 i) = .ok (.i32 vis[i.toNat]) := by
        have hEq : i.toInt.toNat = i.toNat := by omega
        simp [arrayGetChecked, hi0, hEq, hiVL]
      have hEvalVisI : evalExpr envCur (.index "vis" (.var "i")) = .ok (.i32 vis[i.toNat], 1 + 2) := by
        simp [evalExpr, hLkVis, hLkI, hGetVis, bind, Except.bind]
      have hGetDistI : arrayGetChecked (.arrI32 dist) (.i32 i) = .ok (.i32 dist[i.toNat]) := by
        have hEq : i.toInt.toNat = i.toNat := by omega
        simp [arrayGetChecked, hi0, hEq, hiDL]
      have hEvalDistI : evalExpr envCur (.index "dist" (.var "i")) = .ok (.i32 dist[i.toNat], 1 + 2) := by
        simp [evalExpr, hLkDist, hLkI, hGetDistI, bind, Except.bind]
      let i1 : I32 := BitVec.ofInt 32 (i.toInt + 1)
      have hi1_toInt : i1.toInt = i.toInt + 1 := ofInt_toInt_eq _ (by omega) (by omega)
      have hi1_nat : i1.toInt = (i1.toNat : Int) := i32_toInt_eq_toNat i1 (by omega)
      have hAddI : i32AddChecked i 1#32 = .ok (.i32 i1) := by
        have h1 : (1#32 : I32).toInt = 1 := by decide
        simpa [i1, h1] using i32_add_ok i 1#32 (by omega) (by omega)
      have mkStep : ∀ (u1 : I32),
          ExecStmt
            ([("i", .i32 i), ("u", .i32 u1)] ++ mid ++
             [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
              ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
            (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))
            (.normal ([("i", .i32 i1), ("u", .i32 u1)] ++ mid ++
                      [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                       ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
            (1 + 1 + 1 + 1) := fun u1 =>
        ExecStmt.assign (v := .i32 i1)
          (hEval := by simp [evalExpr, Env.lookup, evalBinOpAll, bind, Except.bind, hAddI])
          (hUpd := by simp [Env.update, Val.type, bind, Except.bind, show (CType.i32 == CType.i32) = true by rfl])
      by_cases hVis0 : vis[i.toNat].toInt = 0
      · have hEqVisT := eval_i32_eq_true envCur _ (.litI32 (BitVec.ofInt 32 0)) vis[i.toNat] (BitVec.ofInt 32 0) (1 + 2) 1 hEvalVisI (by simp [evalExpr]) (by simpa using hVis0)
        by_cases hUm1 : u.toInt = -1
        · have hEqUT := eval_i32_eq_true envCur (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))) u (BitVec.ofInt 32 (-1)) 1 2
            (by simp [evalExpr, hLkU]) (i32_neg_one_eval envCur) (by rw [show (BitVec.ofInt 32 (-1)).toInt = -1 by decide]; exact hUm1)
          have hCondT : ∃ c, evalExpr envCur
              (.land (.eq (.index "vis" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                     (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                           (.lt (.index "dist" (.var "i")) (.index "dist" (.var "u"))))) =
              .ok (boolToI32 true, c) := ⟨_, eval_land_true hEqVisT (eval_lor_true_l hEqUT)⟩
          obtain ⟨cCond, hCondT⟩ := hCondT
          have hAsgnU : ExecStmt envCur (.assign "u" (.var "i"))
              (.normal ([("i", .i32 i), ("u", .i32 i)] ++ mid ++
                        [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                         ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
              (1 + 1) :=
            ExecStmt.assign (v := .i32 i) (hEval := by simp [evalExpr, hLkI])
              (hUpd := by simp [envCur, Env.update, Val.type, Except.bind]; rfl)
          have hIte := ExecStmt.iteTrue (f := .skip) hCondT (by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]) hAsgnU
          have hU1 : i.toInt = -1 ∨ (0 ≤ i.toInt ∧ i.toInt < i1.toInt ∧
              (∀ h : i.toNat < vis.length, vis[i.toNat].toInt = 0) ∧
              (∀ (k : Nat) (hkv : k < vis.length) (hkd : k < dist.length) (hud : i.toNat < dist.length),
                k < i1.toNat → vis[k].toInt = 0 → dist[i.toNat].toInt ≤ dist[k].toInt)) := by
            right; refine ⟨hi0, by omega, fun _ => hVis0, ?_⟩
            intro k hkv _ _ hki hvk
            by_cases hkeq : k = i.toNat
            · subst hkeq; omega
            · exact False.elim (hNeg hUm1 k hkv (by omega) hvk)
          obtain ⟨u', i', cost', hRest, hRes1, hRes2⟩ := ih i i1 (by omega) (by omega) (by omega) hU1 (fun h => by omega)
          exact ⟨u', i', _, ExecStmt.whileTrueNormal
            (hCond := eval_i32_lt_true envCur _ _ i n 1 1 (by simp [evalExpr, hLkI]) (by simp [evalExpr, hLkN]) hlt)
            (hTrue := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false])
            (hBody := ExecStmt.seqNormal hIte (mkStep i)) (hRest := hRest), hRes1, hRes2⟩
        · rcases hU.resolve_left hUm1 with ⟨hu0, huLtI, huVis, huMin⟩
          have huNat : u.toInt = (u.toNat : Int) := i32_toInt_eq_toNat u hu0
          have huDL : u.toNat < dist.length := by omega
          have hGetDistU : arrayGetChecked (.arrI32 dist) (.i32 u) = .ok (.i32 dist[u.toNat]) := by
            have hEq : u.toInt.toNat = u.toNat := by omega
            simp [arrayGetChecked, hu0, hEq, huDL]
          have hEvalDistU : evalExpr envCur (.index "dist" (.var "u")) = .ok (.i32 dist[u.toNat], 1 + 2) := by
            simp [evalExpr, hLkDist, hLkU, hGetDistU, bind, Except.bind]
          have hEqUF := eval_i32_eq_false envCur (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))) u (BitVec.ofInt 32 (-1)) 1 2
            (by simp [evalExpr, hLkU]) (i32_neg_one_eval envCur)
            (by intro heq; apply hUm1; rw [show (BitVec.ofInt 32 (-1)).toInt = -1 by decide] at heq; exact heq)
          by_cases hCmp : dist[i.toNat].toInt < dist[u.toNat].toInt
          · have hLtT := eval_i32_lt_true envCur _ _ dist[i.toNat] dist[u.toNat] (1 + 2) (1 + 2) hEvalDistI hEvalDistU hCmp
            have hCondT : ∃ c, evalExpr envCur
                (.land (.eq (.index "vis" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                       (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                             (.lt (.index "dist" (.var "i")) (.index "dist" (.var "u"))))) =
                .ok (boolToI32 true, c) := ⟨_, eval_land_true hEqVisT (eval_lor_true_r hEqUF hLtT)⟩
            obtain ⟨cCond, hCondT⟩ := hCondT
            have hAsgnU : ExecStmt envCur (.assign "u" (.var "i"))
                (.normal ([("i", .i32 i), ("u", .i32 i)] ++ mid ++
                          [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                           ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
                (1 + 1) :=
              ExecStmt.assign (v := .i32 i) (hEval := by simp [evalExpr, hLkI])
                (hUpd := by simp [envCur, Env.update, Val.type, Except.bind]; rfl)
            have hIte := ExecStmt.iteTrue (f := .skip) hCondT (by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]) hAsgnU
            have hU1 : i.toInt = -1 ∨ (0 ≤ i.toInt ∧ i.toInt < i1.toInt ∧
                (∀ h : i.toNat < vis.length, vis[i.toNat].toInt = 0) ∧
                (∀ (k : Nat) (hkv : k < vis.length) (hkd : k < dist.length) (hud : i.toNat < dist.length),
                  k < i1.toNat → vis[k].toInt = 0 → dist[i.toNat].toInt ≤ dist[k].toInt)) := by
              right; refine ⟨hi0, by omega, fun _ => hVis0, ?_⟩
              intro k hkv hkd _ hki hvk
              by_cases hkeq : k = i.toNat
              · subst hkeq; omega
              · have := huMin k hkv hkd huDL (by omega) hvk; omega
            obtain ⟨u', i', cost', hRest, hRes1, hRes2⟩ := ih i i1 (by omega) (by omega) (by omega) hU1 (fun h => by omega)
            exact ⟨u', i', _, ExecStmt.whileTrueNormal
              (hCond := eval_i32_lt_true envCur _ _ i n 1 1 (by simp [evalExpr, hLkI]) (by simp [evalExpr, hLkN]) hlt)
              (hTrue := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false])
              (hBody := ExecStmt.seqNormal hIte (mkStep i)) (hRest := hRest), hRes1, hRes2⟩
          · have hLtF := eval_i32_lt_false envCur _ _ dist[i.toNat] dist[u.toNat] (1 + 2) (1 + 2) hEvalDistI hEvalDistU hCmp
            have hCondF : ∃ c, evalExpr envCur
                (.land (.eq (.index "vis" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                       (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                             (.lt (.index "dist" (.var "i")) (.index "dist" (.var "u"))))) =
                .ok (boolToI32 false, c) := ⟨_, eval_land_false_r hEqVisT (eval_lor_false hEqUF hLtF)⟩
            obtain ⟨cCond, hCondF⟩ := hCondF
            have hIte := ExecStmt.iteFalse (t := .assign "u" (.var "i")) hCondF (by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]) ExecStmt.skip
            have hU1 : u.toInt = -1 ∨ (0 ≤ u.toInt ∧ u.toInt < i1.toInt ∧
                (∀ h : u.toNat < vis.length, vis[u.toNat].toInt = 0) ∧
                (∀ (k : Nat) (hkv : k < vis.length) (hkd : k < dist.length) (hud : u.toNat < dist.length),
                  k < i1.toNat → vis[k].toInt = 0 → dist[u.toNat].toInt ≤ dist[k].toInt)) := by
              right; refine ⟨hu0, by omega, huVis, ?_⟩
              intro k hkv hkd hud hki hvk
              by_cases hkeq : k = i.toNat
              · subst hkeq; omega
              · exact huMin k hkv hkd hud (by omega) hvk
            obtain ⟨u', i', cost', hRest, hRes1, hRes2⟩ := ih u i1 (by omega) (by omega) (by omega) hU1 (fun h => False.elim (hUm1 h))
            exact ⟨u', i', _, ExecStmt.whileTrueNormal
              (hCond := eval_i32_lt_true envCur _ _ i n 1 1 (by simp [evalExpr, hLkI]) (by simp [evalExpr, hLkN]) hlt)
              (hTrue := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false])
              (hBody := ExecStmt.seqNormal hIte (mkStep u)) (hRest := hRest), hRes1, hRes2⟩
      · have hEqVisF := eval_i32_eq_false envCur _ (.litI32 (BitVec.ofInt 32 0)) vis[i.toNat] (BitVec.ofInt 32 0) (1 + 2) 1 hEvalVisI (by simp [evalExpr]) (by simpa using hVis0)
        have hCondF : ∃ c, evalExpr envCur
            (.land (.eq (.index "vis" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                   (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                         (.lt (.index "dist" (.var "i")) (.index "dist" (.var "u"))))) =
            .ok (boolToI32 false, c) := ⟨_, eval_land_false_l hEqVisF⟩
        obtain ⟨cCond, hCondF⟩ := hCondF
        have hIte := ExecStmt.iteFalse (t := .assign "u" (.var "i")) hCondF (by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]) ExecStmt.skip
        have hU1 : u.toInt = -1 ∨ (0 ≤ u.toInt ∧ u.toInt < i1.toInt ∧
            (∀ h : u.toNat < vis.length, vis[u.toNat].toInt = 0) ∧
            (∀ (k : Nat) (hkv : k < vis.length) (hkd : k < dist.length) (hud : u.toNat < dist.length),
              k < i1.toNat → vis[k].toInt = 0 → dist[u.toNat].toInt ≤ dist[k].toInt)) := by
          rcases hU with h | ⟨hu0, huLt, huV, huM⟩
          · left; exact h
          · right; refine ⟨hu0, by omega, huV, ?_⟩
            intro k hkv hkd hud hki hvk
            by_cases hkeq : k = i.toNat
            · subst hkeq; exact False.elim (hVis0 hvk)
            · exact huM k hkv hkd hud (by omega) hvk
        have hNeg1 : u.toInt = -1 → ∀ (k : Nat) (hkv : k < vis.length), k < i1.toNat → vis[k].toInt ≠ 0 := by
          intro h k hkv hki
          by_cases hkeq : k = i.toNat
          · subst hkeq; exact hVis0
          · exact hNeg h k hkv (by omega)
        obtain ⟨u', i', cost', hRest, hRes1, hRes2⟩ := ih u i1 (by omega) (by omega) (by omega) hU1 hNeg1
        exact ⟨u', i', _, ExecStmt.whileTrueNormal
          (hCond := eval_i32_lt_true envCur _ _ i n 1 1 (by simp [evalExpr, hLkI]) (by simp [evalExpr, hLkN]) hlt)
          (hTrue := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false])
          (hBody := ExecStmt.seqNormal hIte (mkStep u)) (hRest := hRest), hRes1, hRes2⟩
  exact hMeas (n.toInt - i.toInt).toNat u i hi0 hiN rfl hU hNeg

/-- A successful relaxation extends an actual walk, even if later relaxations
    lower the label of its predecessor. -/
private theorem realized_set {w dist : List I32} {n src u v : Nat} {inf : Int} {alt : I32}
    (h : Dijkstra.Realized w n src inf dist)
    (hu : u < n) (hv : v < n) (hd : u < dist.length) (hw : u * n + v < w.length)
    (hfin : dist[u].toInt < inf) (hu0 : 0 ≤ dist[u].toInt)
    (hw0 : 0 ≤ w[u * n + v].toInt)
    (halt : alt.toInt = dist[u].toInt + w[u * n + v].toInt) :
    Dijkstra.Realized w n src inf (dist.set v alt) := by
  intro k hk hkn hlt
  by_cases heq : v = k
  · subst k
    rw [List.getElem_set_self] at hlt ⊢
    rw [halt]
    exact .step (h u hd hu hfin) hu hv hw ⟨hw0, by omega⟩
  · have hkd : k < dist.length := by simpa using hk
    rw [show (dist.set v alt)[k] = dist[k] from List.getElem_set_ne heq _] at hlt ⊢
    exact h k hkd hkn hlt

/-- Relaxation bounds extend to every finite walk by induction on its edges.
    A saturated prefix already costs at least inf, and weights are nonnegative. -/
private theorem optimal_of_relaxed {w dist : List I32} {n src : Nat} {inf : Int}
    (hlen : n ≤ dist.length) (hsrc : ∀ h : src < dist.length, dist[src].toInt = 0)
    (hcap : ∀ v (hv : v < dist.length), v < n → 0 ≤ dist[v].toInt ∧ dist[v].toInt ≤ inf)
    (hrel : ∀ u v (hu : u < dist.length) (hv : v < dist.length) (hw : u * n + v < w.length),
      u < n → v < n → dist[u].toInt < inf → dist[v].toInt ≤ dist[u].toInt + w[u * n + v].toInt) :
    Dijkstra.Optimal w n src inf dist := by
  intro v hv d hvn path
  induction path with
  | start => exact Int.le_of_eq (hsrc hv)
  | @step u v d _ hu hn hw weight ih =>
    have hd : u < dist.length := by omega
    have prev := ih hd hu
    by_cases hfin : dist[u].toInt < inf
    · have := hrel u v hd hv hw hu hn hfin
      omega
    · have := (hcap v hv hn).2
      omega

private theorem settled_of_final {dist vis : List I32} {n : Nat} {inf : Int}
    (hflags : ∀ k (hk : k < vis.length), k < n → vis[k].toInt = 0 ∨ vis[k].toInt = 1)
    (hsound : ∀ k (hv : k < vis.length) (hd : k < dist.length),
      k < n → vis[k].toInt = 1 → dist[k].toInt < inf)
    (hdone : ∀ k (hv : k < vis.length) (hd : k < dist.length),
      k < n → dist[k].toInt < inf → vis[k].toInt = 1) :
    Dijkstra.Settled n inf dist vis := by
  intro k hd hv hn
  split
  · exact hdone k hv hd hn ‹_›
  · have := hflags k hv hn
    have := hsound k hv hd hn
    omega

/-- Relaxation loop for fixed vertex `u`:
    Environment shape: `extra ++ [("v", v), ("i", i1), ("u", u)] ++ mid ++ [("iter", iter), ...]`. -/
private theorem relax_loop_exec
    (w vis : List I32) (n src inf u iter i1 i0Init : I32) (lenDist : Nat) (mid : Env)
    (hMid : ∀ p ∈ mid, isLocal p.1)
    (hn1 : 1 ≤ n.toInt) (hnMax : n.toInt ≤ 1000)
    (hWLen : n.toInt * n.toInt ≤ w.length) (hDistLen : n.toInt ≤ lenDist)
    (hInf1 : 1 ≤ inf.toInt) (hInfMax : inf.toInt ≤ 500000000)
    (hWBounds : ∀ (idx : Nat) (h : idx < w.length), idx < n.toNat * n.toNat →
      0 ≤ w[idx].toInt ∧ w[idx].toInt ≤ inf.toInt)
    (hu0 : 0 ≤ u.toInt) (huN : u.toInt < n.toInt) :
    ∀ (extra : Env) (dist : List I32) (v : I32),
      (∀ p ∈ extra, p.1 = "alt") →
      dist.length = lenDist →
      0 ≤ v.toInt → v.toInt ≤ n.toInt →
      (∀ (hu : u.toNat < dist.length), 0 ≤ dist[u.toNat].toInt ∧ dist[u.toNat].toInt < inf.toInt) →
      (∀ (k : Nat) (hk : k < dist.length), k < n.toNat → 0 ≤ dist[k].toInt ∧ dist[k].toInt ≤ inf.toInt) →
      Dijkstra.Realized w n.toNat src.toNat inf.toInt dist →
      (∀ (k : Nat) (hk : k < dist.length) (hu : u.toNat < dist.length) (hw : u.toNat * n.toNat + k < w.length),
        k < v.toNat → dist[k].toInt ≤ dist[u.toNat].toInt + w[u.toNat * n.toNat + k].toInt) →
      ∃ (extra' : Env) (dist' : List I32) (v' : I32) (cost : Nat),
        (∀ p ∈ extra', p.1 = "alt") ∧
        ExecStmt
          (extra ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
           [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
            ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
          (.whileLoop (.lt (.var "v") (.var "n"))
            (.seq (.seq (.decl .i32 "alt" (some (.add (.index "dist" (.var "u")) (.index "w" (.add (.mul (.var "u") (.var "n")) (.var "v"))))))
                        (.ite (.lt (.var "alt") (.index "dist" (.var "v")))
                              (.arrayAssign "dist" (.var "v") (.var "alt"))
                              .skip))
                  (.assign "v" (.add (.var "v") (.litI32 (BitVec.ofInt 32 1))))))
          (.normal (extra' ++ [("v", .i32 v'), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
                    [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist'),
                     ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
          cost ∧
        dist'.length = lenDist ∧
        (∀ (k : Nat) (hk : k < dist'.length), k < n.toNat → 0 ≤ dist'[k].toInt ∧ dist'[k].toInt ≤ inf.toInt) ∧
        Dijkstra.Realized w n.toNat src.toNat inf.toInt dist' ∧ dist'.drop n.toNat = dist.drop n.toNat ∧
        (∀ (k : Nat) (hk : k < dist'.length) (hk0 : k < dist.length), dist'[k].toInt ≤ dist[k].toInt) ∧
        (∀ (k : Nat) (hk : k < dist'.length) (hk0 : k < dist.length) (hu : u.toNat < dist.length),
          dist[k].toInt ≤ dist[u.toNat].toInt → dist'[k].toInt = dist[k].toInt) ∧
        (∀ (k : Nat) (hk : k < dist'.length) (hk0 : k < dist.length) (hu : u.toNat < dist.length),
          dist[u.toNat].toInt ≤ dist[k].toInt → dist[u.toNat].toInt ≤ dist'[k].toInt) ∧
        (∀ (k : Nat) (hk : k < dist'.length) (hu : u.toNat < dist'.length) (hw : u.toNat * n.toNat + k < w.length),
          k < n.toNat → dist'[k].toInt ≤ dist'[u.toNat].toInt + w[u.toNat * n.toNat + k].toInt) := by
  have hnNat : n.toInt = (n.toNat : Int) := i32_toInt_eq_toNat n (by omega)
  have huNat : u.toInt = (u.toNat : Int) := i32_toInt_eq_toNat u hu0
  have hPreAll : ∀ (extra : Env) (v : I32), (∀ p ∈ extra, p.1 = "alt") →
      ∀ p ∈ (extra ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++ [("iter", .i32 iter), ("i", .i32 i0Init)]), isLocalOrIter p.1 := by
    intro extra v hEx p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · right; right; right; right; exact hEx p hp
        · simp at hp; rcases hp with h | h | h <;> simp [isLocalOrIter, isLocal, h]
      · right; exact hMid p hp
    · simp at hp; rcases hp with h | h <;> simp [isLocalOrIter, isLocal, h]
  intro extra dist v hEx hDL hv0 hvN huB hDB hPaths hRelax
  have hMeas : ∀ m : Nat, ∀ (extra : Env) (dist : List I32) (v : I32),
      (∀ p ∈ extra, p.1 = "alt") →
      dist.length = lenDist →
      0 ≤ v.toInt → v.toInt ≤ n.toInt → (n.toInt - v.toInt).toNat = m →
      (∀ (hu : u.toNat < dist.length), 0 ≤ dist[u.toNat].toInt ∧ dist[u.toNat].toInt < inf.toInt) →
      (∀ (k : Nat) (hk : k < dist.length), k < n.toNat → 0 ≤ dist[k].toInt ∧ dist[k].toInt ≤ inf.toInt) →
      Dijkstra.Realized w n.toNat src.toNat inf.toInt dist →
      (∀ (k : Nat) (hk : k < dist.length) (hu : u.toNat < dist.length) (hw : u.toNat * n.toNat + k < w.length),
        k < v.toNat → dist[k].toInt ≤ dist[u.toNat].toInt + w[u.toNat * n.toNat + k].toInt) →
      ∃ (extra' : Env) (dist' : List I32) (v' : I32) (cost : Nat),
        (∀ p ∈ extra', p.1 = "alt") ∧
        ExecStmt
          (extra ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
           [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
            ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
          (.whileLoop (.lt (.var "v") (.var "n"))
            (.seq (.seq (.decl .i32 "alt" (some (.add (.index "dist" (.var "u")) (.index "w" (.add (.mul (.var "u") (.var "n")) (.var "v"))))))
                        (.ite (.lt (.var "alt") (.index "dist" (.var "v")))
                              (.arrayAssign "dist" (.var "v") (.var "alt"))
                              .skip))
                  (.assign "v" (.add (.var "v") (.litI32 (BitVec.ofInt 32 1))))))
          (.normal (extra' ++ [("v", .i32 v'), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
                    [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist'),
                     ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
          cost ∧
        dist'.length = lenDist ∧
        (∀ (k : Nat) (hk : k < dist'.length), k < n.toNat → 0 ≤ dist'[k].toInt ∧ dist'[k].toInt ≤ inf.toInt) ∧
        Dijkstra.Realized w n.toNat src.toNat inf.toInt dist' ∧ dist'.drop n.toNat = dist.drop n.toNat ∧
        (∀ (k : Nat) (hk : k < dist'.length) (hk0 : k < dist.length), dist'[k].toInt ≤ dist[k].toInt) ∧
        (∀ (k : Nat) (hk : k < dist'.length) (hk0 : k < dist.length) (hu : u.toNat < dist.length),
          dist[k].toInt ≤ dist[u.toNat].toInt → dist'[k].toInt = dist[k].toInt) ∧
        (∀ (k : Nat) (hk : k < dist'.length) (hk0 : k < dist.length) (hu : u.toNat < dist.length),
          dist[u.toNat].toInt ≤ dist[k].toInt → dist[u.toNat].toInt ≤ dist'[k].toInt) ∧
        (∀ (k : Nat) (hk : k < dist'.length) (hu : u.toNat < dist'.length) (hw : u.toNat * n.toNat + k < w.length),
          k < n.toNat → dist'[k].toInt ≤ dist'[u.toNat].toInt + w[u.toNat * n.toNat + k].toInt) := by
    intro m
    induction m with
    | zero =>
      intro extra dist v hEx hDL hv0 hvN hm huB hDB hPaths hRelax
      have hNatEq : v.toNat = n.toNat := by have := i32_toInt_eq_toNat v hv0; omega
      let envCur := extra ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
        [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
         ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      have hLkV : Env.lookup envCur "v" = some (.i32 v) := by
        dsimp [envCur]; rw [List.append_assoc, List.append_assoc]
        rw [lookup_append_pred (P := fun s => s = "alt") hEx (by decide)]; simp [Env.lookup]
      have hLkN : Env.lookup envCur "n" = some (.i32 n) := by
        have hEqEnv : envCur = (extra ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++ [("iter", .i32 iter), ("i", .i32 i0Init)]) ++ [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] := by dsimp [envCur]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hEqEnv, lookup_append_pred (hPreAll extra v hEx) (by simp [isLocalOrIter, isLocal])]; simp [Env.lookup]
      exact ⟨extra, dist, v, _, hEx, ExecStmt.whileFalse
        (hCond := eval_i32_lt_false envCur _ _ v n 1 1 (by simp [evalExpr, hLkV]) (by simp [evalExpr, hLkN]) (by omega))
        (hFalse := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]),
        hDL, hDB, hPaths, rfl, fun _ _ _ => Int.le_refl _, fun _ _ _ _ _ => rfl,
        fun _ _ _ _ h => h,
        fun k hk hu hw hkn => hRelax k hk hu hw (by omega)⟩
    | succ m ih =>
      intro extra dist v hEx hDL hv0 hvN hm huB hDB hPaths hRelax
      have hvNat : v.toInt = (v.toNat : Int) := i32_toInt_eq_toNat v hv0
      have hlt : v.toInt < n.toInt := by omega
      have huDL : u.toNat < dist.length := by omega
      have hvDL : v.toNat < dist.length := by omega
      have hIdxLtN2 : u.toNat * n.toNat + v.toNat < n.toNat * n.toNat := by
        have h1 : (u.toNat + 1) * n.toNat ≤ n.toNat * n.toNat := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hIdxLtW : u.toNat * n.toNat + v.toNat < w.length := by
        have hsq : n.toNat * n.toNat ≤ w.length := by
          have : ((n.toNat * n.toNat : Nat) : Int) ≤ (w.length : Int) := by
            rw [Int.natCast_mul, ← hnNat]; exact hWLen
          exact Int.ofNat_le.mp this
        exact Nat.lt_of_lt_of_le hIdxLtN2 hsq
      have hIdxIntLe : u.toInt * n.toInt + v.toInt ≤ 1000000 := by
        have hmul : u.toInt * n.toInt ≤ 999 * 1000 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        omega
      have hWBound := hWBounds (u.toNat * n.toNat + v.toNat) hIdxLtW hIdxLtN2
      have hUBound := huB huDL
      let envCur := extra ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
        [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
         ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      have hLkV : Env.lookup envCur "v" = some (.i32 v) := by
        dsimp [envCur]; rw [List.append_assoc, List.append_assoc]
        rw [lookup_append_pred (P := fun s => s = "alt") hEx (by decide)]; simp [Env.lookup]
      have hLkU : Env.lookup envCur "u" = some (.i32 u) := by
        dsimp [envCur]; rw [List.append_assoc, List.append_assoc]
        rw [lookup_append_pred (P := fun s => s = "alt") hEx (by decide)]; simp [Env.lookup]
      have hLkN : Env.lookup envCur "n" = some (.i32 n) := by
        have hEqEnv : envCur = (extra ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++ [("iter", .i32 iter), ("i", .i32 i0Init)]) ++ [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] := by dsimp [envCur]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hEqEnv, lookup_append_pred (hPreAll extra v hEx) (by simp [isLocalOrIter, isLocal])]; simp [Env.lookup]
      have hLkW : Env.lookup envCur "w" = some (.arrI32 w) := by
        have hEqEnv : envCur = (extra ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++ [("iter", .i32 iter), ("i", .i32 i0Init)]) ++ [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] := by dsimp [envCur]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hEqEnv, lookup_append_pred (hPreAll extra v hEx) (by simp [isLocalOrIter, isLocal])]; simp [Env.lookup]
      have hLkDist : Env.lookup envCur "dist" = some (.arrI32 dist) := by
        have hEqEnv : envCur = (extra ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++ [("iter", .i32 iter), ("i", .i32 i0Init)]) ++ [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] := by dsimp [envCur]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hEqEnv, lookup_append_pred (hPreAll extra v hEx) (by simp [isLocalOrIter, isLocal])]; simp [Env.lookup]
      let un : I32 := BitVec.ofInt 32 (u.toInt * n.toInt)
      have hun_toInt : un.toInt = u.toInt * n.toInt :=
        ofInt_toInt_eq _ (by have := Int.mul_nonneg hu0 (by omega : 0 ≤ n.toInt); omega) (by omega)
      have hMulUN : i32MulChecked u n = .ok (.i32 un) := by
        simpa [un] using i32_mul_ok u n (by have := Int.mul_nonneg hu0 (by omega : 0 ≤ n.toInt); omega) (by omega)
      let idx : I32 := BitVec.ofInt 32 (un.toInt + v.toInt)
      have hidx_toInt : idx.toInt = u.toInt * n.toInt + v.toInt := by
        rw [ofInt_toInt_eq _ (by have := Int.mul_nonneg hu0 (by omega : 0 ≤ n.toInt); omega) (by omega), hun_toInt]
      have hAddIdx : i32AddChecked un v = .ok (.i32 idx) := by
        simpa [idx] using i32_add_ok un v (by have := Int.mul_nonneg hu0 (by omega : 0 ≤ n.toInt); omega) (by omega)
      have hidx_nat : idx.toInt.toNat = u.toNat * n.toNat + v.toNat := by
        rw [hidx_toInt, huNat, hnNat, hvNat]; omega
      have hGetW : arrayGetChecked (.arrI32 w) (.i32 idx) = .ok (.i32 w[u.toNat * n.toNat + v.toNat]) := by
        simp [arrayGetChecked, show 0 ≤ idx.toInt by have := Int.mul_nonneg hu0 (by omega : 0 ≤ n.toInt); omega, hidx_nat, hIdxLtW]
      have hGetDistU : arrayGetChecked (.arrI32 dist) (.i32 u) = .ok (.i32 dist[u.toNat]) := by
        have hEq : u.toInt.toNat = u.toNat := by omega
        simp [arrayGetChecked, hu0, hEq, huDL]
      let alt : I32 := BitVec.ofInt 32 (dist[u.toNat].toInt + w[u.toNat * n.toNat + v.toNat].toInt)
      have halt_toInt : alt.toInt = dist[u.toNat].toInt + w[u.toNat * n.toNat + v.toNat].toInt :=
        ofInt_toInt_eq _ (by omega) (by omega)
      have hAddAlt : i32AddChecked dist[u.toNat] w[u.toNat * n.toNat + v.toNat] = .ok (.i32 alt) := by
        simpa [alt] using i32_add_ok dist[u.toNat] w[u.toNat * n.toNat + v.toNat] (by omega) (by omega)
      have hEvalIdx : evalExpr envCur (.add (.mul (.var "u") (.var "n")) (.var "v")) = .ok (.i32 idx, 1 + 1 + 1 + 1 + 1) := by
        simp [evalExpr, hLkU, hLkN, hLkV, evalBinOpAll, hMulUN, hAddIdx, bind, Except.bind]
      have hEvalW : evalExpr envCur (.index "w" (.add (.mul (.var "u") (.var "n")) (.var "v"))) = .ok (.i32 w[u.toNat * n.toNat + v.toNat], 1 + 1 + 1 + 1 + 1 + 2) := by
        unfold evalExpr
        rw [hLkW, hEvalIdx]
        simp only [bind, Except.bind, hGetW]
      have hEvalDistU : evalExpr envCur (.index "dist" (.var "u")) = .ok (.i32 dist[u.toNat], 1 + 2) := by
        simp [evalExpr, hLkDist, hLkU, hGetDistU, bind, Except.bind]
      have hEvalAlt : ∃ cAlt, evalExpr envCur (.add (.index "dist" (.var "u")) (.index "w" (.add (.mul (.var "u") (.var "n")) (.var "v")))) =
          .ok (.i32 alt, cAlt) := by
        refine ⟨(1 + 2) + (1 + 1 + 1 + 1 + 1 + 2) + 1, ?_⟩
        unfold evalExpr
        rw [hEvalDistU, hEvalW]
        simp only [evalBinOpAll, hAddAlt, bind, Except.bind]
      let extra1 : Env := ("alt", .i32 alt) :: extra
      have hEx1 : ∀ p ∈ extra1, p.1 = "alt" := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hEx p hp
      let env1 := extra1 ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
        [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
         ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      obtain ⟨cAlt, hEvalAlt⟩ := hEvalAlt
      have hDeclAlt : ExecStmt envCur
          (.decl .i32 "alt" (some (.add (.index "dist" (.var "u")) (.index "w" (.add (.mul (.var "u") (.var "n")) (.var "v"))))))
          (.normal env1)
          (cAlt + 1) :=
        ExecStmt.declSome (hEval := hEvalAlt) (hTy := rfl)
      have hLkAlt1 : Env.lookup env1 "alt" = some (.i32 alt) := by simp [env1, extra1, Env.lookup]
      have hLkV1 : Env.lookup env1 "v" = some (.i32 v) := by
        dsimp [env1]; rw [List.append_assoc, List.append_assoc]
        rw [lookup_append_pred (P := fun s => s = "alt") hEx1 (by decide)]; simp [Env.lookup]
      have hLkDist1 : Env.lookup env1 "dist" = some (.arrI32 dist) := by
        have hLk := lookup_append_pred (e2 := [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) (k := "dist") (hPreAll extra1 v hEx1) (by simp [isLocalOrIter, isLocal])
        have hEqEnv : env1 = (extra1 ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++ [("iter", .i32 iter), ("i", .i32 i0Init)]) ++ [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] := by dsimp [env1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hEqEnv, hLk]; simp [Env.lookup]
      have hGetDistV : arrayGetChecked (.arrI32 dist) (.i32 v) = .ok (.i32 dist[v.toNat]) := by
        have hEq : v.toInt.toNat = v.toNat := by omega
        simp [arrayGetChecked, hv0, hEq, hvDL]
      have hEvalDistV : evalExpr env1 (.index "dist" (.var "v")) = .ok (.i32 dist[v.toNat], 1 + 2) := by
        simp [evalExpr, hLkDist1, hLkV1, hGetDistV, bind, Except.bind]
      let v1 : I32 := BitVec.ofInt 32 (v.toInt + 1)
      have hv1_toInt : v1.toInt = v.toInt + 1 := ofInt_toInt_eq _ (by omega) (by omega)
      have hv1_nat : v1.toInt = (v1.toNat : Int) := i32_toInt_eq_toNat v1 (by omega)
      have hAddV : i32AddChecked v 1#32 = .ok (.i32 v1) := by
        have h1 : (1#32 : I32).toInt = 1 := by decide
        simpa [v1, h1] using i32_add_ok v 1#32 (by omega) (by omega)
      have mkStep : ∀ (distCur : List I32),
          ExecStmt
            (extra1 ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
             [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 distCur),
              ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
            (.assign "v" (.add (.var "v") (.litI32 (BitVec.ofInt 32 1))))
            (.normal (extra1 ++ [("v", .i32 v1), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
                      [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 distCur),
                       ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
            (1 + 1 + 1 + 1) := fun distCur => by
        have hLkVC : Env.lookup (extra1 ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
            [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 distCur),
             ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) "v" = some (.i32 v) := by
          rw [List.append_assoc, List.append_assoc]
          rw [lookup_append_pred (P := fun s => s = "alt") hEx1 (by decide)]; simp [Env.lookup]
        have hUpdVC : Env.update (extra1 ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
            [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 distCur),
             ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) "v" (.i32 v1) =
            .ok (extra1 ++ [("v", .i32 v1), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
                 [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 distCur),
                  ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) := by
          have hUpdRest : Env.update
              ([("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
               [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 distCur),
                ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) "v" (.i32 v1) =
              .ok ([("v", .i32 v1), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
                   [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 distCur),
                    ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) := by
            simp [Env.update, Val.type, Except.bind]; rfl
          simpa only [List.append_assoc] using
            update_append_pred (P := fun s => s = "alt") hEx1 (by decide) (.i32 v1) hUpdRest
        exact ExecStmt.assign (v := .i32 v1)
          (hEval := by simp only [evalExpr, hLkVC, evalBinOpAll, bind, Except.bind]; rw [show BitVec.ofInt 32 1 = 1#32 by rfl, hAddV])
          (hUpd := hUpdVC)
      by_cases hLess : alt.toInt < dist[v.toNat].toInt
      · let dist1 := dist.set v.toNat alt
        have hDL1 : dist1.length = lenDist := by simp [dist1, hDL]
        have hSetD : arraySetChecked (.arrI32 dist) (.i32 v) (.i32 alt) = .ok (.arrI32 dist1) := by
          have hEq : v.toInt.toNat = v.toNat := by omega
          simp [arraySetChecked, hv0, hEq, hvDL, dist1]
        have hUpdD : Env.update env1 "dist" (.arrI32 dist1) =
            .ok (extra1 ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
                 [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist1),
                  ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) := by
          have hUpdRest : Env.update
              [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis),
               ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] "dist" (.arrI32 dist1) =
              .ok [("w", .arrI32 w), ("dist", .arrI32 dist1), ("vis", .arrI32 vis),
                   ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] := by
            simp [Env.update, Val.type, Except.bind]; rfl
          have h := update_append_pred (hPreAll extra1 v hEx1) (by simp [isLocalOrIter, isLocal]) (.arrI32 dist1) hUpdRest
          simpa only [env1, List.append_assoc, List.cons_append, List.nil_append] using h
        have hArr : ExecStmt env1 (.arrayAssign "dist" (.var "v") (.var "alt"))
            (.normal (extra1 ++ [("v", .i32 v), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
                      [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist1),
                       ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
            (1 + 1 + 2) :=
          ExecStmt.arrayAssign (idx := .var "v") (ci := 1) (cr := 1)
            (hLookup := hLkDist1) (hIdx := by simp [evalExpr, hLkV1])
            (hRhs := by simp [evalExpr, hLkAlt1]) (hSet := hSetD) (hUpd := hUpdD)
        have hIte := ExecStmt.iteTrue (f := .skip)
          (hCond := eval_i32_lt_true env1 (.var "alt") (.index "dist" (.var "v")) alt dist[v.toNat] 1 (1 + 2) (by simp [evalExpr, hLkAlt1]) hEvalDistV hLess)
          (hTrue := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]) (hBody := hArr)
        have hvuNe : v.toNat ≠ u.toNat := by
          intro heq
          have hdv : dist[v.toNat] = dist[u.toNat] := by simp [heq]
          rw [hdv] at hLess
          omega
        have hdist1_u : dist1[u.toNat] = dist[u.toNat] := List.getElem_set_ne (by omega) _
        have hDB1 : ∀ (k : Nat) (hk : k < dist1.length), k < n.toNat → 0 ≤ dist1[k].toInt ∧ dist1[k].toInt ≤ inf.toInt := by
          intro k hk hkn
          by_cases hkeq : v.toNat = k
          · subst hkeq; simp [dist1, List.getElem_set_self]
            have := hDB v.toNat hvDL (by omega); omega
          · have hk' : k < dist.length := by simpa [dist1] using hk
            rw [show dist1[k] = dist[k] from List.getElem_set_ne (by omega) _]
            exact hDB k hk' hkn
        have hRelax1 : ∀ (k : Nat) (hk : k < dist1.length) (hu : u.toNat < dist1.length) (hw : u.toNat * n.toNat + k < w.length),
            k < v1.toNat → dist1[k].toInt ≤ dist1[u.toNat].toInt + w[u.toNat * n.toNat + k].toInt := by
          intro k hk hu hw hkv1
          rw [hdist1_u]
          by_cases hkeq : v.toNat = k
          · subst hkeq; simp [dist1, List.getElem_set_self, halt_toInt]
          · have hk' : k < dist.length := by simpa [dist1] using hk
            rw [show dist1[k] = dist[k] from List.getElem_set_ne (by omega) _]
            exact hRelax k hk' huDL hw (by omega)
        have hPaths1 : Dijkstra.Realized w n.toNat src.toNat inf.toInt dist1 :=
          realized_set hPaths (by omega) (by omega) huDL hIdxLtW hUBound.2 hUBound.1 hWBound.1 halt_toInt
        obtain ⟨extra', dist', v', cost', hEx', hRest, hDL', hDB', hPaths', hDT, hMono', hFix', hGeU', hRelax'⟩ :=
          ih extra1 dist1 v1 hEx1 hDL1 (by omega) (by omega) (by omega)
            (fun hu => by rw [hdist1_u]; exact hUBound) hDB1 hPaths1 hRelax1
        refine ⟨extra', dist', v', _, hEx', ExecStmt.whileTrueNormal
          (hCond := eval_i32_lt_true envCur _ _ v n 1 1 (by simp [evalExpr, hLkV]) (by simp [evalExpr, hLkN]) hlt)
          (hTrue := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false])
          (hBody := ExecStmt.seqNormal (ExecStmt.seqNormal hDeclAlt hIte) (mkStep dist1))
          (hRest := hRest),
          hDL', hDB', hPaths', hDT.trans (List.drop_set_of_lt (by omega)),
          ?_, ?_, ?_, hRelax'⟩
        · intro k hk hk0
          have hm1 := hMono' k hk (by simpa [dist1] using hk0)
          by_cases hkeq : v.toNat = k
          · subst hkeq; simp [dist1, List.getElem_set_self] at hm1; omega
          · rw [show dist1[k] = dist[k] from List.getElem_set_ne (by omega) _] at hm1; exact hm1
        · intro k hk hk0 hu hle
          have hkuNe : v.toNat ≠ k := by intro heq; subst heq; omega
          have hdist1_k : dist1[k] = dist[k] := List.getElem_set_ne (by omega) _
          have hf1 := hFix' k hk (by simpa [dist1] using hk0) (by simpa [dist1] using hu) (by rw [hdist1_k, hdist1_u]; exact hle)
          rw [hf1, hdist1_k]
        · intro k hk hk0 hu hge
          have hg1 := hGeU' k hk (by simpa [dist1] using hk0) (by simpa [dist1] using hu)
          have hdist1_k_ge : dist[u.toNat].toInt ≤ dist1[k].toInt := by
            by_cases hkeq : v.toNat = k
            · subst hkeq; simp [dist1, List.getElem_set_self, halt_toInt]; omega
            · rw [show dist1[k] = dist[k] from List.getElem_set_ne (by omega) _]; exact hge
          have := hg1 (by rw [hdist1_u]; exact hdist1_k_ge)
          rw [hdist1_u] at this; exact this
      · have hIte := ExecStmt.iteFalse (t := .arrayAssign "dist" (.var "v") (.var "alt"))
          (hCond := eval_i32_lt_false env1 (.var "alt") (.index "dist" (.var "v")) alt dist[v.toNat] 1 (1 + 2) (by simp [evalExpr, hLkAlt1]) hEvalDistV hLess)
          (hFalse := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]) (hBody := ExecStmt.skip)
        have hRelax1 : ∀ (k : Nat) (hk : k < dist.length) (hu : u.toNat < dist.length) (hw : u.toNat * n.toNat + k < w.length),
            k < v1.toNat → dist[k].toInt ≤ dist[u.toNat].toInt + w[u.toNat * n.toNat + k].toInt := by
          intro k hk hu hw hkv1
          by_cases hkeq : v.toNat = k
          · subst hkeq; omega
          · exact hRelax k hk hu hw (by omega)
        obtain ⟨extra', dist', v', cost', hEx', hRest, hDL', hDB', hPaths', hDT, hMono', hFix', hGeU', hRelax'⟩ :=
          ih extra1 dist v1 hEx1 hDL (by omega) (by omega) (by omega) huB hDB hPaths hRelax1
        exact ⟨extra', dist', v', _, hEx', ExecStmt.whileTrueNormal
          (hCond := eval_i32_lt_true envCur _ _ v n 1 1 (by simp [evalExpr, hLkV]) (by simp [evalExpr, hLkN]) hlt)
          (hTrue := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false])
          (hBody := ExecStmt.seqNormal (ExecStmt.seqNormal hDeclAlt hIte) (mkStep dist))
          (hRest := hRest),
          hDL', hDB', hPaths', hDT, hMono', hFix', hGeU', hRelax'⟩
  exact hMeas (n.toInt - v.toInt).toNat extra dist v hEx hDL hv0 hvN rfl huB hDB hPaths hRelax

/-- Main outer loop of Dijkstra's algorithm.
    Environment shape: `mid ++ [("iter", iter), ("i", i0Init), w, dist, vis, n, src, inf]`. -/
private theorem outer_loop_exec
    (w : List I32) (n src inf i0Init : I32) (lenDist lenVis : Nat)
    (hn1 : 1 ≤ n.toInt) (hnMax : n.toInt ≤ 1000)
    (hWLen : n.toInt * n.toInt ≤ w.length)
    (hDistLen : n.toInt ≤ lenDist) (hVisLen : n.toInt ≤ lenVis)
    (hSrc0 : 0 ≤ src.toInt) (hSrcN : src.toInt < n.toInt)
    (hInf1 : 1 ≤ inf.toInt) (hInfMax : inf.toInt ≤ 500000000)
    (hWBounds : ∀ (idx : Nat) (h : idx < w.length), idx < n.toNat * n.toNat →
      0 ≤ w[idx].toInt ∧ w[idx].toInt ≤ inf.toInt) :
    ∀ (mid : Env) (dist vis : List I32) (iter : I32),
      (∀ p ∈ mid, isLocal p.1) →
      dist.length = lenDist → vis.length = lenVis →
      0 ≤ iter.toInt → iter.toInt ≤ n.toInt →
      (∀ h : src.toNat < dist.length, dist[src.toNat].toInt = 0) →
      (∀ (k : Nat) (hk : k < dist.length), k < n.toNat → 0 ≤ dist[k].toInt ∧ dist[k].toInt ≤ inf.toInt) →
      Dijkstra.Realized w n.toNat src.toNat inf.toInt dist →
      (∀ (k : Nat) (hk : k < vis.length), k < n.toNat → vis[k].toInt = 0 ∨ vis[k].toInt = 1) →
      visCount vis n.toNat = iter.toNat →
      (∀ (p : Nat) (hpv : p < vis.length) (hpd : p < dist.length),
        p < n.toNat → vis[p].toInt = 1 → dist[p].toInt < inf.toInt) →
      (∀ (p q : Nat) (hpv : p < vis.length) (hpd : p < dist.length) (hqd : q < dist.length)
         (hw : p * n.toNat + q < w.length),
        p < n.toNat → q < n.toNat → vis[p].toInt = 1 →
        dist[q].toInt ≤ dist[p].toInt + w[p * n.toNat + q].toInt) →
      (∀ (p q : Nat) (hpv : p < vis.length) (hqv : q < vis.length) (hpd : p < dist.length) (hqd : q < dist.length),
        p < n.toNat → q < n.toNat → vis[p].toInt = 1 → vis[q].toInt = 0 →
        dist[p].toInt ≤ dist[q].toInt) →
      ∃ (envOut : Env) (dist' vis' : List I32) (cost : Nat),
        ExecStmt
          (mid ++ [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                   ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
          (.whileLoop (.lt (.var "iter") (.var "n"))
            (.seq (.seq (.seq (.seq (.seq
              (.decl .i32 "u" (some (.neg (.litI32 (BitVec.ofInt 32 1)))))
              (.seq (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 0))))
                (.whileLoop (.lt (.var "i") (.var "n"))
                  (.seq (.ite (.land (.eq (.index "vis" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                                     (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                                           (.lt (.index "dist" (.var "i")) (.index "dist" (.var "u")))))
                              (.assign "u" (.var "i"))
                              .skip)
                        (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))))
              (.ite (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                          (.ge (.index "dist" (.var "u")) (.var "inf")))
                    .brk .skip))
              (.arrayAssign "vis" (.var "u") (.litI32 (BitVec.ofInt 32 1))))
              (.seq (.decl .i32 "v" (some (.litI32 (BitVec.ofInt 32 0))))
                (.whileLoop (.lt (.var "v") (.var "n"))
                  (.seq (.seq (.decl .i32 "alt" (some (.add (.index "dist" (.var "u")) (.index "w" (.add (.mul (.var "u") (.var "n")) (.var "v"))))))
                              (.ite (.lt (.var "alt") (.index "dist" (.var "v")))
                                    (.arrayAssign "dist" (.var "v") (.var "alt"))
                                    .skip))
                        (.assign "v" (.add (.var "v") (.litI32 (BitVec.ofInt 32 1))))))))
              (.assign "iter" (.add (.var "iter") (.litI32 (BitVec.ofInt 32 1))))))
          (.normal envOut)
          cost ∧
        envOut.lookup "dist" = some (.arrI32 dist') ∧
        envOut.lookup "vis" = some (.arrI32 vis') ∧
        dist'.length = lenDist ∧ vis'.length = lenVis ∧
        (∀ h : src.toNat < dist'.length, dist'[src.toNat].toInt = 0) ∧
        (∀ (k : Nat) (hk : k < dist'.length), k < n.toNat → 0 ≤ dist'[k].toInt ∧ dist'[k].toInt ≤ inf.toInt) ∧
        Dijkstra.Realized w n.toNat src.toNat inf.toInt dist' ∧
        dist'.drop n.toNat = dist.drop n.toNat ∧ vis'.drop n.toNat = vis.drop n.toNat ∧
        Dijkstra.Settled n.toNat inf.toInt dist' vis' ∧
        (∀ (p q : Nat) (hp : p < dist'.length) (hq : q < dist'.length) (hw : p * n.toNat + q < w.length),
          p < n.toNat → q < n.toNat → dist'[p].toInt < inf.toInt →
          dist'[q].toInt ≤ dist'[p].toInt + w[p * n.toNat + q].toInt) := by
  have hnNat : n.toInt = (n.toNat : Int) := i32_toInt_eq_toNat n (by omega)
  intro mid dist vis iter hMid hDL hVL hIt0 hItN hSrcZ hDB hPaths hVB hCnt hVisInf hRel hVisMin
  have hMeas : ∀ m : Nat, ∀ (mid : Env) (dist vis : List I32) (iter : I32),
      (∀ p ∈ mid, isLocal p.1) →
      dist.length = lenDist → vis.length = lenVis →
      0 ≤ iter.toInt → iter.toInt ≤ n.toInt → (n.toInt - iter.toInt).toNat = m →
      (∀ h : src.toNat < dist.length, dist[src.toNat].toInt = 0) →
      (∀ (k : Nat) (hk : k < dist.length), k < n.toNat → 0 ≤ dist[k].toInt ∧ dist[k].toInt ≤ inf.toInt) →
      Dijkstra.Realized w n.toNat src.toNat inf.toInt dist →
      (∀ (k : Nat) (hk : k < vis.length), k < n.toNat → vis[k].toInt = 0 ∨ vis[k].toInt = 1) →
      visCount vis n.toNat = iter.toNat →
      (∀ (p : Nat) (hpv : p < vis.length) (hpd : p < dist.length),
        p < n.toNat → vis[p].toInt = 1 → dist[p].toInt < inf.toInt) →
      (∀ (p q : Nat) (hpv : p < vis.length) (hpd : p < dist.length) (hqd : q < dist.length)
         (hw : p * n.toNat + q < w.length),
        p < n.toNat → q < n.toNat → vis[p].toInt = 1 →
        dist[q].toInt ≤ dist[p].toInt + w[p * n.toNat + q].toInt) →
      (∀ (p q : Nat) (hpv : p < vis.length) (hqv : q < vis.length) (hpd : p < dist.length) (hqd : q < dist.length),
        p < n.toNat → q < n.toNat → vis[p].toInt = 1 → vis[q].toInt = 0 →
        dist[p].toInt ≤ dist[q].toInt) →
      ∃ (envOut : Env) (dist' vis' : List I32) (cost : Nat),
        ExecStmt
          (mid ++ [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                   ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
          (.whileLoop (.lt (.var "iter") (.var "n"))
            (.seq (.seq (.seq (.seq (.seq
              (.decl .i32 "u" (some (.neg (.litI32 (BitVec.ofInt 32 1)))))
              (.seq (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 0))))
                (.whileLoop (.lt (.var "i") (.var "n"))
                  (.seq (.ite (.land (.eq (.index "vis" (.var "i")) (.litI32 (BitVec.ofInt 32 0)))
                                     (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                                           (.lt (.index "dist" (.var "i")) (.index "dist" (.var "u")))))
                              (.assign "u" (.var "i"))
                              .skip)
                        (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))))))
              (.ite (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                          (.ge (.index "dist" (.var "u")) (.var "inf")))
                    .brk .skip))
              (.arrayAssign "vis" (.var "u") (.litI32 (BitVec.ofInt 32 1))))
              (.seq (.decl .i32 "v" (some (.litI32 (BitVec.ofInt 32 0))))
                (.whileLoop (.lt (.var "v") (.var "n"))
                  (.seq (.seq (.decl .i32 "alt" (some (.add (.index "dist" (.var "u")) (.index "w" (.add (.mul (.var "u") (.var "n")) (.var "v"))))))
                              (.ite (.lt (.var "alt") (.index "dist" (.var "v")))
                                    (.arrayAssign "dist" (.var "v") (.var "alt"))
                                    .skip))
                        (.assign "v" (.add (.var "v") (.litI32 (BitVec.ofInt 32 1))))))))
              (.assign "iter" (.add (.var "iter") (.litI32 (BitVec.ofInt 32 1))))))
          (.normal envOut)
          cost ∧
        envOut.lookup "dist" = some (.arrI32 dist') ∧
        envOut.lookup "vis" = some (.arrI32 vis') ∧
        dist'.length = lenDist ∧ vis'.length = lenVis ∧
        (∀ h : src.toNat < dist'.length, dist'[src.toNat].toInt = 0) ∧
        (∀ (k : Nat) (hk : k < dist'.length), k < n.toNat → 0 ≤ dist'[k].toInt ∧ dist'[k].toInt ≤ inf.toInt) ∧
        Dijkstra.Realized w n.toNat src.toNat inf.toInt dist' ∧
        dist'.drop n.toNat = dist.drop n.toNat ∧ vis'.drop n.toNat = vis.drop n.toNat ∧
        Dijkstra.Settled n.toNat inf.toInt dist' vis' ∧
        (∀ (p q : Nat) (hp : p < dist'.length) (hq : q < dist'.length) (hw : p * n.toNat + q < w.length),
          p < n.toNat → q < n.toNat → dist'[p].toInt < inf.toInt →
          dist'[q].toInt ≤ dist'[p].toInt + w[p * n.toNat + q].toInt) := by
    intro m
    induction m with
    | zero =>
      intro mid dist vis iter hMid hDL hVL hIt0 hItN hm hSrcZ hDB hPaths hVB hCnt hVisInf hRel _
      have hItNat : iter.toNat = n.toNat := by have := i32_toInt_eq_toNat iter hIt0; omega
      have hAllVis : ∀ (k : Nat) (hk : k < vis.length), k < n.toNat → vis[k].toInt = 1 :=
        visCount_eq_all_one vis n.toNat (by omega) (by rw [hCnt, hItNat])
      let envCur := mid ++ [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
        ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      have hLkIter : Env.lookup envCur "iter" = some (.i32 iter) := by
        dsimp [envCur]; rw [lookup_append_pred hMid (by simp [isLocal])]; simp [Env.lookup]
      have hLkN : Env.lookup envCur "n" = some (.i32 n) := by
        dsimp [envCur]; rw [lookup_append_pred hMid (by simp [isLocal])]; simp [Env.lookup]
      have hLkDist : Env.lookup envCur "dist" = some (.arrI32 dist) := by
        dsimp [envCur]; rw [lookup_append_pred hMid (by simp [isLocal])]; simp [Env.lookup]
      have hLkVis : Env.lookup envCur "vis" = some (.arrI32 vis) := by
        dsimp [envCur]; rw [lookup_append_pred hMid (by simp [isLocal])]; simp [Env.lookup]
      exact ⟨envCur, dist, vis, _, ExecStmt.whileFalse
        (hCond := eval_i32_lt_false envCur _ _ iter n 1 1 (by simp [evalExpr, hLkIter]) (by simp [evalExpr, hLkN]) (by omega))
        (hFalse := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]),
        hLkDist, hLkVis, hDL, hVL, hSrcZ, hDB,
        hPaths, rfl, rfl, settled_of_final hVB hVisInf (fun k hv _ hk _ => hAllVis k hv hk),
        fun p q hp hq hw hpN hqN _ => hRel p q (by omega) hp hq hw hpN hqN (hAllVis p (by omega) hpN)⟩
    | succ m ih =>
      intro mid dist vis iter hMid hDL hVL hIt0 hItN hm hSrcZ hDB hPaths hVB hCnt hVisInf hRel hVisMin
      have hItNat : iter.toInt = (iter.toNat : Int) := i32_toInt_eq_toNat iter hIt0
      have hlt : iter.toInt < n.toInt := by omega
      let envCur := mid ++ [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
        ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      have hLkIter : Env.lookup envCur "iter" = some (.i32 iter) := by
        dsimp [envCur]; rw [lookup_append_pred hMid (by simp [isLocal])]; simp [Env.lookup]
      have hLkN : Env.lookup envCur "n" = some (.i32 n) := by
        dsimp [envCur]; rw [lookup_append_pred hMid (by simp [isLocal])]; simp [Env.lookup]
      have hDeclU : ExecStmt envCur
          (.decl .i32 "u" (some (.neg (.litI32 (BitVec.ofInt 32 1)))))
          (.normal (("u", .i32 (BitVec.ofInt 32 (-1))) :: envCur)) (2 + 1) :=
        ExecStmt.declSome (hEval := i32_neg_one_eval envCur) (hTy := rfl)
      have hDeclI : ExecStmt (("u", .i32 (BitVec.ofInt 32 (-1))) :: envCur)
          (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 0))))
          (.normal ([("i", .i32 0#32), ("u", .i32 (BitVec.ofInt 32 (-1)))] ++ mid ++
                    [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                     ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
          (1 + 1) := by
        simpa only [envCur, List.append_assoc, List.cons_append, List.nil_append] using
          (ExecStmt.declSome (env := ("u", .i32 (BitVec.ofInt 32 (-1))) :: envCur)
            (ty := .i32) (name := "i") (e := .litI32 (BitVec.ofInt 32 0)) (v := .i32 0#32) (c := 1)
            (hEval := by simp [evalExpr]) (hTy := rfl))
      obtain ⟨u, i1, costSel, hSel, hUProp, hUNeg⟩ :=
        select_u_loop_exec w dist vis n src inf iter mid i0Init hMid hn1 hnMax (by omega) (by omega)
          (BitVec.ofInt 32 (-1)) 0#32 (by decide) (by change (0 : Int) ≤ _; omega)
          (Or.inl (by decide)) (fun _ _ _ h => by change _ < 0 at h; omega)
      let envSel := [("i", .i32 i1), ("u", .i32 u)] ++ mid ++
        [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
         ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      have hPreSel : ∀ p ∈ ([("i", .i32 i1), ("u", .i32 u)] ++ mid), isLocal p.1 := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · simp at hp; rcases hp with h | h <;> simp [isLocal, h]
        · exact hMid p hp
      have hLkDistS : Env.lookup envSel "dist" = some (.arrI32 dist) := by
        rw [show envSel = ([("i", .i32 i1), ("u", .i32 u)] ++ mid) ++ [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] by simp only [envSel, List.append_assoc, List.cons_append, List.nil_append]]
        rw [lookup_append_pred hPreSel (by simp [isLocal])]; simp [Env.lookup]
      have hLkVisS : Env.lookup envSel "vis" = some (.arrI32 vis) := by
        rw [show envSel = ([("i", .i32 i1), ("u", .i32 u)] ++ mid) ++ [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] by simp only [envSel, List.append_assoc, List.cons_append, List.nil_append]]
        rw [lookup_append_pred hPreSel (by simp [isLocal])]; simp [Env.lookup]
      have hLkInfS : Env.lookup envSel "inf" = some (.i32 inf) := by
        rw [show envSel = ([("i", .i32 i1), ("u", .i32 u)] ++ mid) ++ [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] by simp only [envSel, List.append_assoc, List.cons_append, List.nil_append]]
        rw [lookup_append_pred hPreSel (by simp [isLocal])]; simp [Env.lookup]
      have hLkUS : Env.lookup envSel "u" = some (.i32 u) := by simp [envSel, Env.lookup]
      by_cases hUm1 : u.toInt = -1
      · have hEqUT := eval_i32_eq_true envSel (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))) u (BitVec.ofInt 32 (-1)) 1 2
          (by simp [evalExpr, hLkUS]) (i32_neg_one_eval envSel) (by rw [show (BitVec.ofInt 32 (-1)).toInt = -1 by decide]; exact hUm1)
        have hCondT : ∃ c, evalExpr envSel
            (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                  (.ge (.index "dist" (.var "u")) (.var "inf"))) = .ok (boolToI32 true, c) :=
          ⟨_, eval_lor_true_l hEqUT⟩
        obtain ⟨cCond, hCondT⟩ := hCondT
        have hBrk := ExecStmt.iteTrue (f := .skip) hCondT (by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]) ExecStmt.brk
        have hAllVis : ∀ (k : Nat) (hk : k < vis.length), k < n.toNat → vis[k].toInt = 1 := by
          intro k hk hkn
          rcases hVB k hk hkn with h0 | h1
          · exact False.elim (hUNeg hUm1 k hk hkn h0)
          · exact h1
        refine ⟨envSel, dist, vis, _, ExecStmt.whileTrueBroke
          (hCond := eval_i32_lt_true envCur _ _ iter n 1 1 (by simp [evalExpr, hLkIter]) (by simp [evalExpr, hLkN]) hlt)
          (hTrue := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false])
          (hBody := ExecStmt.seqBroke
            (ExecStmt.seqBroke
              (ExecStmt.seqBroke
                (ExecStmt.seqNormal (ExecStmt.seqNormal hDeclU (ExecStmt.seqNormal hDeclI hSel)) hBrk)))),
          hLkDistS, hLkVisS, hDL, hVL, hSrcZ, hDB,
          hPaths, rfl, rfl, settled_of_final hVB hVisInf (fun k hv _ hk _ => hAllVis k hv hk),
          fun p q hp hq hw hpN hqN _ => hRel p q (by omega) hp hq hw hpN hqN (hAllVis p (by omega) hpN)⟩
      · rcases hUProp.resolve_left hUm1 with ⟨hu0, huLtN, huVis0, huMin⟩
        have huNat : u.toInt = (u.toNat : Int) := i32_toInt_eq_toNat u hu0
        have huDL : u.toNat < dist.length := by omega
        have huVL : u.toNat < vis.length := by omega
        have hGetDistU : arrayGetChecked (.arrI32 dist) (.i32 u) = .ok (.i32 dist[u.toNat]) := by
          have hEq : u.toInt.toNat = u.toNat := by omega
          simp [arrayGetChecked, hu0, hEq, huDL]
        have hEvalDistU : evalExpr envSel (.index "dist" (.var "u")) = .ok (.i32 dist[u.toNat], 1 + 2) := by
          simp [evalExpr, hLkDistS, hLkUS, hGetDistU, bind, Except.bind]
        have hEqUF := eval_i32_eq_false envSel (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))) u (BitVec.ofInt 32 (-1)) 1 2
          (by simp [evalExpr, hLkUS]) (i32_neg_one_eval envSel)
          (by intro heq; apply hUm1; rw [show (BitVec.ofInt 32 (-1)).toInt = -1 by decide] at heq; exact heq)
        by_cases hGeInf : inf.toInt ≤ dist[u.toNat].toInt
        · have hGeT := eval_i32_ge_true envSel (.index "dist" (.var "u")) (.var "inf") dist[u.toNat] inf (1 + 2) 1 hEvalDistU (by simp [evalExpr, hLkInfS]) hGeInf
          have hCondT : ∃ c, evalExpr envSel
              (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                    (.ge (.index "dist" (.var "u")) (.var "inf"))) = .ok (boolToI32 true, c) :=
            ⟨_, eval_lor_true_r hEqUF hGeT⟩
          obtain ⟨cCond, hCondT⟩ := hCondT
          have hBrk := ExecStmt.iteTrue (f := .skip) hCondT (by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]) ExecStmt.brk
          have hDone : ∀ k (hv : k < vis.length) (hd : k < dist.length),
              k < n.toNat → dist[k].toInt < inf.toInt → vis[k].toInt = 1 := by
            intro k hv hd hk hfin
            rcases hVB k hv hk with h0 | h1
            · have := huMin k hv hd huDL hk h0; omega
            · exact h1
          refine ⟨envSel, dist, vis, _, ExecStmt.whileTrueBroke
            (hCond := eval_i32_lt_true envCur _ _ iter n 1 1 (by simp [evalExpr, hLkIter]) (by simp [evalExpr, hLkN]) hlt)
            (hTrue := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false])
            (hBody := ExecStmt.seqBroke
              (ExecStmt.seqBroke
                (ExecStmt.seqBroke
                  (ExecStmt.seqNormal (ExecStmt.seqNormal hDeclU (ExecStmt.seqNormal hDeclI hSel)) hBrk)))),
            hLkDistS, hLkVisS, hDL, hVL, hSrcZ, hDB, hPaths, rfl, rfl,
            settled_of_final hVB hVisInf hDone, ?_⟩
          intro p q hp hq hw hpN hqN hpLtInf
          exact hRel p q (by omega) hp hq hw hpN hqN (hDone p (by omega) hp hpN hpLtInf)
        · have hDistULtInf : dist[u.toNat].toInt < inf.toInt := by omega
          have hGeF := eval_i32_ge_false envSel (.index "dist" (.var "u")) (.var "inf") dist[u.toNat] inf (1 + 2) 1 hEvalDistU (by simp [evalExpr, hLkInfS]) hGeInf
          have hCondF : ∃ c, evalExpr envSel
              (.lor (.eq (.var "u") (.neg (.litI32 (BitVec.ofInt 32 1))))
                    (.ge (.index "dist" (.var "u")) (.var "inf"))) = .ok (boolToI32 false, c) :=
            ⟨_, eval_lor_false hEqUF hGeF⟩
          obtain ⟨cCond, hCondF⟩ := hCondF
          have hSkipBrk := ExecStmt.iteFalse (t := .brk) hCondF (by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false]) ExecStmt.skip
          let vis1 := vis.set u.toNat 1#32
          have hVL1 : vis1.length = lenVis := by simp [vis1, hVL]
          have hSetV : arraySetChecked (.arrI32 vis) (.i32 u) (.i32 1#32) = .ok (.arrI32 vis1) := by
            have hEq : u.toInt.toNat = u.toNat := by omega
            simp [arraySetChecked, hu0, hEq, huVL, vis1]
          have hUpdVis : Env.update envSel "vis" (.arrI32 vis1) =
              .ok ([("i", .i32 i1), ("u", .i32 u)] ++ mid ++
                   [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                    ("vis", .arrI32 vis1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) := by
            have hUpdRest : Env.update
                [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                 ("vis", .arrI32 vis), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] "vis" (.arrI32 vis1) =
                .ok [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                     ("vis", .arrI32 vis1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)] := by
              simp [Env.update, Val.type, Except.bind]; rfl
            have h := update_append_pred hPreSel (by simp [isLocal]) (.arrI32 vis1) hUpdRest
            simpa only [envSel, List.append_assoc, List.cons_append, List.nil_append] using h
          have hMarkVis : ExecStmt envSel
              (.arrayAssign "vis" (.var "u") (.litI32 (BitVec.ofInt 32 1)))
              (.normal ([("i", .i32 i1), ("u", .i32 u)] ++ mid ++
                        [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                         ("vis", .arrI32 vis1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
              (1 + 1 + 2) :=
            ExecStmt.arrayAssign (idx := .var "u") (ci := 1) (cr := 1)
              (hLookup := hLkVisS) (hIdx := by simp [evalExpr, hLkUS])
              (hRhs := by simp [evalExpr]) (hSet := hSetV) (hUpd := hUpdVis)
          have hDeclV : ExecStmt
              ([("i", .i32 i1), ("u", .i32 u)] ++ mid ++
               [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                ("vis", .arrI32 vis1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
              (.decl .i32 "v" (some (.litI32 (BitVec.ofInt 32 0))))
              (.normal ([] ++ [("v", .i32 0#32), ("i", .i32 i1), ("u", .i32 u)] ++ mid ++
                        [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist),
                         ("vis", .arrI32 vis1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
              (1 + 1) := by
            exact ExecStmt.declSome (v := .i32 0#32) (c := 1) (hEval := by simp [evalExpr]) (hTy := rfl)
          obtain ⟨extra', dist1, v1, costRel, hEx', hRelExec, hDL1, hDB1, hPaths1, hDistTail, hMono1, hFix1, hGeU1, hRelU⟩ :=
            relax_loop_exec w vis1 n src inf u iter i1 i0Init lenDist mid hMid hn1 hnMax hWLen (by omega) hInf1 hInfMax hWBounds hu0 huLtN
              [] dist 0#32 (fun _ h => by simp at h) hDL (by decide) (by change (0 : Int) ≤ _; omega)
              (fun hu => ⟨(hDB u.toNat huDL (by omega)).1, hDistULtInf⟩)
              hDB hPaths (fun _ _ _ _ h => by change _ < 0 at h; omega)
          let iter1 : I32 := BitVec.ofInt 32 (iter.toInt + 1)
          have hiter1_toInt : iter1.toInt = iter.toInt + 1 := ofInt_toInt_eq _ (by omega) (by omega)
          have hiter1_nat : iter1.toInt = (iter1.toNat : Int) := i32_toInt_eq_toNat iter1 (by omega)
          have hAddIter : i32AddChecked iter 1#32 = .ok (.i32 iter1) := by
            have h1 : (1#32 : I32).toInt = 1 := by decide
            simpa [iter1, h1] using i32_add_ok iter 1#32 (by omega) (by omega)
          let mid1 : Env := extra' ++ [("v", .i32 v1), ("i", .i32 i1), ("u", .i32 u)] ++ mid
          have hMid1 : ∀ p ∈ mid1, isLocal p.1 := by
            intro p hp
            rcases List.mem_append.mp hp with hp | hp
            · rcases List.mem_append.mp hp with hp | hp
              · right; right; right; exact hEx' p hp
              · simp at hp; rcases hp with h | h | h <;> simp [isLocal, h]
            · exact hMid p hp
          have hLkIter1 : Env.lookup (mid1 ++ [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w),
              ("dist", .arrI32 dist1), ("vis", .arrI32 vis1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) "iter" = some (.i32 iter) := by
            rw [lookup_append_pred hMid1 (by simp [isLocal])]; simp [Env.lookup]
          have hUpdIter1 : Env.update (mid1 ++ [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w),
              ("dist", .arrI32 dist1), ("vis", .arrI32 vis1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) "iter" (.i32 iter1) =
              .ok (mid1 ++ [("iter", .i32 iter1), ("i", .i32 i0Init), ("w", .arrI32 w),
                   ("dist", .arrI32 dist1), ("vis", .arrI32 vis1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) :=
            update_append_pred hMid1 (by simp [isLocal]) _
              (by simp [Env.update, Val.type, bind, Except.bind, show (CType.i32 == CType.i32) = true by rfl])
          have hStepIter : ExecStmt
              (mid1 ++ [("iter", .i32 iter), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist1),
                        ("vis", .arrI32 vis1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
              (.assign "iter" (.add (.var "iter") (.litI32 (BitVec.ofInt 32 1))))
              (.normal (mid1 ++ [("iter", .i32 iter1), ("i", .i32 i0Init), ("w", .arrI32 w), ("dist", .arrI32 dist1),
                                 ("vis", .arrI32 vis1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
              (1 + 1 + 1 + 1) :=
            ExecStmt.assign (v := .i32 iter1)
              (hEval := by simp only [evalExpr, hLkIter1, evalBinOpAll, bind, Except.bind]; rw [show BitVec.ofInt 32 1 = 1#32 by rfl, hAddIter])
              (hUpd := hUpdIter1)
          have hSrcZ1 : ∀ h : src.toNat < dist1.length, dist1[src.toNat].toInt = 0 := by
            intro h
            have hs1 := hMono1 src.toNat h (by omega)
            have hs0 := hSrcZ (by omega)
            have hsn := (hDB1 src.toNat h (by have := i32_toInt_eq_toNat src hSrc0; omega)).1
            omega
          have hVB1 : ∀ (k : Nat) (hk : k < vis1.length), k < n.toNat → vis1[k].toInt = 0 ∨ vis1[k].toInt = 1 := by
            intro k hk hkn
            by_cases hkeq : u.toNat = k
            · subst hkeq; right; simp [vis1, List.getElem_set_self]
            · rw [show vis1[k] = vis[k] from List.getElem_set_ne (by omega) _]
              exact hVB k (by simpa [vis1] using hk) hkn
          have hCnt1 : visCount vis1 n.toNat = iter1.toNat := by
            rw [visCount_set_one vis u.toNat huVL (huVis0 huVL) n.toNat (by omega), hCnt]; omega
          have hDistU_eq : ∀ (hu1 : u.toNat < dist1.length), dist1[u.toNat].toInt = dist[u.toNat].toInt :=
            fun hu1 => hFix1 u.toNat hu1 huDL huDL (Int.le_refl _)
          have hVisInf1 : ∀ (p : Nat) (hpv : p < vis1.length) (hpd : p < dist1.length),
              p < n.toNat → vis1[p].toInt = 1 → dist1[p].toInt < inf.toInt := by
            intro p hpv hpd hpN hvp
            by_cases hpeq : u.toNat = p
            · subst hpeq; rw [hDistU_eq hpd]; exact hDistULtInf
            · rw [show vis1[p] = vis[p] from List.getElem_set_ne (by omega) _] at hvp
              have hle := hMono1 p hpd (by omega)
              have hinf := hVisInf p (by omega) (by omega) hpN hvp
              omega
          have hRel1 : ∀ (p q : Nat) (hpv : p < vis1.length) (hpd : p < dist1.length) (hqd : q < dist1.length)
              (hw : p * n.toNat + q < w.length),
              p < n.toNat → q < n.toNat → vis1[p].toInt = 1 →
              dist1[q].toInt ≤ dist1[p].toInt + w[p * n.toNat + q].toInt := by
            intro p q hpv hpd hqd hw hpN hqN hvp
            by_cases hpeq : u.toNat = p
            · subst hpeq; exact hRelU q hqd hpd hw hqN
            · rw [show vis1[p] = vis[p] from List.getElem_set_ne (by omega) _] at hvp
              have hdistP_le_U : dist[p].toInt ≤ dist[u.toNat].toInt :=
                hVisMin p u.toNat (by omega) huVL (by omega) huDL hpN (by omega) hvp (huVis0 huVL)
              have hdistP_eq : dist1[p].toInt = dist[p].toInt := hFix1 p hpd (by omega) huDL hdistP_le_U
              rw [hdistP_eq]
              have hq_mono := hMono1 q hqd (by omega)
              have hprev := hRel p q (by omega) (by omega) (by omega) hw hpN hqN hvp
              omega
          have hVisMin1 : ∀ (p q : Nat) (hpv : p < vis1.length) (hqv : q < vis1.length)
              (hpd : p < dist1.length) (hqd : q < dist1.length),
              p < n.toNat → q < n.toNat → vis1[p].toInt = 1 → vis1[q].toInt = 0 →
              dist1[p].toInt ≤ dist1[q].toInt := by
            intro p q hpv hqv hpd hqd hpN hqN hvp hvq
            have hquNe : u.toNat ≠ q := by intro heq; subst heq; simp [vis1, List.getElem_set_self] at hvq
            rw [show vis1[q] = vis[q] from List.getElem_set_ne (by omega) _] at hvq
            have hq_ge_u : dist[u.toNat].toInt ≤ dist1[q].toInt :=
              hGeU1 q hqd (by omega) huDL (huMin q (by omega) (by omega) huDL hqN hvq)
            by_cases hpeq : u.toNat = p
            · subst hpeq; rw [hDistU_eq hpd]; exact hq_ge_u
            · rw [show vis1[p] = vis[p] from List.getElem_set_ne (by omega) _] at hvp
              have hdistP_le_U : dist[p].toInt ≤ dist[u.toNat].toInt :=
                hVisMin p u.toNat (by omega) huVL (by omega) huDL hpN (by omega) hvp (huVis0 huVL)
              rw [hFix1 p hpd (by omega) huDL hdistP_le_U]; omega
          obtain ⟨envOut, dist', vis', costRest, hRest, hLkDO, hLkVO, hDLO, hVLO, hSrcO, hDBO,
              hPathsO, hDT, hVT, hSettled, hRelO⟩ :=
            ih mid1 dist1 vis1 iter1 hMid1 hDL1 hVL1 (by omega) (by omega) (by omega)
              hSrcZ1 hDB1 hPaths1 hVB1 hCnt1 hVisInf1 hRel1 hVisMin1
          exact ⟨envOut, dist', vis', _, ExecStmt.whileTrueNormal
            (hCond := eval_i32_lt_true envCur _ _ iter n 1 1 (by simp [evalExpr, hLkIter]) (by simp [evalExpr, hLkN]) hlt)
            (hTrue := by simp [Val.isTruthy, boolToI32, isTruthy_bool_true, isTruthy_bool_false])
            (hBody := ExecStmt.seqNormal
              (ExecStmt.seqNormal
                (ExecStmt.seqNormal
                  (ExecStmt.seqNormal (ExecStmt.seqNormal hDeclU (ExecStmt.seqNormal hDeclI hSel)) hSkipBrk)
                  hMarkVis)
                (ExecStmt.seqNormal hDeclV hRelExec))
              hStepIter)
            (hRest := hRest),
            hLkDO, hLkVO, hDLO, hVLO, hSrcO, hDBO, hPathsO, hDT.trans hDistTail,
            hVT.trans (List.drop_set_of_lt (by omega)), hSettled, hRelO⟩
  exact hMeas (n.toInt - iter.toInt).toNat mid dist vis iter hMid hDL hVL hIt0 hItN rfl
    hSrcZ hDB hPaths hVB hCnt hVisInf hRel hVisMin

end C2Prop.Proof

open C2Prop C2Prop.Proof in
theorem verified : C2Prop.Generated.obligation := by
  intro w dist vis n src inf hPre
  rcases hPre with ⟨hn1, hnMax, hWLen, hDistLen, hVisLen, hSrc0, hSrcN, hInf1, hInfMax, hWBounds⟩
  have hnNat : n.toInt = (n.toNat : Int) := i32_toInt_eq_toNat n (by omega)
  have hSrcNat : src.toInt = (src.toNat : Int) := i32_toInt_eq_toNat src hSrc0
  have hDeclI : ExecStmt
      [("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis),
       ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 0))))
      (.normal [("i", .i32 0#32), ("w", .arrI32 w), ("dist", .arrI32 dist), ("vis", .arrI32 vis),
                ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
      (1 + 1) := ExecStmt.declSome (hEval := by simp [evalExpr]) (hTy := rfl)
  obtain ⟨dist1, vis1, i0, costInit, hInit, hDL1, hVL1, hTailD, hTailV, hD1, hV1⟩ :=
    init_loop_exec w n src inf dist.length vis.length hn1 hnMax hDistLen hVisLen dist vis 0#32
      (by decide) (by change (0 : Int) ≤ _; omega) rfl rfl
      (fun _ _ h => by change _ < 0 at h; omega)
      (fun _ _ h => by change _ < 0 at h; omega)
  let dist2 := dist1.set src.toNat 0#32
  have hDL2 : dist2.length = dist.length := by simp [dist2, hDL1]
  have hSrcDL1 : src.toNat < dist1.length := by omega
  have hSetSrc : arraySetChecked (.arrI32 dist1) (.i32 src) (.i32 0#32) = .ok (.arrI32 dist2) := by
    have hEq : src.toInt.toNat = src.toNat := by omega
    simp [arraySetChecked, hSrc0, hEq, hSrcDL1, dist2]
  have hAsgnSrc : ExecStmt
      [("i", .i32 i0), ("w", .arrI32 w), ("dist", .arrI32 dist1), ("vis", .arrI32 vis1),
       ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      (.arrayAssign "dist" (.var "src") (.litI32 (BitVec.ofInt 32 0)))
      (.normal [("i", .i32 i0), ("w", .arrI32 w), ("dist", .arrI32 dist2), ("vis", .arrI32 vis1),
                ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
      (1 + 1 + 2) :=
    ExecStmt.arrayAssign (idx := .var "src") (ci := 1) (cr := 1)
      (hLookup := by simp [Env.lookup]) (hIdx := by simp [evalExpr, Env.lookup])
      (hRhs := by simp [evalExpr]) (hSet := hSetSrc)
      (hUpd := by simp [Env.update, Val.type, bind, Except.bind, show (CType.arrI32 == CType.arrI32) = true by rfl])
  have hDeclIter : ExecStmt
      [("i", .i32 i0), ("w", .arrI32 w), ("dist", .arrI32 dist2), ("vis", .arrI32 vis1),
       ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      (.decl .i32 "iter" (some (.litI32 (BitVec.ofInt 32 0))))
      (.normal ([] ++ [("iter", .i32 0#32), ("i", .i32 i0), ("w", .arrI32 w), ("dist", .arrI32 dist2),
                       ("vis", .arrI32 vis1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]))
      (1 + 1) := ExecStmt.declSome (hEval := by simp [evalExpr]) (hTy := rfl)
  have hDB2 : ∀ (k : Nat) (hk : k < dist2.length), k < n.toNat → 0 ≤ dist2[k].toInt ∧ dist2[k].toInt ≤ inf.toInt := by
    intro k hk hkn
    by_cases hkeq : src.toNat = k
    · subst hkeq; simp [dist2, List.getElem_set_self]; omega
    · rw [show dist2[k] = dist1[k] from List.getElem_set_ne (by omega) _]
      rw [hD1 k (by omega) hkn]; omega
  have hVB1 : ∀ (k : Nat) (hk : k < vis1.length), k < n.toNat → vis1[k].toInt = 0 ∨ vis1[k].toInt = 1 :=
    fun k hk hkn => Or.inl (hV1 k hk hkn)
  have hCnt0 : visCount vis1 n.toNat = (0#32 : I32).toNat :=
    visCount_eq_zero_of_all_zero vis1 n.toNat hV1
  have hPaths2 : Dijkstra.Realized w n.toNat src.toNat inf.toInt dist2 := by
    intro v hv hn hlt
    by_cases heq : src.toNat = v
    · subst v
      simp only [dist2, List.getElem_set_self, BitVec.toInt_zero]
      exact .start
    · have hd : v < dist1.length := by omega
      rw [show dist2[v] = dist1[v] from List.getElem_set_ne heq _, hD1 v hd hn] at hlt
      omega
  obtain ⟨envOut, dist', vis', costOuter, hOuter, hLkDO, hLkVO, hDLO, hVLO, hSrcO, hDBO,
      hPathsO, hDT, hVT, hSettled, hRelO⟩ :=
    outer_loop_exec w n src inf i0 dist.length vis.length hn1 hnMax hWLen hDistLen hVisLen hSrc0 hSrcN hInf1 hInfMax hWBounds
      [] dist2 vis1 0#32 (fun _ h => by simp at h) hDL2 hVL1
      (by decide) (by change (0 : Int) ≤ _; omega)
      (fun h => by simp [dist2, List.getElem_set_self])
      hDB2 hPaths2 hVB1 hCnt0
      (fun p hpv _ hpN hp1 => False.elim (by have := hV1 p hpv hpN; omega))
      (fun p _ hpv _ _ _ hpN _ hp1 => False.elim (by have := hV1 p hpv hpN; omega))
      (fun p _ hpv _ _ _ hpN _ hp1 _ => False.elim (by have := hV1 p hpv hpN; omega))
  exact ⟨envOut, _, ExecVoid.normalEnd rfl rfl
    (ExecStmt.seqNormal (ExecStmt.seqNormal (ExecStmt.seqNormal hDeclI hInit) hAsgnSrc)
      (ExecStmt.seqNormal hDeclIter hOuter)),
    dist', vis', hLkDO, hLkVO, hDLO, hVLO, hSrcO, hDBO, hRelO, hPathsO,
    optimal_of_relaxed (by omega) hSrcO hDBO hRelO, hSettled,
    hDT.trans ((List.drop_set_of_lt (by omega)).trans hTailD), hVT.trans hTailV⟩

