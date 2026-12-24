import C2Prop
import Spec
import Generated

private def initBody : C2Prop.CStmt :=
  .seq (.arrayAssign "dist" (.var "i") (.var "inf"))
       (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))

private def initLoop : C2Prop.CStmt :=
  .whileLoop (.lt (.var "i") (.var "n")) initBody

private def relaxCond : C2Prop.CExpr :=
  .land (.lt (.index "dist" (.var "u")) (.var "inf"))
        (.lt (.add (.index "dist" (.var "u")) (.var "w")) (.index "dist" (.var "v")))

private def innerBody : C2Prop.CStmt :=
  .seq (.seq (.seq (.seq
    (.decl .i32 "u" (some (.index "eu" (.var "e"))))
    (.decl .i32 "v" (some (.index "ev" (.var "e")))))
    (.decl .i32 "w" (some (.index "ew" (.var "e")))))
    (.ite relaxCond
      (.arrayAssign "dist" (.var "v") (.add (.index "dist" (.var "u")) (.var "w")))
      .skip))
    (.assign "e" (.add (.var "e") (.litI32 (BitVec.ofInt 32 1))))

private def innerLoop : C2Prop.CStmt :=
  .whileLoop (.lt (.var "e") (.var "m")) innerBody

private def outerBody : C2Prop.CStmt :=
  .seq (.seq
    (.decl .i32 "e" (some (.litI32 (BitVec.ofInt 32 0))))
    innerLoop)
    (.assign "iter" (.add (.var "iter") (.litI32 (BitVec.ofInt 32 1))))

private def outerLoop : C2Prop.CStmt :=
  .whileLoop (.lt (.var "iter") (.sub (.var "n") (.litI32 (BitVec.ofInt 32 1)))) outerBody

/-! ## Environment prefix helpers -/

private def isUVW (k : String) : Prop :=
  k = "u" ∨ k = "v" ∨ k = "w"

private def isEUVW (k : String) : Prop :=
  k = "e" ∨ k = "u" ∨ k = "v" ∨ k = "w"

private def onlyUVW (p : C2Prop.Env) : Prop :=
  ∀ kv ∈ p, isUVW kv.1

private def onlyEUVW (p : C2Prop.Env) : Prop :=
  ∀ kv ∈ p, isEUVW kv.1

private theorem onlyUVW_to_onlyEUVW {p : C2Prop.Env} (hp : onlyUVW p) : onlyEUVW p :=
  fun kv hkv => Or.inr (hp kv hkv)

private theorem lookup_append_of_onlyUVW {p : C2Prop.Env} {k : String}
    (hp : onlyUVW p) (hNot : ¬ isUVW k) (rest : C2Prop.Env) :
    (p ++ rest).lookup k = rest.lookup k := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
      have hkv : isUVW kv.1 := hp kv (by simp)
      have hne : (kv.1 == k) = false := beq_false_of_ne (fun h => hNot (h ▸ hkv))
      simp only [List.cons_append, C2Prop.Env.lookup, hne, Bool.false_eq_true, ite_false]
      exact ih (fun x hx => hp x (by simp [hx]))

private theorem update_append_of_onlyUVW {p : C2Prop.Env} {k : String} {v : C2Prop.Val}
    (hp : onlyUVW p) (hNot : ¬ isUVW k) (rest rest' : C2Prop.Env)
    (h : rest.update k v = .ok rest') :
    (p ++ rest).update k v = .ok (p ++ rest') := by
  induction p with
  | nil => exact h
  | cons kv tl ih =>
      have hkv : isUVW kv.1 := hp kv (by simp)
      have hne : (kv.1 == k) = false := beq_false_of_ne (fun h' => hNot (h' ▸ hkv))
      simp only [List.cons_append, C2Prop.Env.update, hne, Bool.false_eq_true, ite_false]
      rw [ih (fun x hx => hp x (by simp [hx]))]
      rfl

private theorem lookup_append_of_onlyEUVW {p : C2Prop.Env} {k : String}
    (hp : onlyEUVW p) (hNot : ¬ isEUVW k) (rest : C2Prop.Env) :
    (p ++ rest).lookup k = rest.lookup k := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
      have hkv : isEUVW kv.1 := hp kv (by simp)
      have hne : (kv.1 == k) = false := beq_false_of_ne (fun h => hNot (h ▸ hkv))
      simp only [List.cons_append, C2Prop.Env.lookup, hne, Bool.false_eq_true, ite_false]
      exact ih (fun x hx => hp x (by simp [hx]))

private theorem update_append_of_onlyEUVW {p : C2Prop.Env} {k : String} {v : C2Prop.Val}
    (hp : onlyEUVW p) (hNot : ¬ isEUVW k) (rest rest' : C2Prop.Env)
    (h : rest.update k v = .ok rest') :
    (p ++ rest).update k v = .ok (p ++ rest') := by
  induction p with
  | nil => exact h
  | cons kv tl ih =>
      have hkv : isEUVW kv.1 := hp kv (by simp)
      have hne : (kv.1 == k) = false := beq_false_of_ne (fun h' => hNot (h' ▸ hkv))
      simp only [List.cons_append, C2Prop.Env.update, hne, Bool.false_eq_true, ite_false]
      rw [ih (fun x hx => hp x (by simp [hx]))]
      rfl

private theorem not_isUVW {k : String}
    (h : k = "e" ∨ k = "iter" ∨ k = "i" ∨ k = "eu" ∨ k = "ev" ∨ k = "ew" ∨ k = "m" ∨ k = "dist" ∨ k = "n" ∨ k = "src" ∨ k = "inf") :
    ¬ isUVW k := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [isUVW]

private theorem not_isEUVW {k : String}
    (h : k = "iter" ∨ k = "i" ∨ k = "eu" ∨ k = "ev" ∨ k = "ew" ∨ k = "m" ∨ k = "dist" ∨ k = "n" ∨ k = "src" ∨ k = "inf") :
    ¬ isEUVW k := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [isEUVW]

/-! ## Init loop: set dist[0..n-1] = inf -/

private theorem initLoop_correct (eu ev ew : List C2Prop.I32) (m : C2Prop.I32)
    (dist0 : List C2Prop.I32) (n src inf : C2Prop.I32)
    (hNLo : 1 ≤ n.toInt) (hNHi : n.toInt ≤ dist0.length)
    (k : Nat) (dist : List C2Prop.I32) (i : C2Prop.I32)
    (hLen : dist.length = dist0.length)
    (hILo : 0 ≤ i.toInt)
    (hSet : ∀ (x : Nat) (hx : x < dist.length), x < i.toNat → dist[x] = inf)
    (hTail : ∀ (x : Nat) (h1 : x < dist.length) (h2 : x < dist0.length),
      n.toNat ≤ x → dist[x] = dist0[x])
    (hk : i.toNat + k = n.toNat) :
    ∃ (dist' : List C2Prop.I32) (cost : Nat),
      C2Prop.ExecStmt
        [("i", .i32 i), ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
         ("m", .i32 m), ("dist", .arrI32 dist), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
        initLoop
        (.normal [("i", .i32 n), ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
                  ("m", .i32 m), ("dist", .arrI32 dist'), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)])
        cost ∧
      dist'.length = dist0.length ∧
      (∀ (x : Nat) (hx : x < dist'.length), x < n.toNat → dist'[x] = inf) ∧
      (∀ (x : Nat) (h1 : x < dist'.length) (h2 : x < dist0.length),
        n.toNat ≤ x → dist'[x] = dist0[x]) ∧
      cost = 12 * k + 4 := by
  induction k generalizing dist i with
  | zero =>
      have hin : i = n := BitVec.eq_of_toNat_eq (by omega)
      subst hin
      refine ⟨dist, 4, ?_, hLen, hSet, hTail, rfl⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, bind, Except.bind]
      · decide
  | succ k ih =>
      have hNtoNat : n.toInt = (n.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond n; have := n.isLt; omega
      have hItoNat : i.toInt = (i.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond i; have := i.isLt; omega
      have hILt : i.toInt < n.toInt := by omega
      have hILtLen : i.toInt.toNat < dist.length := by omega
      let dist1 := dist.set i.toInt.toNat inf
      have hSetDist : C2Prop.arraySetChecked (.arrI32 dist) (.i32 i) (.i32 inf) = .ok (.arrI32 dist1) := by
        simp [C2Prop.arraySetChecked, hILo, hILtLen, dist1]
      have hAssignDist : C2Prop.ExecStmt
          [("i", .i32 i), ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
           ("m", .i32 m), ("dist", .arrI32 dist), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
          (.arrayAssign "dist" (.var "i") (.var "inf"))
          (.normal [("i", .i32 i), ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
                    ("m", .i32 m), ("dist", .arrI32 dist1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) 4 := by
        apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 dist) (idxVal := .i32 i)
          (rhsVal := .i32 inf) (arrVal' := .arrI32 dist1) (ci := 1) (cr := 1)
        · simp [C2Prop.Env.lookup]
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup]
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup]
        · exact hSetDist
        · rfl
      have hNLe : n.toInt ≤ 2147483647 := C2Prop.i32_toInt_le n
      have hI1Range : C2Prop.inI32Range (i.toInt + 1) = true :=
        C2Prop.inI32Range_of_bounds (by omega) (by omega)
      let i1 : C2Prop.I32 := BitVec.ofInt 32 (i.toInt + 1)
      have hI1Int : i1.toInt = i.toInt + 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
      have hI1Nat : i1.toNat = i.toNat + 1 := by
        have := BitVec.toInt_eq_toNat_cond i1; have := i1.isLt; omega
      have hAddI : C2Prop.i32AddChecked i (1#32) = .ok (.i32 i1) := by
        simp [C2Prop.i32AddChecked, hI1Range, i1]
      have hIncI : C2Prop.ExecStmt
          [("i", .i32 i), ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
           ("m", .i32 m), ("dist", .arrI32 dist1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
          (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))
          (.normal [("i", .i32 i1), ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
                    ("m", .i32 m), ("dist", .arrI32 dist1), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) 4 := by
        apply C2Prop.ExecStmt.assign (v := .i32 i1) (c := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp, hAddI, bind, Except.bind]
        · rfl
      have hSet1 : ∀ (x : Nat) (hx : x < dist1.length), x < i1.toNat → dist1[x] = inf := by
        intro x hx hxi
        have hxiNat : i.toInt.toNat = i.toNat := by omega
        by_cases heq : x = i.toNat
        · subst heq; simp [dist1, hxiNat]
        · simp only [dist1, hxiNat]
          rw [List.getElem_set_ne (by omega)]
          exact hSet x (by simpa [dist1] using hx) (by omega)
      have hTail1 : ∀ (x : Nat) (h1 : x < dist1.length) (h2 : x < dist0.length),
          n.toNat ≤ x → dist1[x] = dist0[x] := by
        intro x h1 h2 hxn
        simp only [dist1]
        rw [List.getElem_set_ne (by omega)]
        exact hTail x (by simpa [dist1] using h1) h2 hxn
      obtain ⟨dist', cRest, hRest, hLen', hSet', hTail', hCostRest⟩ :=
        ih dist1 i1 (by simp [dist1, hLen]) (by omega) hSet1 hTail1 (by omega)
      refine ⟨dist', 3 + (4 + 4) + cRest + 1, ?_, hLen', hSet', hTail', by omega⟩
      unfold initLoop
      apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 4 + 4)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32, hILt, bind, Except.bind]
      · decide
      · exact C2Prop.ExecStmt.seqNormal hAssignDist hIncI
      · exact hRest

/-! ## Inner edge-relaxation loop -/

private theorem innerLoop_correct (eu ev ew : List C2Prop.I32) (m : C2Prop.I32)
    (dist0 dStart : List C2Prop.I32) (n src inf : C2Prop.I32)
    (hPre : bellman_fordPre eu ev ew m dist0 n src inf)
    (hStartLen : dStart.length = dist0.length)
    (k : Nat) (p : C2Prop.Env) (hp : onlyUVW p)
    (pOuter : C2Prop.Env) (hpOuter : onlyEUVW pOuter)
    (iter : C2Prop.I32) (iVar : C2Prop.I32)
    (dist : List C2Prop.I32) (e : C2Prop.I32)
    (hLen : dist.length = dist0.length)
    (hELo : 0 ≤ e.toInt)
    (hBnd : ∀ (x : Nat) (hx : x < dist.length), x < n.toNat → 0 ≤ dist[x].toInt ∧ dist[x].toInt ≤ inf.toInt)
    (hMono : ∀ (x : Nat) (h1 : x < dist.length) (h2 : x < dStart.length),
      x < n.toNat → dist[x].toInt ≤ dStart[x].toInt)
    (hSound : ∀ (x : Nat) (hx : x < dist.length),
      x < n.toNat → dist[x].toInt < inf.toInt →
      HasWalk eu ev ew m.toNat src.toNat x dist[x].toInt)
    (hTri : ∀ (e' : Nat) (heu : e' < eu.length) (hev : e' < ev.length) (hew : e' < ew.length),
      e' < e.toNat →
      ∀ (hu : eu[e'].toNat < dStart.length) (hv : ev[e'].toNat < dist.length),
        dStart[eu[e'].toNat].toInt < inf.toInt →
        dist[ev[e'].toNat].toInt ≤ dStart[eu[e'].toNat].toInt + ew[e'].toInt)
    (hTail : ∀ (x : Nat) (h1 : x < dist.length) (h2 : x < dist0.length),
      n.toNat ≤ x → dist[x] = dist0[x])
    (hk : e.toNat + k = m.toNat) :
    ∃ (p' : C2Prop.Env) (dist' : List C2Prop.I32) (cost : Nat),
      C2Prop.ExecStmt
        (p ++ [("e", .i32 e)] ++ pOuter ++
          [("iter", .i32 iter), ("i", .i32 iVar),
           ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
           ("m", .i32 m), ("dist", .arrI32 dist), ("n", .i32 n),
           ("src", .i32 src), ("inf", .i32 inf)])
        innerLoop
        (.normal (p' ++ [("e", .i32 m)] ++ pOuter ++
          [("iter", .i32 iter), ("i", .i32 iVar),
           ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
           ("m", .i32 m), ("dist", .arrI32 dist'), ("n", .i32 n),
           ("src", .i32 src), ("inf", .i32 inf)]))
        cost ∧
      onlyUVW p' ∧
      dist'.length = dist0.length ∧
      (∀ (x : Nat) (hx : x < dist'.length), x < n.toNat → 0 ≤ dist'[x].toInt ∧ dist'[x].toInt ≤ inf.toInt) ∧
      (∀ (x : Nat) (h1 : x < dist'.length) (h2 : x < dStart.length),
        x < n.toNat → dist'[x].toInt ≤ dStart[x].toInt) ∧
      (∀ (x : Nat) (hx : x < dist'.length),
        x < n.toNat → dist'[x].toInt < inf.toInt →
        HasWalk eu ev ew m.toNat src.toNat x dist'[x].toInt) ∧
      (∀ (e' : Nat) (heu : e' < eu.length) (hev : e' < ev.length) (hew : e' < ew.length),
        e' < m.toNat →
        ∀ (hu : eu[e'].toNat < dStart.length) (hv : ev[e'].toNat < dist'.length),
          dStart[eu[e'].toNat].toInt < inf.toInt →
          dist'[ev[e'].toNat].toInt ≤ dStart[eu[e'].toNat].toInt + ew[e'].toInt) ∧
      (∀ (x : Nat) (h1 : x < dist'.length) (h2 : x < dist0.length),
        n.toNat ≤ x → dist'[x] = dist0[x]) ∧
      cost ≤ 44 * k + 4 := by
  rcases hPre with ⟨hNLo, hNHi, hSrcLo, hSrcLt, hMLo, hMEu, hMEv, hMEw, hInfPos, hInfMax, hEdges⟩
  have hNtoNat : n.toInt = (n.toNat : Int) := by
    have := BitVec.toInt_eq_toNat_cond n; have := n.isLt; omega
  have hMtoNat : m.toInt = (m.toNat : Int) := by
    have := BitVec.toInt_eq_toNat_cond m; have := m.isLt; omega
  induction k generalizing p dist e with
  | zero =>
      have hem : e = m := BitVec.eq_of_toNat_eq (by omega)
      subst hem
      refine ⟨p, dist, 4, ?_, hp, hLen, hBnd, hMono, hSound, hTri, hTail, by omega⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 3)
      · have hE : (p ++ [("e", C2Prop.Val.i32 e)] ++ pOuter ++
            [("iter", C2Prop.Val.i32 iter), ("i", C2Prop.Val.i32 iVar),
             ("eu", C2Prop.Val.arrI32 eu), ("ev", C2Prop.Val.arrI32 ev), ("ew", C2Prop.Val.arrI32 ew),
             ("m", C2Prop.Val.i32 e), ("dist", C2Prop.Val.arrI32 dist), ("n", C2Prop.Val.i32 n),
             ("src", C2Prop.Val.i32 src), ("inf", C2Prop.Val.i32 inf)]).lookup "e" = some (C2Prop.Val.i32 e) := by
          rw [List.append_assoc, List.append_assoc, lookup_append_of_onlyUVW hp (not_isUVW (by simp))]
          simp [C2Prop.Env.lookup]
        have hM : (p ++ [("e", C2Prop.Val.i32 e)] ++ pOuter ++
            [("iter", C2Prop.Val.i32 iter), ("i", C2Prop.Val.i32 iVar),
             ("eu", C2Prop.Val.arrI32 eu), ("ev", C2Prop.Val.arrI32 ev), ("ew", C2Prop.Val.arrI32 ew),
             ("m", C2Prop.Val.i32 e), ("dist", C2Prop.Val.arrI32 dist), ("n", C2Prop.Val.i32 n),
             ("src", C2Prop.Val.i32 src), ("inf", C2Prop.Val.i32 inf)]).lookup "m" = some (C2Prop.Val.i32 e) := by
          rw [List.append_assoc, List.append_assoc, lookup_append_of_onlyUVW hp (not_isUVW (by simp))]
          simp only [List.cons_append, List.nil_append, C2Prop.Env.lookup]
          rw [show ("e" == "m") = false by decide]
          simp only [Bool.false_eq_true, ite_false]
          rw [lookup_append_of_onlyEUVW hpOuter (not_isEUVW (by simp))]
          simp [C2Prop.Env.lookup]
        dsimp only [C2Prop.evalExpr, bind, Except.bind]; rw [hE, hM]; simp [C2Prop.evalCmpOp, C2Prop.boolToI32]
      · decide
  | succ k ih =>
      have hEtoNat : e.toInt = (e.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond e; have := e.isLt; omega
      have hELt : e.toInt < m.toInt := by omega
      have hENatLt : e.toNat < m.toNat := by omega
      have hEEu : e.toNat < eu.length := by omega
      have hEEv : e.toNat < ev.length := by omega
      have hEEw : e.toNat < ew.length := by omega
      have hEdge := hEdges e.toNat hEEu hEEv hEEw hENatLt
      rcases hEdge with ⟨hULo, hULt, hVLo, hVLt, hWLo, hInfWMax⟩
      let u := eu[e.toNat]
      let v := ev[e.toNat]
      let w := ew[e.toNat]
      change 0 ≤ u.toInt at hULo
      change u.toInt < n.toInt at hULt
      change 0 ≤ v.toInt at hVLo
      change v.toInt < n.toInt at hVLt
      change 0 ≤ w.toInt at hWLo
      change inf.toInt + w.toInt ≤ 2147483647 at hInfWMax
      have hENatEq : e.toInt.toNat = e.toNat := by omega
      have hGetU : C2Prop.arrayGetChecked (.arrI32 eu) (.i32 e) = .ok (.i32 u) := by
        simp [C2Prop.arrayGetChecked, hELo, hENatEq, hEEu, u]
      have hGetV : C2Prop.arrayGetChecked (.arrI32 ev) (.i32 e) = .ok (.i32 v) := by
        simp [C2Prop.arrayGetChecked, hELo, hENatEq, hEEv, v]
      have hGetW : C2Prop.arrayGetChecked (.arrI32 ew) (.i32 e) = .ok (.i32 w) := by
        simp [C2Prop.arrayGetChecked, hELo, hENatEq, hEEw, w]
      have hUNatEq : u.toInt.toNat = u.toNat := by
        have := BitVec.toInt_eq_toNat_cond u; have := u.isLt; omega
      have hVNatEq : v.toInt.toNat = v.toNat := by
        have := BitVec.toInt_eq_toNat_cond v; have := v.isLt; omega
      have hUNatLtN : u.toNat < n.toNat := by
        have := BitVec.toInt_eq_toNat_cond u; have := u.isLt; omega
      have hVNatLtN : v.toNat < n.toNat := by
        have := BitVec.toInt_eq_toNat_cond v; have := v.isLt; omega
      have hULtDist : u.toNat < dist.length := by omega
      have hVLtDist : v.toNat < dist.length := by omega
      have hULtStart : u.toNat < dStart.length := by omega
      have hGetDU : C2Prop.arrayGetChecked (.arrI32 dist) (.i32 u) = .ok (.i32 dist[u.toNat]) := by
        simp [C2Prop.arrayGetChecked, hULo, hUNatEq, hULtDist]
      have hGetDV : C2Prop.arrayGetChecked (.arrI32 dist) (.i32 v) = .ok (.i32 dist[v.toNat]) := by
        simp [C2Prop.arrayGetChecked, hVLo, hVNatEq, hVLtDist]
      let du := dist[u.toNat]
      let dv := dist[v.toNat]
      have hDUBnd : 0 ≤ du.toInt ∧ du.toInt ≤ inf.toInt := hBnd u.toNat hULtDist hUNatLtN
      have hDVBnd : 0 ≤ dv.toInt ∧ dv.toInt ≤ inf.toInt := hBnd v.toNat hVLtDist hVNatLtN
      let p1 : C2Prop.Env := ("w", .i32 w) :: ("v", .i32 v) :: ("u", .i32 u) :: p
      have hp1 : onlyUVW p1 := fun kv hkv => by
        simp [p1] at hkv
        rcases hkv with rfl|rfl|rfl|h
        · simp [isUVW]
        · simp [isUVW]
        · simp [isUVW]
        · exact hp kv h
      have hMLe : m.toInt ≤ 2147483647 := C2Prop.i32_toInt_le m
      have hE1Range : C2Prop.inI32Range (e.toInt + 1) = true :=
        C2Prop.inI32Range_of_bounds (by omega) (by omega)
      let e1 : C2Prop.I32 := BitVec.ofInt 32 (e.toInt + 1)
      have hE1Int : e1.toInt = e.toInt + 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
      have hE1Nat : e1.toNat = e.toNat + 1 := by
        have := BitVec.toInt_eq_toNat_cond e1; have := e1.isLt; omega
      have hAddE : C2Prop.i32AddChecked e (1#32) = .ok (.i32 e1) := by
        simp [C2Prop.i32AddChecked, hE1Range, e1]
      let restOf (d : List C2Prop.I32) : C2Prop.Env :=
        [("iter", .i32 iter), ("i", .i32 iVar),
         ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
         ("m", .i32 m), ("dist", .arrI32 d), ("n", .i32 n),
         ("src", .i32 src), ("inf", .i32 inf)]
      have hLkE : ∀ (q : C2Prop.Env), onlyUVW q → ∀ (d : List C2Prop.I32),
          (q ++ [("e", C2Prop.Val.i32 e)] ++ pOuter ++ restOf d).lookup "e" = some (C2Prop.Val.i32 e) := fun q hq d => by
        rw [List.append_assoc, List.append_assoc, lookup_append_of_onlyUVW hq (not_isUVW (by simp))]
        simp [C2Prop.Env.lookup]
      have hLkBase : ∀ (q : C2Prop.Env), onlyUVW q → ∀ (k' : String),
          (k' = "eu" ∨ k' = "ev" ∨ k' = "ew" ∨ k' = "m" ∨ k' = "dist" ∨ k' = "n" ∨ k' = "src" ∨ k' = "inf") →
          ∀ (d : List C2Prop.I32),
            (q ++ [("e", C2Prop.Val.i32 e)] ++ pOuter ++ restOf d).lookup k' = (restOf d).lookup k' := fun q hq k' hk' d => by
        rw [List.append_assoc, List.append_assoc,
            lookup_append_of_onlyUVW hq (not_isUVW (by rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp))]
        simp only [List.cons_append, List.nil_append]
        have hneE : ("e" == k') = false := by
          rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        simp only [C2Prop.Env.lookup, hneE, Bool.false_eq_true, ite_false]
        exact lookup_append_of_onlyEUVW hpOuter (not_isEUVW (by rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)) (restOf d)
      have hDU_decl : C2Prop.ExecStmt
          (p ++ [("e", .i32 e)] ++ pOuter ++ restOf dist)
          (.decl .i32 "u" (some (.index "eu" (.var "e"))))
          (.normal ((("u", .i32 u) :: p) ++ [("e", .i32 e)] ++ pOuter ++ restOf dist)) 4 := by
        apply C2Prop.ExecStmt.declSome (v := .i32 u) (c := 3)
        · simp only [C2Prop.evalExpr, hLkE p hp dist, hLkBase p hp "eu" (by simp) dist,
                restOf, C2Prop.Env.lookup, bind, Except.bind]
          simp [hGetU]
        · rfl
      have hDV_decl : C2Prop.ExecStmt
          ((("u", .i32 u) :: p) ++ [("e", .i32 e)] ++ pOuter ++ restOf dist)
          (.decl .i32 "v" (some (.index "ev" (.var "e"))))
          (.normal ((("v", .i32 v) :: ("u", .i32 u) :: p) ++ [("e", .i32 e)] ++ pOuter ++ restOf dist)) 4 := by
        have hpU : onlyUVW (("u", .i32 u) :: p) := by
          intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | h
          · simp [isUVW]
          · exact hp kv h
        apply C2Prop.ExecStmt.declSome (v := .i32 v) (c := 3)
        · simp only [C2Prop.evalExpr, hLkE _ hpU dist, hLkBase _ hpU "ev" (by simp) dist,
                restOf, C2Prop.Env.lookup, bind, Except.bind]
          simp [hGetV]
        · rfl
      have hDW_decl : C2Prop.ExecStmt
          ((("v", .i32 v) :: ("u", .i32 u) :: p) ++ [("e", .i32 e)] ++ pOuter ++ restOf dist)
          (.decl .i32 "w" (some (.index "ew" (.var "e"))))
          (.normal (p1 ++ [("e", .i32 e)] ++ pOuter ++ restOf dist)) 4 := by
        have hpVU : onlyUVW (("v", .i32 v) :: ("u", .i32 u) :: p) := by
          intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | h1
          · simp [isUVW]
          · rcases List.mem_cons.mp h1 with rfl | h2
            · simp [isUVW]
            · exact hp kv h2
        apply C2Prop.ExecStmt.declSome (v := .i32 w) (c := 3)
        · simp only [C2Prop.evalExpr, hLkE _ hpVU dist, hLkBase _ hpVU "ew" (by simp) dist,
                restOf, C2Prop.Env.lookup, bind, Except.bind]
          simp [hGetW]
        · rfl
      have hIncE : ∀ dCur : List C2Prop.I32,
          C2Prop.ExecStmt
            (p1 ++ [("e", .i32 e)] ++ pOuter ++ restOf dCur)
            (.assign "e" (.add (.var "e") (.litI32 (BitVec.ofInt 32 1))))
            (.normal (p1 ++ [("e", .i32 e1)] ++ pOuter ++ restOf dCur)) 4 := fun dCur => by
        apply C2Prop.ExecStmt.assign (v := .i32 e1) (c := 3)
        · simp only [C2Prop.evalExpr, hLkE p1 hp1 dCur, C2Prop.evalBinOp, bind, Except.bind]
          simp [hAddE]
        · simp only [List.append_assoc]
          exact update_append_of_onlyUVW hp1 (not_isUVW (by simp)) _ _ (by simp [C2Prop.Env.update]; rfl)
      have hLkDist1 := hLkBase p1 hp1 "dist" (by simp) dist
      have hLkInf1 := hLkBase p1 hp1 "inf" (by simp) dist
      by_cases hDuLtInf : du.toInt < inf.toInt
      · have hSumRange : C2Prop.inI32Range (du.toInt + w.toInt) = true :=
          C2Prop.inI32Range_of_bounds (by omega) (by omega)
        let cand : C2Prop.I32 := BitVec.ofInt 32 (du.toInt + w.toInt)
        have hCandInt : cand.toInt = du.toInt + w.toInt :=
          C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
        have hAddCand : C2Prop.i32AddChecked du w = .ok (.i32 cand) := by
          simp [C2Prop.i32AddChecked, hSumRange, cand]
        by_cases hRelax : cand.toInt < dv.toInt
        · let dist1 := dist.set v.toNat cand
          have hSetDist : C2Prop.arraySetChecked (.arrI32 dist) (.i32 v) (.i32 cand) = .ok (.arrI32 dist1) := by
            simp [C2Prop.arraySetChecked, hVLo, hVNatEq, hVLtDist, dist1]
          have hUpdDist : C2Prop.Env.update
              (p1 ++ [("e", C2Prop.Val.i32 e)] ++ pOuter ++ restOf dist) "dist" (C2Prop.Val.arrI32 dist1) =
              .ok (p1 ++ [("e", C2Prop.Val.i32 e)] ++ pOuter ++ restOf dist1) := by
            simp only [List.append_assoc]
            apply update_append_of_onlyUVW hp1 (not_isUVW (by simp))
            simp only [List.cons_append, List.nil_append, C2Prop.Env.update]
            have hneE : ("e" == "dist") = false := by decide
            simp only [hneE, Bool.false_eq_true, ite_false]
            have hu := update_append_of_onlyEUVW hpOuter (k := "dist") (v := C2Prop.Val.arrI32 dist1) (not_isEUVW (by simp)) (restOf dist) (restOf dist1)
              rfl
            rw [hu]; rfl
          have hIte : C2Prop.ExecStmt
              (p1 ++ [("e", .i32 e)] ++ pOuter ++ restOf dist)
              (.ite relaxCond
                (.arrayAssign "dist" (.var "v") (.add (.index "dist" (.var "u")) (.var "w")))
                .skip)
              (.normal (p1 ++ [("e", .i32 e)] ++ pOuter ++ restOf dist1)) (15 + 8 + 1) := by
            apply C2Prop.ExecStmt.iteTrue (v := .i32 (1 : BitVec 32)) (c1 := 15) (c2 := 8)
            · simp only [relaxCond, C2Prop.evalExpr, hLkDist1, hLkInf1,
                    C2Prop.boolToI32, C2Prop.Val.isTruthy, bind, Except.bind]
              simp [p1, restOf, C2Prop.Env.lookup, hGetDU, hGetDV, du, dv, hAddCand, hDuLtInf, hRelax, C2Prop.boolToI32]
            · decide
            · apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 dist) (idxVal := .i32 v)
                (rhsVal := .i32 cand) (arrVal' := .arrI32 dist1) (ci := 1) (cr := 5)
              · rw [hLkDist1]; simp [restOf, C2Prop.Env.lookup]
              · simp [C2Prop.evalExpr, p1, C2Prop.Env.lookup]
              · simp only [C2Prop.evalExpr, hLkDist1, C2Prop.evalBinOp, bind, Except.bind]
                simp [p1, restOf, C2Prop.Env.lookup, hGetDU, du, hAddCand]
              · exact hSetDist
              · exact hUpdDist
          have hLen1 : dist1.length = dist0.length := by simp [dist1, hLen]
          have hBnd1 : ∀ (x : Nat) (hx : x < dist1.length), x < n.toNat →
              0 ≤ dist1[x].toInt ∧ dist1[x].toInt ≤ inf.toInt := by
            intro x hx hxn
            by_cases heq : x = v.toNat
            · subst heq; simp only [dist1, List.getElem_set_self]; rw [hCandInt]; omega
            · simp only [dist1]; rw [List.getElem_set_ne (by omega)]
              exact hBnd x (by simpa [dist1] using hx) hxn
          have hMono1 : ∀ (x : Nat) (h1 : x < dist1.length) (h2 : x < dStart.length),
              x < n.toNat → dist1[x].toInt ≤ dStart[x].toInt := by
            intro x h1 h2 hxn
            by_cases heq : x = v.toNat
            · subst heq; simp only [dist1, List.getElem_set_self]
              have hmv := hMono v.toNat hVLtDist h2 hVNatLtN; rw [hCandInt]; change cand.toInt < dv.toInt at hRelax; rw [hCandInt] at hRelax; dsimp only [dv] at hRelax; omega
            · simp only [dist1]; rw [List.getElem_set_ne (by omega)]
              exact hMono x (by simpa [dist1] using h1) h2 hxn
          have hSound1 : ∀ (x : Nat) (hx : x < dist1.length), x < n.toNat →
              dist1[x].toInt < inf.toInt → HasWalk eu ev ew m.toNat src.toNat x dist1[x].toInt := by
            intro x hx hxn hlt
            by_cases heq : x = v.toNat
            · subst heq
              simp only [dist1, List.getElem_set_self] at hlt ⊢
              obtain ⟨ku, hWalkU⟩ := hSound u.toNat hULtDist hUNatLtN hDuLtInf
              refine ⟨ku + 1, ?_⟩
              rw [hCandInt]
              exact HasWalkLen.step e.toNat hWalkU hENatLt hEEu hEEv hEEw rfl rfl
            · simp only [dist1] at hlt ⊢
              rw [List.getElem_set_ne (by omega)] at hlt ⊢
              exact hSound x (by simpa [dist1] using hx) hxn hlt
          have hTri1 : ∀ (e' : Nat) (heu : e' < eu.length) (hev : e' < ev.length) (hew : e' < ew.length),
              e' < e1.toNat →
              ∀ (hu : eu[e'].toNat < dStart.length) (hv : ev[e'].toNat < dist1.length),
                dStart[eu[e'].toNat].toInt < inf.toInt →
                dist1[ev[e'].toNat].toInt ≤ dStart[eu[e'].toNat].toInt + ew[e'].toInt := by
            intro e' heu hev hew he' hu hv hdInf
            have hLePrev : dist1[ev[e'].toNat].toInt ≤ dist[ev[e'].toNat].toInt := by
              by_cases heq : ev[e'].toNat = v.toNat
              · have hEqDv : dist[ev[e'].toNat] = dv := by simp [heq, dv];
                rw [show dist1[ev[e'].toNat] = cand by simp [dist1, heq], hEqDv]; exact Int.le_of_lt hRelax
              · simp only [dist1]; rw [List.getElem_set_ne (by omega)]; exact Int.le_refl _
            by_cases hCur : e' = e.toNat
            · subst hCur
              rw [show dist1[ev[e.toNat].toNat] = cand by simp [dist1, show ev[e.toNat].toNat = v.toNat from rfl]]
              have := hMono u.toNat hULtDist hULtStart hUNatLtN
              rw [hCandInt]; exact Int.add_le_add_right this _
            · have hPrev := hTri e' heu hev hew (by omega) hu (by simpa [dist1] using hv) hdInf
              omega
          have hTail1 : ∀ (x : Nat) (h1 : x < dist1.length) (h2 : x < dist0.length),
              n.toNat ≤ x → dist1[x] = dist0[x] := by
            intro x h1 h2 hxn
            simp only [dist1]; rw [List.getElem_set_ne (by omega)]
            exact hTail x (by simpa [dist1] using h1) h2 hxn
          obtain ⟨p', dist', cRest, hRest, hP', hLen', hBnd', hMono', hSound', hTri', hTail', hCostRest⟩ :=
            ih p1 hp1 dist1 e1 hLen1 (by omega) hBnd1 hMono1 hSound1 hTri1 hTail1 (by omega)
          refine ⟨p', dist', 3 + ((((4 + 4) + 4) + (15 + 8 + 1)) + 4) + cRest + 1, ?_,
                  hP', hLen', hBnd', hMono', hSound', hTri', hTail', by omega⟩
          unfold innerLoop
          apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32))
            (c1 := 3) (c2 := (((4 + 4) + 4) + (15 + 8 + 1)) + 4)
          · simp only [C2Prop.evalExpr, hLkE p hp dist, hLkBase p hp "m" (by simp) dist,
                  restOf, C2Prop.Env.lookup, bind, Except.bind]
            simp [C2Prop.evalCmpOp, C2Prop.boolToI32, hELt]
          · decide
          · exact C2Prop.ExecStmt.seqNormal
              (C2Prop.ExecStmt.seqNormal
                (C2Prop.ExecStmt.seqNormal
                  (C2Prop.ExecStmt.seqNormal hDU_decl hDV_decl) hDW_decl) hIte) (hIncE dist1)
          · exact hRest
        · have hIte : C2Prop.ExecStmt
              (p1 ++ [("e", .i32 e)] ++ pOuter ++ restOf dist)
              (.ite relaxCond
                (.arrayAssign "dist" (.var "v") (.add (.index "dist" (.var "u")) (.var "w")))
                .skip)
              (.normal (p1 ++ [("e", .i32 e)] ++ pOuter ++ restOf dist)) (15 + 0 + 1) := by
            apply C2Prop.ExecStmt.iteFalse (v := .i32 (0 : BitVec 32)) (c1 := 15) (c2 := 0)
            · simp only [relaxCond, C2Prop.evalExpr, hLkDist1, hLkInf1,
                    C2Prop.boolToI32, C2Prop.Val.isTruthy, bind, Except.bind]
              simp [p1, restOf, C2Prop.Env.lookup, hGetDU, hGetDV, du, dv, hAddCand, hDuLtInf, hRelax, C2Prop.boolToI32]
            · decide
            · exact C2Prop.ExecStmt.skip
          have hTri1 : ∀ (e' : Nat) (heu : e' < eu.length) (hev : e' < ev.length) (hew : e' < ew.length),
              e' < e1.toNat →
              ∀ (hu : eu[e'].toNat < dStart.length) (hv : ev[e'].toNat < dist.length),
                dStart[eu[e'].toNat].toInt < inf.toInt →
                dist[ev[e'].toNat].toInt ≤ dStart[eu[e'].toNat].toInt + ew[e'].toInt := by
            intro e' heu hev hew he' hu hv hdInf
            by_cases hCur : e' = e.toNat
            · subst hCur
              have hmu := hMono u.toNat hULtDist hULtStart hUNatLtN
              have hDvLe : dv.toInt ≤ cand.toInt := by omega
              rw [hCandInt] at hDvLe
              dsimp only [du, dv] at hDvLe
              exact Int.le_trans hDvLe (Int.add_le_add_right hmu _)
            · exact hTri e' heu hev hew (by omega) hu hv hdInf
          obtain ⟨p', dist', cRest, hRest, hP', hLen', hBnd', hMono', hSound', hTri', hTail', hCostRest⟩ :=
            ih p1 hp1 dist e1 hLen (by omega) hBnd hMono hSound hTri1 hTail (by omega)
          refine ⟨p', dist', 3 + ((((4 + 4) + 4) + (15 + 0 + 1)) + 4) + cRest + 1, ?_,
                  hP', hLen', hBnd', hMono', hSound', hTri', hTail', by omega⟩
          unfold innerLoop
          apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32))
            (c1 := 3) (c2 := (((4 + 4) + 4) + (15 + 0 + 1)) + 4)
          · simp only [C2Prop.evalExpr, hLkE p hp dist, hLkBase p hp "m" (by simp) dist,
                  restOf, C2Prop.Env.lookup, bind, Except.bind]
            simp [C2Prop.evalCmpOp, C2Prop.boolToI32, hELt]
          · decide
          · exact C2Prop.ExecStmt.seqNormal
              (C2Prop.ExecStmt.seqNormal
                (C2Prop.ExecStmt.seqNormal
                  (C2Prop.ExecStmt.seqNormal hDU_decl hDV_decl) hDW_decl) hIte) (hIncE dist)
          · exact hRest
      · have hIte : C2Prop.ExecStmt
            (p1 ++ [("e", .i32 e)] ++ pOuter ++ restOf dist)
            (.ite relaxCond
              (.arrayAssign "dist" (.var "v") (.add (.index "dist" (.var "u")) (.var "w")))
              .skip)
            (.normal (p1 ++ [("e", .i32 e)] ++ pOuter ++ restOf dist)) (6 + 0 + 1) := by
          apply C2Prop.ExecStmt.iteFalse (v := .i32 (0 : BitVec 32)) (c1 := 6) (c2 := 0)
          · simp only [relaxCond, C2Prop.evalExpr, hLkDist1, hLkInf1,
                  C2Prop.boolToI32, C2Prop.Val.isTruthy, bind, Except.bind]
            simp [p1, restOf, C2Prop.Env.lookup, hGetDU, du, hDuLtInf, C2Prop.boolToI32]
          · decide
          · exact C2Prop.ExecStmt.skip
        have hTri1 : ∀ (e' : Nat) (heu : e' < eu.length) (hev : e' < ev.length) (hew : e' < ew.length),
            e' < e1.toNat →
            ∀ (hu : eu[e'].toNat < dStart.length) (hv : ev[e'].toNat < dist.length),
              dStart[eu[e'].toNat].toInt < inf.toInt →
              dist[ev[e'].toNat].toInt ≤ dStart[eu[e'].toNat].toInt + ew[e'].toInt := by
          intro e' heu hev hew he' hu hv hdInf
          by_cases hCur : e' = e.toNat
          · subst hCur
            have hle : dist[eu[e.toNat].toNat].toInt ≤ dStart[eu[e.toNat].toNat].toInt :=
              hMono u.toNat hULtDist hULtStart hUNatLtN
            change ¬ dist[eu[e.toNat].toNat].toInt < inf.toInt at hDuLtInf
            omega
          · exact hTri e' heu hev hew (by omega) hu hv hdInf
        obtain ⟨p', dist', cRest, hRest, hP', hLen', hBnd', hMono', hSound', hTri', hTail', hCostRest⟩ :=
          ih p1 hp1 dist e1 hLen (by omega) hBnd hMono hSound hTri1 hTail (by omega)
        refine ⟨p', dist', 3 + ((((4 + 4) + 4) + (6 + 0 + 1)) + 4) + cRest + 1, ?_,
                hP', hLen', hBnd', hMono', hSound', hTri', hTail', by omega⟩
        unfold innerLoop
        apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32))
          (c1 := 3) (c2 := (((4 + 4) + 4) + (6 + 0 + 1)) + 4)
        · simp only [C2Prop.evalExpr, hLkE p hp dist, hLkBase p hp "m" (by simp) dist,
                restOf, C2Prop.Env.lookup, bind, Except.bind]
          simp [C2Prop.evalCmpOp, C2Prop.boolToI32, hELt]
        · decide
        · exact C2Prop.ExecStmt.seqNormal
            (C2Prop.ExecStmt.seqNormal
              (C2Prop.ExecStmt.seqNormal
                (C2Prop.ExecStmt.seqNormal hDU_decl hDV_decl) hDW_decl) hIte) (hIncE dist)
        · exact hRest

/-! ## Outer relaxation loop (n - 1 passes) -/

private theorem outerLoop_correct (eu ev ew : List C2Prop.I32) (m : C2Prop.I32)
    (dist0 : List C2Prop.I32) (n src inf : C2Prop.I32)
    (hPre : bellman_fordPre eu ev ew m dist0 n src inf)
    (rem : Nat) (p : C2Prop.Env) (hp : onlyEUVW p)
    (iVar : C2Prop.I32) (dist : List C2Prop.I32) (iter : C2Prop.I32)
    (hLen : dist.length = dist0.length)
    (hIterLo : 0 ≤ iter.toInt)
    (hSrcZero : ∀ (hs : src.toNat < dist.length), dist[src.toNat].toInt = 0)
    (hBnd : ∀ (x : Nat) (hx : x < dist.length), x < n.toNat →
      0 ≤ dist[x].toInt ∧ dist[x].toInt ≤ inf.toInt)
    (hOpt : ∀ (kw v : Nat) (d : Int) (hv : v < dist.length),
      kw ≤ iter.toNat → v < n.toNat →
      HasWalkLen eu ev ew m.toNat src.toNat kw v d →
      dist[v].toInt ≤ d)
    (hSound : ∀ (x : Nat) (hx : x < dist.length), x < n.toNat →
      dist[x].toInt < inf.toInt →
      HasWalk eu ev ew m.toNat src.toNat x dist[x].toInt)
    (hTail : ∀ (x : Nat) (h1 : x < dist.length) (h2 : x < dist0.length),
      n.toNat ≤ x → dist[x] = dist0[x])
    (hrem : iter.toNat + rem = n.toNat - 1) :
    ∃ (p' : C2Prop.Env) (dist' : List C2Prop.I32) (iter' : C2Prop.I32) (cost : Nat),
      C2Prop.ExecStmt
        (p ++ [("iter", .i32 iter), ("i", .i32 iVar),
               ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
               ("m", .i32 m), ("dist", .arrI32 dist), ("n", .i32 n),
               ("src", .i32 src), ("inf", .i32 inf)])
        outerLoop
        (.normal (p' ++ [("iter", .i32 iter'), ("i", .i32 iVar),
                         ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
                         ("m", .i32 m), ("dist", .arrI32 dist'), ("n", .i32 n),
                         ("src", .i32 src), ("inf", .i32 inf)]))
        cost ∧
      onlyEUVW p' ∧
      dist'.length = dist0.length ∧
      (∀ (hs : src.toNat < dist'.length), dist'[src.toNat].toInt = 0) ∧
      (∀ (x : Nat) (hx : x < dist'.length), x < n.toNat →
        0 ≤ dist'[x].toInt ∧ dist'[x].toInt ≤ inf.toInt) ∧
      (∀ (kw v : Nat) (d : Int) (hv : v < dist'.length),
        kw ≤ n.toNat - 1 → v < n.toNat →
        HasWalkLen eu ev ew m.toNat src.toNat kw v d →
        dist'[v].toInt ≤ d) ∧
      (∀ (x : Nat) (hx : x < dist'.length), x < n.toNat →
        dist'[x].toInt < inf.toInt →
        HasWalk eu ev ew m.toNat src.toNat x dist'[x].toInt) ∧
      (∀ (x : Nat) (h1 : x < dist'.length) (h2 : x < dist0.length),
        n.toNat ≤ x → dist'[x] = dist0[x]) ∧
      cost ≤ rem * (44 * m.toNat + 16) + 6 := by
  have hPreSave := hPre
  rcases hPre with ⟨hNLo, hNHi, hSrcLo, hSrcLt, hMLo, hMEu, hMEv, hMEw, hInfPos, hInfMax, hEdges⟩
  have hNtoNat : n.toInt = (n.toNat : Int) := by
    have := BitVec.toInt_eq_toNat_cond n; have := n.isLt; omega
  have hMtoNat : m.toInt = (m.toNat : Int) := by
    have := BitVec.toInt_eq_toNat_cond m; have := m.isLt; omega
  have hNLe : n.toInt ≤ 2147483647 := C2Prop.i32_toInt_le n
  have hNm1Range : C2Prop.inI32Range (n.toInt - 1) = true :=
    C2Prop.inI32Range_of_bounds (by omega) (by omega)
  let nm1 : C2Prop.I32 := BitVec.ofInt 32 (n.toInt - 1)
  have hNm1Int : nm1.toInt = n.toInt - 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
  have hSubNm1 : C2Prop.i32SubChecked n (1#32) = .ok (.i32 nm1) := by
    simp [C2Prop.i32SubChecked, hNm1Range, nm1]
  induction rem generalizing p dist iter with
  | zero =>
      have hIterNat : iter.toInt = (iter.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond iter; have := iter.isLt; omega
      have hNotLt : ¬ (iter.toInt < nm1.toInt) := by omega
      have hIterEq : iter.toNat = n.toNat - 1 := by omega
      rw [← hIterEq]
      refine ⟨p, dist, iter, 6, ?_, hp, hLen, hSrcZero, hBnd, hOpt, hSound, hTail, by omega⟩
      apply C2Prop.ExecStmt.whileFalse (v := .i32 (0 : BitVec 32)) (c1 := 5)
      · simp only [C2Prop.evalExpr,
              lookup_append_of_onlyEUVW hp (k := "iter") (not_isEUVW (by simp)),
              lookup_append_of_onlyEUVW hp (k := "n") (not_isEUVW (by simp)),
              C2Prop.Env.lookup, bind, Except.bind]
        simp [C2Prop.evalCmpOp, C2Prop.evalBinOp, hSubNm1, C2Prop.boolToI32, hNotLt]
      · decide
  | succ rem ih =>
      have hIterNat : iter.toInt = (iter.toNat : Int) := by
        have := BitVec.toInt_eq_toNat_cond iter; have := iter.isLt; omega
      have hIterLt : iter.toInt < nm1.toInt := by omega
      have hDeclE : C2Prop.ExecStmt
          (p ++ [("iter", .i32 iter), ("i", .i32 iVar),
                 ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
                 ("m", .i32 m), ("dist", .arrI32 dist), ("n", .i32 n),
                 ("src", .i32 src), ("inf", .i32 inf)])
          (.decl .i32 "e" (some (.litI32 (BitVec.ofInt 32 0))))
          (.normal ([] ++ [("e", .i32 (BitVec.ofInt 32 0))] ++ p ++
                    [("iter", .i32 iter), ("i", .i32 iVar),
                     ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
                     ("m", .i32 m), ("dist", .arrI32 dist), ("n", .i32 n),
                     ("src", .i32 src), ("inf", .i32 inf)])) 2 := by
        apply C2Prop.ExecStmt.declSome
        · simp [C2Prop.evalExpr]
        · rfl
      obtain ⟨pU, dist1, cIn, hIn, hpU, hLen1, hBnd1, hMono1, hSound1, hTri1, hTail1, hCostIn⟩ :=
        innerLoop_correct eu ev ew m dist0 dist n src inf hPreSave hLen m.toNat
          [] (fun _ h => by simp at h) p hp iter iVar dist (0#32)
          hLen (by decide) hBnd
          (fun _ _ _ _ => Int.le_refl _) hSound
          (fun _ _ _ _ h => by simp at h) hTail (by simp)
      let pMid : C2Prop.Env := pU ++ [("e", .i32 m)] ++ p
      have hpMid : onlyEUVW pMid := fun kv hkv => by
        simp [pMid] at hkv
        rcases hkv with h | rfl | h
        · exact onlyUVW_to_onlyEUVW hpU kv h
        · simp [isEUVW]
        · exact hp kv h
      have hIter1Range : C2Prop.inI32Range (iter.toInt + 1) = true :=
        C2Prop.inI32Range_of_bounds (by omega) (by omega)
      let iter1 : C2Prop.I32 := BitVec.ofInt 32 (iter.toInt + 1)
      have hIter1Int : iter1.toInt = iter.toInt + 1 := C2Prop.bitVec_ofInt_toInt (by omega) (by omega)
      have hIter1Nat : iter1.toNat = iter.toNat + 1 := by
        have := BitVec.toInt_eq_toNat_cond iter1; have := iter1.isLt; omega
      have hAddIter : C2Prop.i32AddChecked iter (1#32) = .ok (.i32 iter1) := by
        simp [C2Prop.i32AddChecked, hIter1Range, iter1]
      have hIncIter : C2Prop.ExecStmt
          (pMid ++ [("iter", .i32 iter), ("i", .i32 iVar),
                    ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
                    ("m", .i32 m), ("dist", .arrI32 dist1), ("n", .i32 n),
                    ("src", .i32 src), ("inf", .i32 inf)])
          (.assign "iter" (.add (.var "iter") (.litI32 (BitVec.ofInt 32 1))))
          (.normal (pMid ++ [("iter", .i32 iter1), ("i", .i32 iVar),
                             ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
                             ("m", .i32 m), ("dist", .arrI32 dist1), ("n", .i32 n),
                             ("src", .i32 src), ("inf", .i32 inf)])) 4 := by
        apply C2Prop.ExecStmt.assign (v := .i32 iter1) (c := 3)
        · simp [C2Prop.evalExpr,
                lookup_append_of_onlyEUVW hpMid (k := "iter") (not_isEUVW (by simp)),
                C2Prop.Env.lookup, C2Prop.evalBinOp, hAddIter, bind, Except.bind]
        · exact update_append_of_onlyEUVW hpMid (not_isEUVW (by simp)) _ _ rfl
      have hSrcNatLt : src.toNat < n.toNat := by
        have := BitVec.toInt_eq_toNat_cond src; have := src.isLt; omega
      have hSrcZero1 : ∀ (hs : src.toNat < dist1.length), dist1[src.toNat].toInt = 0 := by
        intro hs
        have hle := hMono1 src.toNat hs (by omega) hSrcNatLt
        have hge := (hBnd1 src.toNat hs hSrcNatLt).1
        have hz := hSrcZero (by omega)
        omega
      have hOpt1 : ∀ (kw v : Nat) (d : Int) (hv : v < dist1.length),
          kw ≤ iter1.toNat → v < n.toNat →
          HasWalkLen eu ev ew m.toNat src.toNat kw v d →
          dist1[v].toInt ≤ d := by
        intro kw v d hv hkw hvn hWalk
        cases hWalk with
        | refl =>
            have hle := hSrcZero1 hv
            omega
        | @step kw' u' v' dU e' hWalkU he' heu hev hew hu hv' =>
            have hUNatLtN : u' < n.toNat := by
              have hEdge := hEdges e' heu hev hew he'
              have := BitVec.toInt_eq_toNat_cond eu[e']; have := eu[e'].isLt; omega
            have hULtDist : u' < dist.length := by omega
            have hOptU := hOpt kw' u' dU hULtDist (by omega) hUNatLtN hWalkU
            have hWNonneg := (hEdges e' heu hev hew he').2.2.2.2.1
            have hVBnd := hBnd1 v hv hvn
            by_cases hDInf : dist[u'].toInt < inf.toInt
            · have hEqU : eu[e'].toNat = u' := hu
              have hEqV : ev[e'].toNat = v := hv'
              have hEqDU : dist[eu[e'].toNat] = dist[u'] := by simp [hEqU]
              have hEqDV : dist1[ev[e'].toNat] = dist1[v] := by simp [hEqV]
              have hT := hTri1 e' heu hev hew he' (by rwa [hEqU]) (by rwa [hEqV])
                (by rw [hEqDU]; exact hDInf)
              rw [hEqDU, hEqDV] at hT
              omega
            · have hUBnd := hBnd u' hULtDist hUNatLtN
              omega
      obtain ⟨p', dist', iter', cRest, hRest, hp', hLen', hSrcZero', hBnd', hOpt', hSound', hTail', hCostRest⟩ :=
        ih pMid hpMid dist1 iter1 hLen1 (by omega) hSrcZero1 hBnd1 hOpt1 hSound1 hTail1 (by omega)
      have hStepCost : 5 + ((2 + cIn) + 4) + cRest + 1 ≤ (rem + 1) * (44 * m.toNat + 16) + 6 := by
        have hMul : (rem + 1) * (44 * m.toNat + 16) = rem * (44 * m.toNat + 16) + (44 * m.toNat + 16) :=
          Nat.succ_mul rem (44 * m.toNat + 16)
        omega
      refine ⟨p', dist', iter', 5 + ((2 + cIn) + 4) + cRest + 1, ?_,
              hp', hLen', hSrcZero', hBnd', hOpt', hSound', hTail', hStepCost⟩
      unfold outerLoop
      apply C2Prop.ExecStmt.whileTrueNormal (vc := .i32 (1 : BitVec 32)) (c1 := 5) (c2 := (2 + cIn) + 4)
      · simp only [C2Prop.evalExpr,
              lookup_append_of_onlyEUVW hp (k := "iter") (not_isEUVW (by simp)),
              lookup_append_of_onlyEUVW hp (k := "n") (not_isEUVW (by simp)),
              C2Prop.Env.lookup, bind, Except.bind]
        simp [C2Prop.evalCmpOp, C2Prop.evalBinOp, hSubNm1, C2Prop.boolToI32, hIterLt]
      · decide
      · exact C2Prop.ExecStmt.seqNormal (C2Prop.ExecStmt.seqNormal hDeclE (by simpa [pMid, List.append_assoc] using hIn)) hIncIter
      · exact hRest

/-! ## Top-level theorem -/

theorem verified : C2Prop.Generated.obligation := by
  intro eu ev ew m dist0 n src inf hPre
  have hPreSave := hPre
  rcases hPre with ⟨hNLo, hNHi, hSrcLo, hSrcLt, hMLo, hMEu, hMEv, hMEw, hInfPos, hInfMax, hEdges⟩
  have hNtoNat : n.toInt = (n.toNat : Int) := by
    have := BitVec.toInt_eq_toNat_cond n; have := n.isLt; omega
  have hSrcNatLt : src.toNat < n.toNat := by
    have := BitVec.toInt_eq_toNat_cond src; have := src.isLt; omega
  have hSrcNatEq : src.toInt.toNat = src.toNat := by
    have := BitVec.toInt_eq_toNat_cond src; have := src.isLt; omega
  let initEnv : C2Prop.Env :=
    [("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
     ("m", .i32 m), ("dist", .arrI32 dist0), ("n", .i32 n),
     ("src", .i32 src), ("inf", .i32 inf)]
  -- 1. int i = 0;
  have hDeclI : C2Prop.ExecStmt initEnv
      (.decl .i32 "i" (some (.litI32 (BitVec.ofInt 32 0))))
      (.normal (("i", .i32 (BitVec.ofInt 32 0)) :: initEnv)) 2 := by
    apply C2Prop.ExecStmt.declSome (v := .i32 (BitVec.ofInt 32 0)) (c := 1)
    · simp [C2Prop.evalExpr]
    · rfl
  -- 2. for (i = 0; i < n; i++) dist[i] = inf;
  obtain ⟨distA, cInit, hInit, hLenA, hSetA, hTailA, hCostInit⟩ :=
    initLoop_correct eu ev ew m dist0 n src inf hNLo hNHi n.toNat dist0 (0#32)
      rfl (by decide) (fun _ _ h => by simp at h) (fun _ _ _ _ => rfl) (by simp)
  -- 3. dist[src] = 0;
  have hSrcLtA : src.toNat < distA.length := by omega
  let distB := distA.set src.toNat (0#32)
  have hSetSrc : C2Prop.arraySetChecked (.arrI32 distA) (.i32 src) (.i32 (0#32)) = .ok (.arrI32 distB) := by
    simp [C2Prop.arraySetChecked, hSrcLo, hSrcNatEq, hSrcLtA, distB]
  have hDistSrc : C2Prop.ExecStmt
      [("i", .i32 n), ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
       ("m", .i32 m), ("dist", .arrI32 distA), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      (.arrayAssign "dist" (.var "src") (.litI32 (BitVec.ofInt 32 0)))
      (.normal [("i", .i32 n), ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
                ("m", .i32 m), ("dist", .arrI32 distB), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]) 4 := by
    apply C2Prop.ExecStmt.arrayAssign (arrVal := .arrI32 distA) (idxVal := .i32 src)
      (rhsVal := .i32 (0#32)) (arrVal' := .arrI32 distB) (ci := 1) (cr := 1)
    · simp [C2Prop.Env.lookup]
    · simp [C2Prop.evalExpr, C2Prop.Env.lookup]
    · simp [C2Prop.evalExpr]
    · exact hSetSrc
    · rfl
  -- 4. int iter = 0;
  have hDeclIter : C2Prop.ExecStmt
      [("i", .i32 n), ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
       ("m", .i32 m), ("dist", .arrI32 distB), ("n", .i32 n), ("src", .i32 src), ("inf", .i32 inf)]
      (.decl .i32 "iter" (some (.litI32 (BitVec.ofInt 32 0))))
      (.normal ([] ++ [("iter", .i32 (0#32)), ("i", .i32 n),
                       ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
                       ("m", .i32 m), ("dist", .arrI32 distB), ("n", .i32 n),
                       ("src", .i32 src), ("inf", .i32 inf)])) 2 := by
    apply C2Prop.ExecStmt.declSome (v := .i32 (BitVec.ofInt 32 0)) (c := 1)
    · simp [C2Prop.evalExpr]
    · rfl
  -- 5. Outer relaxation loop
  have hLenB : distB.length = dist0.length := by simp [distB, hLenA]
  have hSrcZeroB : ∀ (hs : src.toNat < distB.length), distB[src.toNat].toInt = 0 := by
    intro hs; simp [distB]
  have hBndB : ∀ (x : Nat) (hx : x < distB.length), x < n.toNat →
      0 ≤ distB[x].toInt ∧ distB[x].toInt ≤ inf.toInt := by
    intro x hx hxn
    by_cases heq : x = src.toNat
    · subst heq; simp only [distB, List.getElem_set_self]; have h0 : (0#32 : C2Prop.I32).toInt = 0 := rfl; omega
    · simp only [distB]; rw [List.getElem_set_ne (by omega)]
      rw [hSetA x (by simpa [distB] using hx) hxn]; omega
  have hOptB : ∀ (kw v : Nat) (d : Int) (hv : v < distB.length),
      kw ≤ (0#32 : C2Prop.I32).toNat → v < n.toNat →
      HasWalkLen eu ev ew m.toNat src.toNat kw v d →
      distB[v].toInt ≤ d := by
    intro kw v d hv hkw _ hWalk
    have hk0 : kw = 0 := by simp at hkw; exact hkw
    subst hk0
    cases hWalk with
    | refl => rw [hSrcZeroB hv]; exact Int.le_refl 0
  have hSoundB : ∀ (x : Nat) (hx : x < distB.length), x < n.toNat →
      distB[x].toInt < inf.toInt →
      HasWalk eu ev ew m.toNat src.toNat x distB[x].toInt := by
    intro x hx hxn hlt
    by_cases heq : x = src.toNat
    · subst heq
      refine ⟨0, ?_⟩
      simp only [distB, List.getElem_set_self]
      exact HasWalkLen.refl
    · simp only [distB] at hlt
      rw [List.getElem_set_ne (by omega), hSetA x (by simpa [distB] using hx) hxn] at hlt
      omega
  have hTailB : ∀ (x : Nat) (h1 : x < distB.length) (h2 : x < dist0.length),
      n.toNat ≤ x → distB[x] = dist0[x] := by
    intro x h1 h2 hxn
    simp only [distB]; rw [List.getElem_set_ne (by omega)]
    exact hTailA x (by simpa [distB] using h1) h2 hxn
  obtain ⟨p', dist', iter', cOuter, hOuter, hp', hLen', hSrcZero', hBnd', hOpt', hSound', hTail', hCostOuter⟩ :=
    outerLoop_correct eu ev ew m dist0 n src inf hPreSave (n.toNat - 1) [] (fun _ h => by simp at h)
      n distB (0#32) hLenB (by decide) hSrcZeroB hBndB hOptB hSoundB hTailB (by simp)
  -- Compose full ExecVoid + Spec + O(VE) cost bound
  refine ⟨p' ++ [("iter", .i32 iter'), ("i", .i32 n),
                 ("eu", .arrI32 eu), ("ev", .arrI32 ev), ("ew", .arrI32 ew),
                 ("m", .i32 m), ("dist", .arrI32 dist'), ("n", .i32 n),
                 ("src", .i32 src), ("inf", .i32 inf)],
          (((2 + cInit) + 4) + (2 + cOuter)), ?_, ?_, ?_⟩
  · apply C2Prop.ExecVoid.normalEnd (env := initEnv)
    · rfl
    · rfl
    · exact C2Prop.ExecStmt.seqNormal
        (C2Prop.ExecStmt.seqNormal
          (C2Prop.ExecStmt.seqNormal hDeclI hInit) hDistSrc)
        (C2Prop.ExecStmt.seqNormal hDeclIter hOuter)
  · simp only [bellman_fordSpec, lookup_append_of_onlyEUVW hp' (k := "dist") (not_isEUVW (by simp)), C2Prop.Env.lookup]
    exact ⟨hLen', hSrcZero', hBnd', hOpt', hSound', hTail'⟩
  · unfold bellman_fordCost
    have hProd : (n.toNat - 1) * (44 * m.toNat + 16) ≤ 44 * n.toNat * m.toNat + 16 * n.toNat := by
      have hm := Nat.mul_le_mul_right (44 * m.toNat + 16) (show n.toNat - 1 ≤ n.toNat by omega)
      have hd : n.toNat * (44 * m.toNat + 16) = 44 * n.toNat * m.toNat + 16 * n.toNat := by
        rw [Nat.mul_add, Nat.mul_comm n.toNat 16]
        have h1 : n.toNat * (44 * m.toNat) = 44 * n.toNat * m.toNat := by
          rw [← Nat.mul_assoc, Nat.mul_comm n.toNat 44]
        omega
      omega
    omega
