import C2Prop
import Spec
import Generated

private theorem toInt_signExtend64_i32 (n : C2Prop.I32) :
    (C2Prop.i32ToI64 n).toInt = n.toInt := by
  unfold C2Prop.i32ToI64
  rw [BitVec.toInt_signExtend_of_le (by decide)]

private theorem toInt_ofInt64_of_bound (x : Int)
    (hLo : (-9223372036854775808 : Int) ≤ x) (hHi : x ≤ 9223372036854775807) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  simp only [show (2 ^ 64 : Nat) = 18446744073709551616 by decide,
             show ((18446744073709551616 : Nat) : Int) = 18446744073709551616 by rfl]
  split <;> omega

theorem verified : C2Prop.Generated.obligation := by
  intro n hPre
  rcases hPre with ⟨hLo, hHi⟩
  let m : C2Prop.I64 := C2Prop.i32ToI64 n
  have hMInt : m.toInt = n.toInt := toInt_signExtend64_i32 n
  have hNm1Range : C2Prop.inI64Range (m.toInt - 1) = true := by
    unfold C2Prop.inI64Range C2Prop.I64_MIN C2Prop.I64_MAX
    exact decide_eq_true ⟨by omega, by omega⟩
  let m1 : C2Prop.I64 := BitVec.ofInt 64 (m.toInt - 1)
  have hM1Int : m1.toInt = m.toInt - 1 :=
    toInt_ofInt64_of_bound (m.toInt - 1) (by omega) (by omega)
  have hSub : C2Prop.i64SubChecked m 1#64 = .ok m1 := by
    have h1 : (1#64 : C2Prop.I64).toInt = 1 := rfl
    simp only [C2Prop.i64SubChecked, h1, hNm1Range, ↓reduceIte, m1]
  have hProdBound : 0 ≤ m.toInt * m1.toInt ∧ m.toInt * m1.toInt ≤ 100000 * 100000 := by
    constructor
    · by_cases hn0 : n.toInt = 0
      · simp [hM1Int, hMInt, hn0]
      · exact Int.mul_nonneg (by omega) (by omega)
    · have h1 : m.toInt ≤ 100000 := by omega
      have h2 : m1.toInt ≤ 100000 := by omega
      by_cases hn0 : n.toInt = 0
      · simp [hM1Int, hMInt, hn0]
      · exact Int.mul_le_mul h1 h2 (by omega) (by omega)
  have hProdRange : C2Prop.inI64Range (m.toInt * m1.toInt) = true := by
    unfold C2Prop.inI64Range C2Prop.I64_MIN C2Prop.I64_MAX
    exact decide_eq_true ⟨by omega, by omega⟩
  let p : C2Prop.I64 := BitVec.ofInt 64 (m.toInt * m1.toInt)
  have hPInt : p.toInt = m.toInt * m1.toInt :=
    toInt_ofInt64_of_bound (m.toInt * m1.toInt) (by omega) (by omega)
  have hMul : C2Prop.i64MulChecked m m1 = .ok p := by
    simp only [C2Prop.i64MulChecked, hProdRange, ↓reduceIte, p]
  let q : C2Prop.I64 := BitVec.ofInt 64 (Int.tdiv p.toInt 2)
  have hQInt : q.toInt = Int.tdiv (n.toInt * (n.toInt - 1)) 2 := by
    have hDivBound : (-9223372036854775808 : Int) ≤ Int.tdiv p.toInt 2 ∧
        Int.tdiv p.toInt 2 ≤ 9223372036854775807 := by
      have hp0 : 0 ≤ p.toInt := by omega
      have hp1 : p.toInt ≤ 100000 * 100000 := by omega
      rw [Int.tdiv_eq_ediv_of_nonneg hp0]
      omega
    rw [toInt_ofInt64_of_bound _ hDivBound.1 hDivBound.2, hPInt, hM1Int, hMInt]
  have hDiv : C2Prop.i64DivChecked p 2#64 = .ok q := by
    have h2 : (2#64 : C2Prop.I64).toInt = 2 := rfl
    simp [C2Prop.i64DivChecked, C2Prop.I64_MIN, h2, q]
  refine ⟨.i64 q, (2 + 1) + ((1 + ((1 + 1 + 1) + 1) + 1) + 1 + 1), ?_, ?_⟩
  · apply C2Prop.Exec.call (env := [("n", .i32 n)])
    · rfl
    · apply C2Prop.ExecStmt.seqNormal (env1 := [("m", .i64 m), ("n", .i32 n)])
      · apply C2Prop.ExecStmt.declSome (v := .i64 m) (c := 2)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCast, m, bind, Except.bind]
        · rfl
      · apply C2Prop.ExecStmt.ret (v := .i64 q) (c := ((1 + ((1 + 1 + 1) + 1) + 1) + 1))
        dsimp only [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOpAll,
                    Functor.map, Except.map, bind, Except.bind]
        have hSub' : C2Prop.i64SubChecked m (BitVec.ofInt 64 1) = .ok m1 := hSub
        have hDiv' : C2Prop.i64DivChecked p (BitVec.ofInt 64 2) = .ok q := hDiv
        simp only [show ("m" == "m") = true from rfl, ↓reduceIte, hSub', hMul, hDiv']
    · rfl
  · simp [C2Prop.Val.toBitVec64, sum_i64Spec, hQInt]
