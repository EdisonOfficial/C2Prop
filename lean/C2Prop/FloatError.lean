import C2Prop.Float

namespace C2Prop

/-- Exact rational value of a finite IEEE 754 binary64 number.
    Returns `none` for `NaN` and `±Inf` so specifications cannot silently treat
    special values as real numbers. -/
def f64ToRat (x : F64) : Option Rat :=
  if f64IsNaN x || f64IsInf x then none
  else if f64IsZero x then some 0
  else
    let s := f64Sign x
    let e := f64Exp x
    let f := f64Frac x
    let (sig, exp2) : Nat × Int :=
      if e == 0 then
        -- subnormal: f * 2^(-1022 - 52) = f * 2^(-1074)
        (f, (1 : Int) - (F64_EXP_BIAS : Int) - (F64_FRAC_BITS : Int))
      else
        -- normal: (2^52 + f) * 2^(e - 1023 - 52)
        (F64_HIDDEN_BIT ||| f, (e : Int) - (F64_EXP_BIAS : Int) - (F64_FRAC_BITS : Int))
    let mag : Rat :=
      if exp2 ≥ 0 then
        Rat.ofInt ((sig * (2 ^ exp2.toNat : Nat) : Nat) : Int)
      else
        Rat.divInt (sig : Int) ((2 ^ (-exp2).toNat : Nat) : Int)
    some (if s then -mag else mag)

/-- Exact absolute value for `Rat` (pure Lean 4 core, no Mathlib). -/
@[inline] def ratAbs (r : Rat) : Rat :=
  if r < 0 then -r else r

/-- IEEE 754 binary64 unit roundoff: `u = 2^(-53) ≈ 1.11e-16`. -/
def F64_UNIT_ROUNDOFF : Rat :=
  Rat.divInt 1 ((2 ^ 53 : Nat) : Int)

/-- Half of the smallest positive binary64 subnormal: `η = 2^(-1075)`. -/
def F64_SUBNORMAL_HALF : Rat :=
  Rat.divInt 1 ((2 ^ 1075 : Nat) : Int)

/-- Absolute error bound for rational values: `|actual - ideal| ≤ absTol`. -/
def ratAbsErr (actual ideal absTol : Rat) : Prop :=
  0 ≤ absTol ∧ ratAbs (actual - ideal) ≤ absTol

/-- Relative error bound for rational values: `|actual - ideal| ≤ relTol * |ideal|`. -/
def ratRelErr (actual ideal relTol : Rat) : Prop :=
  0 ≤ relTol ∧ ratAbs (actual - ideal) ≤ relTol * ratAbs ideal

/-- Mixed error bound (standard in numerical analysis / OJ floating-point judges):
    `|actual - ideal| ≤ absTol + relTol * |ideal|`. -/
def ratClose (actual ideal absTol relTol : Rat) : Prop :=
  0 ≤ absTol ∧ 0 ≤ relTol ∧ ratAbs (actual - ideal) ≤ absTol + relTol * ratAbs ideal

/-- A finite `F64` satisfies absolute error bound `absTol` relative to `ideal`. -/
def f64AbsErr (x : F64) (ideal absTol : Rat) : Prop :=
  ∃ r : Rat, f64ToRat x = some r ∧ ratAbsErr r ideal absTol

/-- A finite `F64` satisfies relative error bound `relTol` relative to `ideal`. -/
def f64RelErr (x : F64) (ideal relTol : Rat) : Prop :=
  ∃ r : Rat, f64ToRat x = some r ∧ ratRelErr r ideal relTol

/-- A finite `F64` satisfies mixed absolute/relative error bound relative to `ideal`. -/
def f64Close (x : F64) (ideal absTol relTol : Rat) : Prop :=
  ∃ r : Rat, f64ToRat x = some r ∧ ratClose r ideal absTol relTol

/-- Higham's standard IEEE 754 single-operation rounding error predicate:
    `actual = ideal * (1 + δ) + θ` with `|δ| ≤ u` and `|θ| ≤ η`. -/
def f64StandardRoundErr (x : F64) (ideal : Rat) : Prop :=
  ∃ r δ θ : Rat,
    f64ToRat x = some r ∧
    ratAbs δ ≤ F64_UNIT_ROUNDOFF ∧
    ratAbs θ ≤ F64_SUBNORMAL_HALF ∧
    r = ideal * (1 + δ) + θ

-- =========================================================================
-- Basic Rat abs & error-propagation combinators (pure Lean 4 core)
-- =========================================================================

theorem ratAbs_nonneg (r : Rat) : 0 ≤ ratAbs r := by
  unfold ratAbs
  split
  · rename_i h
    have h1 := Rat.neg_le_neg (Rat.le_of_lt h)
    simpa using h1
  · rename_i h
    exact Rat.not_lt.mp h

theorem ratAbs_zero : ratAbs 0 = 0 := by decide

theorem ratAbsErr_of_eq {r ideal eps : Rat} (hEps : 0 ≤ eps) (hEq : r = ideal) :
    ratAbsErr r ideal eps := by
  refine ⟨hEps, ?_⟩
  subst hEq
  rw [Rat.sub_self, ratAbs_zero]
  exact hEps

theorem ratClose_of_absErr {r ideal absTol relTol : Rat}
    (hRel : 0 ≤ relTol) (h : ratAbsErr r ideal absTol) :
    ratClose r ideal absTol relTol := by
  refine ⟨h.1, hRel, ?_⟩
  have hNonneg : 0 ≤ relTol * ratAbs ideal := Rat.mul_nonneg hRel (ratAbs_nonneg ideal)
  have hLe : absTol ≤ absTol + relTol * ratAbs ideal := by
    have := Rat.add_le_add_left (c := absTol) |>.mpr hNonneg
    simpa [Rat.add_zero] using this
  exact Rat.le_trans h.2 hLe

theorem f64ToRat_nan_none : f64ToRat F64_QNAN = none := by decide
theorem f64ToRat_pos_inf_none : f64ToRat F64_POS_INF = none := by decide
theorem f64ToRat_neg_inf_none : f64ToRat F64_NEG_INF = none := by decide
theorem f64ToRat_pos_zero : f64ToRat F64_POS_ZERO = some 0 := by decide
theorem f64ToRat_neg_zero : f64ToRat F64_NEG_ZERO = some 0 := by decide

/-- Concrete kernel-verified example: `fl(0.1) + fl(0.2) = 0x3FD3333333333334`
    has exact rational value `1351079888211149 / 2^52` and satisfies
    `|actual - 3/10| ≤ 2^(-53)`. -/
theorem f64_01_add_02_abs_err :
    let s := f64Add 0x3FB999999999999A#64 0x3FC999999999999A#64
    s = 0x3FD3333333333334#64 ∧
    f64ToRat s = some (Rat.divInt 1351079888211149 4503599627370496) ∧
    (1351079888211149 * 10 - 3 * 4503599627370496 : Int) * (2 ^ 53 : Int) ≤ (4503599627370496 * 10 : Int) := by
  refine ⟨rfl, rfl, by decide⟩

/-- Concrete kernel-verified example: `fl(1.0) / fl(3.0) = 0x3FD5555555555555`
    has exact rational value `6004799503160661 / 2^54` and satisfies
    `|actual - 1/3| ≤ 2^(-53)`. -/
theorem f64_1_div_3_abs_err :
    let q := f64Div 0x3FF0000000000000#64 0x4008000000000000#64
    q = 0x3FD5555555555555#64 ∧
    f64ToRat q = some (Rat.divInt 6004799503160661 18014398509481984) ∧
    (1 * 18014398509481984 - 6004799503160661 * 3 : Int) * (2 ^ 53 : Int) ≤ (18014398509481984 * 3 : Int) := by
  refine ⟨rfl, rfl, by decide⟩

end C2Prop
