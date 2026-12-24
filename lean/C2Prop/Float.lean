namespace C2Prop

/-- IEEE 754 binary64 (C `double` on x86_64-linux-gnu) bit-level representation.
    Bit 63: sign (1 bit)
    Bits 62..52: biased exponent (11 bits, bias = 1023)
    Bits 51..0: fraction / trailing significand (52 bits) -/
abbrev F64 := BitVec 64

def F64_EXP_BIAS : Nat := 1023
def F64_EXP_MAX  : Nat := 2047      -- 0x7FF: Inf or NaN
def F64_FRAC_BITS : Nat := 52
def F64_HIDDEN_BIT : Nat := 1 <<< 52  -- 2^52

-- Canonical IEEE 754 binary64 bit patterns
def F64_POS_ZERO : F64 := 0x0000000000000000#64
def F64_NEG_ZERO : F64 := 0x8000000000000000#64
def F64_POS_INF  : F64 := 0x7FF0000000000000#64
def F64_NEG_INF  : F64 := 0xFFF0000000000000#64
def F64_QNAN     : F64 := 0x7FF8000000000000#64
def F64_SIGN_MASK : F64 := 0x8000000000000000#64
def F64_MAG_MASK  : F64 := 0x7FFFFFFFFFFFFFFF#64

@[inline] def f64Sign (x : F64) : Bool :=
  (x.toNat >>> 63) == 1

@[inline] def f64Exp (x : F64) : Nat :=
  (x.toNat >>> 52) &&& 0x7FF

@[inline] def f64Frac (x : F64) : Nat :=
  x.toNat &&& ((1 <<< 52) - 1)

@[inline] def f64Mag (x : F64) : Nat :=
  x.toNat &&& 0x7FFFFFFFFFFFFFFF

@[inline] def f64Pack (sign : Bool) (exp frac : Nat) : F64 :=
  let s := if sign then 1 <<< 63 else 0
  BitVec.ofNat 64 (s ||| ((exp &&& 0x7FF) <<< 52) ||| (frac &&& ((1 <<< 52) - 1)))

-- =========================================================================
-- IEEE 754 classification predicates
-- =========================================================================

@[inline] def f64IsNaN (x : F64) : Bool :=
  f64Exp x == F64_EXP_MAX && f64Frac x != 0

@[inline] def f64IsInf (x : F64) : Bool :=
  f64Exp x == F64_EXP_MAX && f64Frac x == 0

@[inline] def f64IsZero (x : F64) : Bool :=
  f64Mag x == 0

@[inline] def f64IsSubnormal (x : F64) : Bool :=
  f64Exp x == 0 && f64Frac x != 0

@[inline] def f64IsNormal (x : F64) : Bool :=
  let e := f64Exp x
  e != 0 && e != F64_EXP_MAX

@[inline] def f64IsFinite (x : F64) : Bool :=
  f64Exp x != F64_EXP_MAX

-- =========================================================================
-- Exact bit-level unary operations
-- =========================================================================

/-- IEEE 754 negation: flips the sign bit (exact for ±0.0, ±Inf, and NaN). -/
@[inline] def f64Neg (x : F64) : F64 :=
  x ^^^ F64_SIGN_MASK

/-- IEEE 754 absolute value: clears the sign bit. -/
@[inline] def f64Abs (x : F64) : F64 :=
  x &&& F64_MAG_MASK

/-- Truthiness in C: non-zero (including NaN, ±Inf, subnormals) is true; ±0.0 is false. -/
@[inline] def f64IsTruthy (x : F64) : Bool :=
  !f64IsZero x

-- =========================================================================
-- Exact IEEE 754 total-order-aware comparison semantics
-- =========================================================================

/-- IEEE 754 unordered-aware comparison.
    Returns `none` if either operand is NaN.
    Otherwise returns `some .eq` (including -0.0 == +0.0), `some .lt`, or `some .gt`. -/
def f64Compare (a b : F64) : Option Ordering :=
  if f64IsNaN a || f64IsNaN b then none
  else if f64IsZero a && f64IsZero b then some .eq
  else
    let sa := f64Sign a
    let sb := f64Sign b
    if sa && !sb then some .lt
    else if !sa && sb then some .gt
    else
      let ma := f64Mag a
      let mb := f64Mag b
      if ma == mb then some .eq
      else if !sa then
        some (if ma < mb then .lt else .gt)
      else
        some (if ma > mb then .lt else .gt)

@[inline] def f64Eq (a b : F64) : Bool :=
  f64Compare a b == some .eq

@[inline] def f64Ne (a b : F64) : Bool :=
  f64Compare a b != some .eq

@[inline] def f64Lt (a b : F64) : Bool :=
  f64Compare a b == some .lt

@[inline] def f64Le (a b : F64) : Bool :=
  match f64Compare a b with
  | some .lt | some .eq => true
  | _ => false

@[inline] def f64Gt (a b : F64) : Bool :=
  f64Compare a b == some .gt

@[inline] def f64Ge (a b : F64) : Bool :=
  match f64Compare a b with
  | some .gt | some .eq => true
  | _ => false

-- =========================================================================
-- Pure-Lean IEEE 754 Round-to-Nearest-Even (RNE) soft-float arithmetic
-- =========================================================================

/-- Decode a finite non-zero F64 into `(sign, unbiased_exp, sig)` where
    value = (-1)^sign * sig * 2^(unbiased_exp - 52). -/
private def f64DecodeFinite (x : F64) : Bool × Int × Nat :=
  let s := f64Sign x
  let e := f64Exp x
  let f := f64Frac x
  if e == 0 then
    (s, 1 - (F64_EXP_BIAS : Int), f)
  else
    (s, (e : Int) - (F64_EXP_BIAS : Int), F64_HIDDEN_BIT ||| f)

/-- Right-shift `sig` by `k` bits, returning `(shifted, sticky_bit)`. -/
private def shiftRightSticky (sig : Nat) (k : Nat) : Nat × Bool :=
  if k == 0 then (sig, false)
  else if k ≥ 128 then (0, sig != 0)
  else
    let q := sig >>> k
    let mask := (1 <<< k) - 1
    (q, (sig &&& mask) != 0)

/-- Normalize and pack `(sign, exp, sig, sticky)` with Round-to-Nearest-Even (RNE).
    Value before rounding is `(-1)^sign * sig * 2^(exp - 52)` (with optional extra sticky bit). -/
private def f64RoundPackRNE (sign : Bool) (exp : Int) (sig : Nat) (sticky : Bool) : F64 :=
  if sig == 0 && !sticky then
    f64Pack sign 0 0
  else
    -- Work with 3 extra guard/round/sticky bits (total 55-bit target significand before final rounding)
    let rec normUp (e : Int) (m : Nat) (stk : Bool) (fuel : Nat) : Int × Nat × Bool :=
      match fuel with
      | 0 => (e, m, stk)
      | fuel + 1 =>
          if m < (1 <<< 55) then (e, m, stk)
          else
            let lsb := (m &&& 1) != 0
            normUp (e + 1) (m >>> 1) (stk || lsb) fuel
    let rec normDown (e : Int) (m : Nat) (fuel : Nat) : Int × Nat :=
      match fuel with
      | 0 => (e, m)
      | fuel + 1 =>
          if m ≥ (1 <<< 54) ∨ e ≤ (1 - (F64_EXP_BIAS : Int)) then (e, m)
          else normDown (e - 1) (m <<< 1) fuel
    let (e1, m1, stk1) :=
      if sig ≥ (1 <<< 55) then
        normUp exp sig sticky 2048
      else
        let (e', m') := normDown exp sig 2048
        (e', m', sticky)
    -- Handle subnormal range: shift right if unbiased exponent < -1022
    let minExp : Int := 1 - (F64_EXP_BIAS : Int)
    let (e2, m2, stk2) :=
      if e1 < minExp then
        let shift := (minExp - e1).toNat
        let (q, s) := shiftRightSticky m1 shift
        (minExp, q, stk1 || s)
      else (e1, m1, stk1)
    -- Round from 55 bits down to 53 bits (guard = bit 1, round = bit 0, sticky = stk2)
    let rem := m2 &&& 0x3
    let q := m2 >>> 2
    let roundBit := rem ≥ 2
    let stickyFinal := (rem &&& 1) != 0 || stk2
    let inc :=
      if !roundBit then false
      else if stickyFinal then true
      else (q &&& 1) == 1 -- ties to even
    let qRounded := if inc then q + 1 else q
    let (e3, q3) :=
      if qRounded ≥ (1 <<< 53) then (e2 + 1, qRounded >>> 1)
      else (e2, qRounded)
    let biasedExp := e3 + (F64_EXP_BIAS : Int)
    if biasedExp ≥ (F64_EXP_MAX : Int) then
      f64Pack sign F64_EXP_MAX 0 -- overflow to ±Inf
    else if q3 == 0 then
      f64Pack sign 0 0
    else if q3 < F64_HIDDEN_BIT then
      f64Pack sign 0 q3          -- subnormal
    else
      f64Pack sign biasedExp.toNat (q3 &&& ((1 <<< 52) - 1))

/-- IEEE 754 binary64 addition (Round-to-Nearest-Even). -/
def f64Add (a b : F64) : F64 :=
  if f64IsNaN a || f64IsNaN b then F64_QNAN
  else if f64IsInf a && f64IsInf b then
    if f64Sign a == f64Sign b then a else F64_QNAN
  else if f64IsInf a then a
  else if f64IsInf b then b
  else if f64IsZero a && f64IsZero b then
    if f64Sign a && f64Sign b then F64_NEG_ZERO else F64_POS_ZERO
  else if f64IsZero a then b
  else if f64IsZero b then a
  else
    let (sa, ea, ma) := f64DecodeFinite a
    let (sb, eb, mb) := f64DecodeFinite b
    -- Align with 2 extra guard/round bits
    let (s1, e1, m1, s2, e2, m2) :=
      if ea ≥ eb then (sa, ea, ma <<< 2, sb, eb, mb <<< 2)
      else (sb, eb, mb <<< 2, sa, ea, ma <<< 2)
    let diff := (e1 - e2).toNat
    let (m2Aligned, stk) := shiftRightSticky m2 diff
    if s1 == s2 then
      f64RoundPackRNE s1 e1 (m1 + m2Aligned) stk
    else
      if m1 > m2Aligned then
        let mDiff := m1 - m2Aligned - (if stk then 1 else 0)
        f64RoundPackRNE s1 e1 mDiff stk
      else if m1 == m2Aligned && !stk then
        F64_POS_ZERO -- exact cancellation in RNE yields +0.0
      else
        let mDiff := m2Aligned - m1
        f64RoundPackRNE s2 e1 mDiff stk

/-- IEEE 754 binary64 subtraction: `a - b = a + (-b)`. -/
@[inline] def f64Sub (a b : F64) : F64 :=
  f64Add a (f64Neg b)

/-- IEEE 754 binary64 multiplication (Round-to-Nearest-Even). -/
def f64Mul (a b : F64) : F64 :=
  let sign := xor (f64Sign a) (f64Sign b)
  if f64IsNaN a || f64IsNaN b then F64_QNAN
  else if (f64IsInf a && f64IsZero b) || (f64IsZero a && f64IsInf b) then F64_QNAN
  else if f64IsInf a || f64IsInf b then f64Pack sign F64_EXP_MAX 0
  else if f64IsZero a || f64IsZero b then f64Pack sign 0 0
  else
    let (_, ea, ma) := f64DecodeFinite a
    let (_, eb, mb) := f64DecodeFinite b
    -- Product has up to 106 bits representing ma * mb * 2^(ea + eb - 104)
    let prod := ma * mb
    -- Shift right by 50 bits so value is in the same 54-bit (52+2 guard) scale as f64RoundPackRNE
    let (q, stk) := shiftRightSticky prod 50
    f64RoundPackRNE sign (ea + eb) q stk

/-- IEEE 754 binary64 division (Round-to-Nearest-Even). -/
def f64Div (a b : F64) : F64 :=
  let sign := xor (f64Sign a) (f64Sign b)
  if f64IsNaN a || f64IsNaN b then F64_QNAN
  else if (f64IsInf a && f64IsInf b) || (f64IsZero a && f64IsZero b) then F64_QNAN
  else if f64IsInf a then f64Pack sign F64_EXP_MAX 0
  else if f64IsZero b then f64Pack sign F64_EXP_MAX 0 -- non-zero / ±0.0 = ±Inf
  else if f64IsInf b || f64IsZero a then f64Pack sign 0 0
  else
    let (_, ea, ma) := f64DecodeFinite a
    let (_, eb, mb) := f64DecodeFinite b
    -- Scale numerator by 2^54 so quotient targets 54-bit (52+2 guard) scale
    let num := ma <<< 54
    let q := num / mb
    let r := num % mb
    f64RoundPackRNE sign (ea - eb) q (r != 0)

-- =========================================================================
-- Kernel-verified IEEE 754 sanity theorems (zero axioms, zero sorry)
-- =========================================================================

theorem f64_nan_ne_self : f64Eq F64_QNAN F64_QNAN = false := by decide
theorem f64_nan_neq_self : f64Ne F64_QNAN F64_QNAN = true := by decide
theorem f64_nan_not_lt_zero : f64Lt F64_QNAN F64_POS_ZERO = false := by decide
theorem f64_neg_zero_eq_pos_zero : f64Eq F64_NEG_ZERO F64_POS_ZERO = true := by decide
theorem f64_neg_zero_not_lt_pos_zero : f64Lt F64_NEG_ZERO F64_POS_ZERO = false := by decide
theorem f64_neg_pos_inf : f64Neg F64_POS_INF = F64_NEG_INF := by decide
theorem f64_abs_neg_inf : f64Abs F64_NEG_INF = F64_POS_INF := by decide
theorem f64_zero_div_zero_is_nan : f64IsNaN (f64Div F64_POS_ZERO F64_POS_ZERO) = true := by decide
theorem f64_inf_div_inf_is_nan : f64IsNaN (f64Div F64_POS_INF F64_POS_INF) = true := by decide
theorem f64_inf_sub_inf_is_nan : f64IsNaN (f64Sub F64_POS_INF F64_POS_INF) = true := by decide
theorem f64_zero_mul_inf_is_nan : f64IsNaN (f64Mul F64_POS_ZERO F64_POS_INF) = true := by decide

theorem f64_neg_involutive (x : F64) : f64Neg (f64Neg x) = x := by
  simp only [f64Neg, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

end C2Prop
