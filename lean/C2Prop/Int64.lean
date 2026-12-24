import C2Prop.Integer

namespace C2Prop

/-- Fixed-width 64-bit unsigned integer (C `unsigned long long` / `uint64_t` on x86_64-linux-gnu). -/
abbrev U64 := BitVec 64

/-- Fixed-width 64-bit signed integer (two's complement, C `long long` / `int64_t`). -/
abbrev I64 := BitVec 64

def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int :=  9223372036854775807

def inI64Range (n : Int) : Bool :=
  decide (I64_MIN ≤ n ∧ n ≤ I64_MAX)

-- =========================================================================
-- Unsigned 64-bit modular arithmetic (mod 2^64) & checked div/mod/shift
-- =========================================================================

@[inline] def u64Add (a b : U64) : U64 := a + b
@[inline] def u64Sub (a b : U64) : U64 := a - b
@[inline] def u64Mul (a b : U64) : U64 := a * b

def u64DivChecked (a b : U64) : Except ExecError U64 :=
  if b == (0 : BitVec 64) then .error .divByZero
  else .ok (a / b)

def u64ModChecked (a b : U64) : Except ExecError U64 :=
  if b == (0 : BitVec 64) then .error .divByZero
  else .ok (a % b)

def u64ShlChecked (a b : U64) : Except ExecError U64 :=
  if b.toNat ≥ 64 then .error (.shiftOutOfRange b.toNat)
  else .ok (a <<< b.toNat)

def u64ShrChecked (a b : U64) : Except ExecError U64 :=
  if b.toNat ≥ 64 then .error (.shiftOutOfRange b.toNat)
  else .ok (a >>> b.toNat)

-- =========================================================================
-- Signed 64-bit arithmetic (strict C11 UB detection)
-- =========================================================================

def i64NegChecked (a : I64) : Except ExecError I64 :=
  let n := -a.toInt
  if inI64Range n then .ok (BitVec.ofInt 64 n)
  else .error .signedOverflow

def i64AddChecked (a b : I64) : Except ExecError I64 :=
  let n := a.toInt + b.toInt
  if inI64Range n then .ok (BitVec.ofInt 64 n)
  else .error .signedOverflow

def i64SubChecked (a b : I64) : Except ExecError I64 :=
  let n := a.toInt - b.toInt
  if inI64Range n then .ok (BitVec.ofInt 64 n)
  else .error .signedOverflow

def i64MulChecked (a b : I64) : Except ExecError I64 :=
  let n := a.toInt * b.toInt
  if inI64Range n then .ok (BitVec.ofInt 64 n)
  else .error .signedOverflow

def i64DivChecked (a b : I64) : Except ExecError I64 :=
  if b.toInt == 0 then .error .divByZero
  else if a.toInt == I64_MIN && b.toInt == -1 then .error .signedOverflow
  else .ok (BitVec.ofInt 64 (Int.tdiv a.toInt b.toInt))

def i64ModChecked (a b : I64) : Except ExecError I64 :=
  if b.toInt == 0 then .error .divByZero
  else if a.toInt == I64_MIN && b.toInt == -1 then .error .signedOverflow
  else .ok (BitVec.ofInt 64 (Int.tmod a.toInt b.toInt))

def i64ShlChecked (a b : I64) : Except ExecError I64 :=
  let s := b.toInt
  if s < 0 ∨ s ≥ 64 then .error (.shiftOutOfRange s)
  else if a.toInt < 0 then .error .signedOverflow
  else
    let n := a.toInt * (2 ^ s.toNat : Int)
    if inI64Range n then .ok (BitVec.ofInt 64 n)
    else .error .signedOverflow

def i64ShrChecked (a b : I64) : Except ExecError I64 :=
  let s := b.toInt
  if s < 0 ∨ s ≥ 64 then .error (.shiftOutOfRange s)
  else .ok (a.sshiftRight s.toNat)

-- =========================================================================
-- Safe 32 <-> 64 width conversions
-- =========================================================================

@[inline] def i32ToI64 (a : I32) : I64 := a.signExtend 64
@[inline] def u32ToU64 (a : U32) : U64 := a.zeroExtend 64

def i64ToI32Checked (a : I64) : Except ExecError I32 :=
  if inI32Range a.toInt then .ok (BitVec.ofInt 32 a.toInt)
  else .error .signedOverflow

-- =========================================================================
-- Kernel-verified sanity theorems
-- =========================================================================

/-- Widening `int32` to `int64` prevents the classic `n * (n - 1) / 2` overflow at `n = 65536`. -/
theorem i64_sum_65536_no_overflow :
    let n64 : I64 := i32ToI64 (BitVec.ofInt 32 65536)
    let nm1 : I64 := BitVec.ofInt 64 65535
    (do
      let p ← i64MulChecked n64 nm1
      i64DivChecked p (BitVec.ofInt 64 2)) = .ok (BitVec.ofInt 64 2147450880) := by
  rfl

theorem i64_shift_64_is_ub :
    i64ShlChecked (BitVec.ofInt 64 1) (BitVec.ofInt 64 64) = .error (.shiftOutOfRange 64) := by
  rfl

theorem u64_div_zero_is_ub :
    u64DivChecked (1#64) (0#64) = .error .divByZero := by
  rfl

end C2Prop
