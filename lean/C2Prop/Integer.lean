namespace C2Prop

/-- Fixed-width 32-bit unsigned integer (C `unsigned int` on x86_64-linux-gnu). -/
abbrev U32 := BitVec 32

/-- Fixed-width 32-bit signed integer (two's complement, C `int` on x86_64-linux-gnu). -/
abbrev I32 := BitVec 32

/-- Signed 32-bit bounds in mathematical integers. -/
def I32_MIN : Int := -2147483648
def I32_MAX : Int :=  2147483647

/-- Check whether a mathematical integer fits in signed 32-bit range. -/
def inI32Range (n : Int) : Bool :=
  decide (I32_MIN ≤ n ∧ n ≤ I32_MAX)

/-- Variable identifier in the deep-embedded AST. -/
abbrev VarName := String

/-- Supported types (scalars, void, and disjoint logical arrays). -/
inductive CType where
  | void
  | u32
  | i32
  | u64
  | i64
  | f64
  | arrU32
  | arrI32
  | arrU64
  | arrI64
  | arrF64
  deriving Repr, DecidableEq, BEq

/-- Runtime values tagged by their C type.
    Arrays are modeled as disjoint owned `List` values; distinct array parameters
    cannot alias by construction. -/
inductive Val where
  | unit
  | u32 (v : U32)
  | i32 (v : I32)
  | u64 (v : BitVec 64)
  | i64 (v : BitVec 64)
  | f64 (v : BitVec 64)
  | arrU32 (xs : List U32)
  | arrI32 (xs : List I32)
  | arrU64 (xs : List (BitVec 64))
  | arrI64 (xs : List (BitVec 64))
  | arrF64 (xs : List (BitVec 64))
  deriving Repr, DecidableEq, BEq

def Val.type : Val → CType
  | .unit => .void
  | .u32 _ => .u32
  | .i32 _ => .i32
  | .u64 _ => .u64
  | .i64 _ => .i64
  | .f64 _ => .f64
  | .arrU32 _ => .arrU32
  | .arrI32 _ => .arrI32
  | .arrU64 _ => .arrU64
  | .arrI64 _ => .arrI64
  | .arrF64 _ => .arrF64

def Val.default : CType → Val
  | .void => .unit
  | .u32 => .u32 (0 : BitVec 32)
  | .i32 => .i32 (0 : BitVec 32)
  | .u64 => .u64 (0 : BitVec 64)
  | .i64 => .i64 (0 : BitVec 64)
  | .f64 => .f64 (0 : BitVec 64)
  | .arrU32 => .arrU32 []
  | .arrI32 => .arrI32 []
  | .arrU64 => .arrU64 []
  | .arrI64 => .arrI64 []
  | .arrF64 => .arrF64 []

/-- C truthiness: non-zero scalar is true, zero (±0.0 for f64) is false. -/
def Val.isTruthy : Val → Bool
  | .u32 v => v != (0 : BitVec 32)
  | .i32 v => v != (0 : BitVec 32)
  | .u64 v => v != (0 : BitVec 64)
  | .i64 v => v != (0 : BitVec 64)
  | .f64 v => (v.toNat &&& 0x7FFFFFFFFFFFFFFF) != 0
  | _ => false

def Val.toBitVec : Val → BitVec 32
  | .u32 v => v
  | .i32 v => v
  | _ => (0 : BitVec 32)

def Val.toBitVec64 : Val → BitVec 64
  | .u64 v => v
  | .i64 v => v
  | .f64 v => v
  | _ => (0 : BitVec 64)

/-- Execution error kinds (modeling C undefined behavior & bounds/type/scope errors). -/
inductive ExecError where
  | unboundVar (name : VarName)
  | arityMismatch (expected actual : Nat)
  | typeMismatch (expected actual : CType)
  | divByZero
  | signedOverflow
  | shiftOutOfRange (shift : Int)
  | outOfBounds (index : Int) (length : Nat)
  | notAnArray (name : VarName)
  | unsupportedCast (fromTy toTy : CType)
  deriving Repr, DecidableEq, BEq

-- =========================================================================
-- Unsigned 32-bit operations (modular arithmetic mod 2^32)
-- =========================================================================

@[inline] def u32Add (a b : U32) : U32 := a + b
@[inline] def u32Sub (a b : U32) : U32 := a - b
@[inline] def u32Mul (a b : U32) : U32 := a * b

def u32DivChecked (a b : U32) : Except ExecError Val :=
  if b == (0 : BitVec 32) then .error .divByZero
  else .ok (.u32 (a / b))

def u32ModChecked (a b : U32) : Except ExecError Val :=
  if b == (0 : BitVec 32) then .error .divByZero
  else .ok (.u32 (a % b))

/-- Unsigned left shift: C11 UB if shift count ≥ 32. -/
def u32ShlChecked (a b : U32) : Except ExecError Val :=
  if b.toNat ≥ 32 then .error (.shiftOutOfRange b.toNat)
  else .ok (.u32 (a <<< b.toNat))

/-- Unsigned logical right shift: C11 UB if shift count ≥ 32. -/
def u32ShrChecked (a b : U32) : Except ExecError Val :=
  if b.toNat ≥ 32 then .error (.shiftOutOfRange b.toNat)
  else .ok (.u32 (a >>> b.toNat))

-- =========================================================================
-- Signed 32-bit operations (strict UB detection for overflow / divByZero / shift)
-- =========================================================================

def i32NegChecked (a : I32) : Except ExecError Val :=
  let n := -a.toInt
  if inI32Range n then .ok (.i32 (BitVec.ofInt 32 n))
  else .error .signedOverflow

def i32AddChecked (a b : I32) : Except ExecError Val :=
  let n := a.toInt + b.toInt
  if inI32Range n then .ok (.i32 (BitVec.ofInt 32 n))
  else .error .signedOverflow

def i32SubChecked (a b : I32) : Except ExecError Val :=
  let n := a.toInt - b.toInt
  if inI32Range n then .ok (.i32 (BitVec.ofInt 32 n))
  else .error .signedOverflow

def i32MulChecked (a b : I32) : Except ExecError Val :=
  let n := a.toInt * b.toInt
  if inI32Range n then .ok (.i32 (BitVec.ofInt 32 n))
  else .error .signedOverflow

def i32DivChecked (a b : I32) : Except ExecError Val :=
  if b.toInt == 0 then .error .divByZero
  else if a.toInt == I32_MIN && b.toInt == -1 then .error .signedOverflow
  else .ok (.i32 (BitVec.ofInt 32 (Int.tdiv a.toInt b.toInt)))

def i32ModChecked (a b : I32) : Except ExecError Val :=
  if b.toInt == 0 then .error .divByZero
  else if a.toInt == I32_MIN && b.toInt == -1 then .error .signedOverflow
  else .ok (.i32 (BitVec.ofInt 32 (Int.tmod a.toInt b.toInt)))

/-- Signed left shift (C11 §6.5.7p4):
    UB if shift < 0, shift ≥ 32, lhs < 0, or lhs * 2^shift > I32_MAX. -/
def i32ShlChecked (a b : I32) : Except ExecError Val :=
  let s := b.toInt
  if s < 0 ∨ s ≥ 32 then .error (.shiftOutOfRange s)
  else if a.toInt < 0 then .error .signedOverflow
  else
    let n := a.toInt * (2 ^ s.toNat : Int)
    if inI32Range n then .ok (.i32 (BitVec.ofInt 32 n))
    else .error .signedOverflow

/-- Signed arithmetic right shift:
    UB if shift < 0 or shift ≥ 32 (matches two's-complement x86_64-linux-gnu `sar`). -/
def i32ShrChecked (a b : I32) : Except ExecError Val :=
  let s := b.toInt
  if s < 0 ∨ s ≥ 32 then .error (.shiftOutOfRange s)
  else .ok (.i32 (a.sshiftRight s.toNat))

/-- C relational/equality/logical operators yield `int` 1 (true) or 0 (false). -/
def boolToI32 (b : Bool) : Val :=
  .i32 (if b then (1 : BitVec 32) else (0 : BitVec 32))

/-- Bounds-checked array read. -/
def arrayGetChecked (arr : Val) (idx : Val) : Except ExecError Val :=
  match idx with
  | .i32 i =>
      let ix := i.toInt
      match arr with
      | .arrI32 xs =>
          if h : 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.i32 xs[ix.toNat])
          else .error (.outOfBounds ix xs.length)
      | .arrU32 xs =>
          if h : 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.u32 xs[ix.toNat])
          else .error (.outOfBounds ix xs.length)
      | .arrI64 xs =>
          if h : 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.i64 xs[ix.toNat])
          else .error (.outOfBounds ix xs.length)
      | .arrU64 xs =>
          if h : 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.u64 xs[ix.toNat])
          else .error (.outOfBounds ix xs.length)
      | .arrF64 xs =>
          if h : 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.f64 xs[ix.toNat])
          else .error (.outOfBounds ix xs.length)
      | other => .error (.typeMismatch .arrI32 other.type)
  | .u32 i | .u64 i =>
      let ix := i.toNat
      match arr with
      | .arrI32 xs =>
          if h : ix < xs.length then .ok (.i32 xs[ix])
          else .error (.outOfBounds ix xs.length)
      | .arrU32 xs =>
          if h : ix < xs.length then .ok (.u32 xs[ix])
          else .error (.outOfBounds ix xs.length)
      | .arrI64 xs =>
          if h : ix < xs.length then .ok (.i64 xs[ix])
          else .error (.outOfBounds ix xs.length)
      | .arrU64 xs =>
          if h : ix < xs.length then .ok (.u64 xs[ix])
          else .error (.outOfBounds ix xs.length)
      | .arrF64 xs =>
          if h : ix < xs.length then .ok (.f64 xs[ix])
          else .error (.outOfBounds ix xs.length)
      | other => .error (.typeMismatch .arrU32 other.type)
  | .i64 i =>
      let ix := i.toInt
      match arr with
      | .arrI32 xs =>
          if h : 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.i32 xs[ix.toNat])
          else .error (.outOfBounds ix xs.length)
      | .arrU32 xs =>
          if h : 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.u32 xs[ix.toNat])
          else .error (.outOfBounds ix xs.length)
      | .arrI64 xs =>
          if h : 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.i64 xs[ix.toNat])
          else .error (.outOfBounds ix xs.length)
      | .arrU64 xs =>
          if h : 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.u64 xs[ix.toNat])
          else .error (.outOfBounds ix xs.length)
      | .arrF64 xs =>
          if h : 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.f64 xs[ix.toNat])
          else .error (.outOfBounds ix xs.length)
      | other => .error (.typeMismatch .arrI64 other.type)
  | other => .error (.typeMismatch .i32 other.type)

/-- Bounds-checked array write (pure functional update). -/
def arraySetChecked (arr : Val) (idx : Val) (elem : Val) : Except ExecError Val :=
  match idx with
  | .i32 i =>
      let ix := i.toInt
      match arr, elem with
      | .arrI32 xs, .i32 v =>
          if 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.arrI32 (xs.set ix.toNat v))
          else .error (.outOfBounds ix xs.length)
      | .arrU32 xs, .u32 v =>
          if 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.arrU32 (xs.set ix.toNat v))
          else .error (.outOfBounds ix xs.length)
      | .arrI64 xs, .i64 v =>
          if 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.arrI64 (xs.set ix.toNat v))
          else .error (.outOfBounds ix xs.length)
      | .arrU64 xs, .u64 v =>
          if 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.arrU64 (xs.set ix.toNat v))
          else .error (.outOfBounds ix xs.length)
      | .arrF64 xs, .f64 v =>
          if 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.arrF64 (xs.set ix.toNat v))
          else .error (.outOfBounds ix xs.length)
      | a, b => .error (.typeMismatch a.type b.type)
  | .u32 i | .u64 i =>
      let ix := i.toNat
      match arr, elem with
      | .arrI32 xs, .i32 v =>
          if ix < xs.length then .ok (.arrI32 (xs.set ix v))
          else .error (.outOfBounds ix xs.length)
      | .arrU32 xs, .u32 v =>
          if ix < xs.length then .ok (.arrU32 (xs.set ix v))
          else .error (.outOfBounds ix xs.length)
      | .arrI64 xs, .i64 v =>
          if ix < xs.length then .ok (.arrI64 (xs.set ix v))
          else .error (.outOfBounds ix xs.length)
      | .arrU64 xs, .u64 v =>
          if ix < xs.length then .ok (.arrU64 (xs.set ix v))
          else .error (.outOfBounds ix xs.length)
      | .arrF64 xs, .f64 v =>
          if ix < xs.length then .ok (.arrF64 (xs.set ix v))
          else .error (.outOfBounds ix xs.length)
      | a, b => .error (.typeMismatch a.type b.type)
  | .i64 i =>
      let ix := i.toInt
      match arr, elem with
      | .arrI32 xs, .i32 v =>
          if 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.arrI32 (xs.set ix.toNat v))
          else .error (.outOfBounds ix xs.length)
      | .arrU32 xs, .u32 v =>
          if 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.arrU32 (xs.set ix.toNat v))
          else .error (.outOfBounds ix xs.length)
      | .arrI64 xs, .i64 v =>
          if 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.arrI64 (xs.set ix.toNat v))
          else .error (.outOfBounds ix xs.length)
      | .arrU64 xs, .u64 v =>
          if 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.arrU64 (xs.set ix.toNat v))
          else .error (.outOfBounds ix xs.length)
      | .arrF64 xs, .f64 v =>
          if 0 ≤ ix ∧ ix.toNat < xs.length then .ok (.arrF64 (xs.set ix.toNat v))
          else .error (.outOfBounds ix xs.length)
      | a, b => .error (.typeMismatch a.type b.type)
  | other => .error (.typeMismatch .i32 other.type)

end C2Prop
