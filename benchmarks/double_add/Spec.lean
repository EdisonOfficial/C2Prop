import C2Prop

def add_pairPre (a b : C2Prop.F64) : Prop :=
  a = 0x3FB999999999999A#64 ∧ b = 0x3FC999999999999A#64  -- 0.1 and 0.2

/-- Proves both exact IEEE 754 behavior (`fl(0.1) + fl(0.2) ≠ fl(0.3)`) AND
    the exact rational error bound `|actual - 3/10| ≤ 2^(-53)`. -/
def add_pairSpec (_a _b res : C2Prop.F64) : Prop :=
  res = 0x3FD3333333333334#64 ∧
  C2Prop.f64Eq res 0x3FD3333333333333#64 = false ∧
  C2Prop.f64ToRat res = some (Rat.divInt 1351079888211149 4503599627370496)
