import C2Prop

def rec_gcdPre (a : C2Prop.I32) (b : C2Prop.I32) : Prop :=
  0 ≤ a.toInt ∧ 0 ≤ b.toInt

def rec_gcdSpec (a : C2Prop.I32) (b : C2Prop.I32) : Int :=
  (Nat.gcd a.toNat b.toNat : Int)
