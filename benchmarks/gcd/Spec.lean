def gcdSpec (a b : BitVec 32) : Nat :=
  Nat.gcd a.toNat b.toNat
