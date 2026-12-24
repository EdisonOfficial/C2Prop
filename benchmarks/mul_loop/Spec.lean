def mul_loopSpec (a b : BitVec 32) : Nat :=
  (a.toNat * b.toNat) % 4294967296
