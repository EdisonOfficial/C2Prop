def addSpec (a b : BitVec 32) : Nat :=
  (a.toNat + b.toNat) % (2 ^ 32)
