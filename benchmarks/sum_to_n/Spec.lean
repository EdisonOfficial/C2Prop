def sum_to_nSpec (n : BitVec 32) : Nat :=
  (n.toNat * (n.toNat + 1) / 2) % 4294967296
