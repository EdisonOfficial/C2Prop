def max2Spec (a b : BitVec 32) : Int :=
  if a.toInt ≥ b.toInt then a.toInt else b.toInt
