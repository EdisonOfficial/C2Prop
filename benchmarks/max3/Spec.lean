def max3Spec (a b c : BitVec 32) : Int :=
  max (max a.toInt b.toInt) c.toInt
