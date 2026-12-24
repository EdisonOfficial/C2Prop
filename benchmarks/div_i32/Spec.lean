def div_i32Spec (a b : BitVec 32) : Int :=
  Int.tdiv a.toInt b.toInt
