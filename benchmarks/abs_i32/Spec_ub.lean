def abs_i32Spec (x : BitVec 32) : Int :=
  if x.toInt < 0 then -x.toInt else x.toInt
