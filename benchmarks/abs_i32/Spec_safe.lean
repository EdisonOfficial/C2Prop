def abs_i32Pre (x : BitVec 32) : Prop :=
  x.toInt > -2147483648

def abs_i32Spec (x : BitVec 32) : Int :=
  if x.toInt < 0 then -x.toInt else x.toInt
