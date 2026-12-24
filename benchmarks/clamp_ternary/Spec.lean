import C2Prop

def clamp_i32Pre (_x lo hi : C2Prop.I32) : Prop :=
  lo.toInt ≤ hi.toInt

def clamp_i32Spec (x lo hi : C2Prop.I32) : Int :=
  if x.toInt < lo.toInt then lo.toInt
  else if x.toInt > hi.toInt then hi.toInt
  else x.toInt
