import C2Prop

def is_evenPre (n : C2Prop.I32) : Prop :=
  0 ≤ n.toInt ∧ n.toInt ≤ 1000

def is_evenSpec (n : C2Prop.I32) : Int :=
  if n.toNat % 2 = 0 then 1 else 0
