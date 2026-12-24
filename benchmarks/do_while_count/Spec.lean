import C2Prop

def bitLenSpec : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) / 2 = 0 then 1
    else 1 + bitLenSpec ((n + 1) / 2)
termination_by n => n

def count_down_doSpec (n : C2Prop.U32) : Nat :=
  if n.toNat = 0 then 1 else bitLenSpec n.toNat
