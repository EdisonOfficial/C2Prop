import C2Prop

-- Both reads observe the increment. Both the result and x observe the sum.
def alias_sumSpec (x : C2Prop.U32) : Nat :=
  let y := x + 1
  ((y + y) + (y + y)).toNat
