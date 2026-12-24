import C2Prop

def shift_u32Pre (_x _s : C2Prop.U32) : Prop := True

def shift_u32Spec (x s : C2Prop.U32) : Nat :=
  (x.toNat * (2 ^ s.toNat)) % (2 ^ 32)
