import C2Prop

def fast_pow_modPre (_base _exp mod : C2Prop.U32) : Prop :=
  0 < mod.toNat ∧ mod.toNat ≤ 65535

def powModSpec (b e m : Nat) : Nat :=
  (b ^ e) % m

def fast_pow_modSpec (base exp mod : C2Prop.U32) : Nat :=
  powModSpec base.toNat exp.toNat mod.toNat
