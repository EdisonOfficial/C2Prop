import C2Prop

def reverse_arrayPre (a : List C2Prop.I32) (n : C2Prop.I32) : Prop :=
  0 ≤ n.toInt ∧ n.toInt ≤ a.length

def reverse_arraySpec (a : List C2Prop.I32) (n : C2Prop.I32) (envOut : C2Prop.Env) : Prop :=
  ∃ (a' : List C2Prop.I32),
    envOut.lookup "a" = some (.arrI32 a') ∧
    a'.length = a.length ∧
    (∀ (i : Nat) (h1 : i < a'.length) (h2 : n.toNat - 1 - i < a.length),
      i < n.toNat → a'[i] = a[n.toNat - 1 - i]) ∧
    (∀ (i : Nat) (h1 : i < a'.length) (h2 : i < a.length),
      n.toNat ≤ i → a'[i] = a[i])
