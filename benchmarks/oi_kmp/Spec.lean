import C2Prop

/-- `len` is a valid proper border length of the prefix `s[0..i]`. -/
def isBorder (s : List C2Prop.I32) (i : Nat) (len : Nat) : Prop :=
  len ≤ i ∧
  ∀ (t : Nat) (h1 : t < s.length) (h2 : i + 1 - len + t < s.length),
    t < len → s[t] = s[i + 1 - len + t]

/-- A prefix-table entry is the greatest proper border length. -/
def longestBorder (s : List C2Prop.I32) (i len : Nat) : Prop :=
  isBorder s i len ∧ ∀ k, isBorder s i k → k ≤ len

def kmp_prefixPre (s : List C2Prop.I32) (pi : List C2Prop.I32) (n : C2Prop.I32) : Prop :=
  0 ≤ n.toInt ∧
  n.toInt ≤ s.length ∧
  n.toInt ≤ pi.length ∧
  n.toInt ≤ 1000000000

def kmp_prefixSpec (s : List C2Prop.I32) (pi : List C2Prop.I32) (n : C2Prop.I32) (envOut : C2Prop.Env) : Prop :=
  ∃ pi' : List C2Prop.I32,
    envOut.lookup "pi" = some (.arrI32 pi') ∧
    pi'.length = pi.length ∧
    (∀ (i : Nat) (hi : i < pi'.length), i < n.toNat →
      0 ≤ pi'[i].toInt ∧ pi'[i].toInt ≤ i ∧ longestBorder s i pi'[i].toNat) ∧
    (∀ (i : Nat) (h1 : i < pi'.length) (h2 : i < pi.length),
      n.toNat ≤ i → pi'[i] = pi[i])
