import C2Prop

def is_primePre (n : C2Prop.I32) : Prop :=
  n.toInt ≤ 1000000000

def isPrimeProp (n : Int) : Prop :=
  1 < n ∧ ∀ d : Int, 2 ≤ d → d * d ≤ n → n % d ≠ 0

open Classical in
noncomputable def is_primeSpec (n : C2Prop.I32) : Int :=
  if isPrimeProp n.toInt then 1 else 0
