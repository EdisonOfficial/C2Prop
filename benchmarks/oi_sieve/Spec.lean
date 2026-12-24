import C2Prop

def isPrimeProp (n : Int) : Prop :=
  1 < n ∧ ∀ d : Int, 2 ≤ d → d * d ≤ n → n % d ≠ 0

open Classical in
noncomputable def countPrimes : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 1 => countPrimes n + (if isPrimeProp (n + 1 : Int) then 1 else 0)

def sieve_countPre (is_comp : List C2Prop.I32) (n : C2Prop.I32) : Prop :=
  0 ≤ n.toInt ∧
  n.toInt ≤ 100000 ∧
  n.toInt < is_comp.length

noncomputable def sieve_countSpec (_is_comp : List C2Prop.I32) (n : C2Prop.I32) : Int :=
  (countPrimes n.toNat : Int)
