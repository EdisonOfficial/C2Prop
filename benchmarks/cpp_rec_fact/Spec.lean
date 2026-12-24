import C2Prop

def mathFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * mathFact n

def factPre (n : C2Prop.I32) : Prop :=
  0 ≤ n.toInt ∧ n.toInt ≤ 12

def factSpec (n : C2Prop.I32) : Int :=
  (mathFact n.toNat : Int)
