import C2Prop

def sum_i64Pre (n : C2Prop.I32) : Prop :=
  0 ≤ n.toInt ∧ n.toInt ≤ 100000

def sum_i64Spec (n : C2Prop.I32) : Int :=
  Int.tdiv (n.toInt * (n.toInt - 1)) 2
