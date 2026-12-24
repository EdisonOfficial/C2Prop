def sum_i32Pre (n : BitVec 32) : Prop :=
  4 ≤ n.toInt ∧ n.toInt ≤ 65536
