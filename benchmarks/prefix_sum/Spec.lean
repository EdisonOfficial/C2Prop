import C2Prop

def prefix_sumPre (a out : List (BitVec 32)) (n : BitVec 32) : Prop :=
  0 ≤ n.toInt ∧ n.toInt ≤ 1000 ∧
  n.toInt ≤ a.length ∧ n.toInt ≤ out.length ∧
  ∀ (i : Nat) (h : i < a.length), -1000 ≤ a[i].toInt ∧ a[i].toInt ≤ 1000

def prefix_sumSpec (_a origOut : List (BitVec 32)) (n : BitVec 32) (envOut : C2Prop.Env) : Prop :=
  match envOut.lookup "out" with
  | some (.arrI32 res) => res.length = origOut.length ∧ n.toInt ≤ res.length
  | _ => False
