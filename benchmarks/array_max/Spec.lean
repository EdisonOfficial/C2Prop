def array_maxPre (a : List (BitVec 32)) (n : BitVec 32) : Prop :=
  1 ≤ n.toInt ∧ n.toInt ≤ a.length

def array_maxAux (a : List (BitVec 32)) (n i : Nat) (cur : Int) : Int :=
  if h : i < n then
    if h2 : i < a.length then
      let v := a[i].toInt
      array_maxAux a n (i + 1) (if v > cur then v else cur)
    else cur
  else cur
termination_by n - i

def array_maxSpec (a : List (BitVec 32)) (n : BitVec 32) : Int :=
  if h : 0 < a.length then
    array_maxAux a n.toNat 1 a[0].toInt
  else 0
