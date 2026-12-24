def linear_searchPre (a : List (BitVec 32)) (n : BitVec 32) (_target : BitVec 32) : Prop :=
  0 ≤ n.toInt ∧ n.toInt ≤ a.length

def linear_searchAux (a : List (BitVec 32)) (n target i : Nat) : Int :=
  if i < n then
    if h : i < a.length then
      if a[i].toNat == target then (i : Int)
      else linear_searchAux a n target (i + 1)
    else -1
  else -1
termination_by n - i

def linear_searchSpec (a : List (BitVec 32)) (n : BitVec 32) (target : BitVec 32) : Int :=
  linear_searchAux a n.toNat target.toNat 0

def linear_searchCost (_a : List (BitVec 32)) (n : BitVec 32) (_target : BitVec 32) : Nat :=
  14 * n.toNat + 10
