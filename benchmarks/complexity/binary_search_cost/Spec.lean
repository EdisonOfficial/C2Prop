def binary_searchPre (a : List (BitVec 32)) (n : BitVec 32) (_target : BitVec 32) : Prop :=
  0 ≤ n.toInt ∧ n.toInt ≤ a.length

def binary_searchAux (a : List (BitVec 32)) (target : Int) (lo hi : Int) : Int :=
  if hle : lo ≤ hi then
    let mid := lo + Int.tdiv (hi - lo) 2
    if h : 0 ≤ mid ∧ mid.toNat < a.length then
      let v := a[mid.toNat].toInt
      if v == target then mid
      else if v < target then binary_searchAux a target (mid + 1) hi
      else binary_searchAux a target lo (mid - 1)
    else -1
  else -1
termination_by (hi - lo + 1).toNat
decreasing_by
  all_goals
    have hdiv : Int.tdiv (hi - lo) 2 = (hi - lo) / 2 :=
      Int.tdiv_eq_ediv_of_nonneg (by omega)
    omega

def binary_searchSpec (a : List (BitVec 32)) (n : BitVec 32) (target : BitVec 32) : Int :=
  binary_searchAux a target.toInt 0 (n.toInt - 1)

def binary_searchCost (_a : List (BitVec 32)) (n : BitVec 32) (_target : BitVec 32) : Nat :=
  28 * (Nat.log2 n.toNat + 1) + 16
