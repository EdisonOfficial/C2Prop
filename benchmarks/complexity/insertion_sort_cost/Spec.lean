import C2Prop

def insertion_sortPre (a : List (BitVec 32)) (n : BitVec 32) : Prop :=
  0 ≤ n.toInt ∧ n.toInt ≤ a.length

def sortedPrefix (xs : List (BitVec 32)) (k : Nat) : Prop :=
  ∀ (p q : Nat) (hp : p < xs.length) (hq : q < xs.length),
    p ≤ q → q < k → xs[p].toInt ≤ xs[q].toInt

def insertion_sortSpec (a : List (BitVec 32)) (n : BitVec 32) (envOut : C2Prop.Env) : Prop :=
  match envOut.lookup "a" with
  | some (.arrI32 res) =>
      res.length = a.length ∧
      sortedPrefix res n.toNat ∧
      res.Perm a ∧
      ∀ (idx : Nat) (h1 : idx < res.length) (h2 : idx < a.length),
        n.toNat ≤ idx → res[idx] = a[idx]
  | _ => False

def insertion_sortCost (_a : List (BitVec 32)) (n : BitVec 32) : Nat :=
  22 * n.toNat * n.toNat + 24 * n.toNat + 10
