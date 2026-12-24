import C2Prop

/-- Pure specification: follow `parent` pointers up to `fuel` steps to find the root. -/
def dsuRoot (parent : List C2Prop.I32) (x : Nat) : Nat → Nat
  | 0 => x
  | fuel + 1 =>
    if h : x < parent.length then
      let p := parent[x].toNat
      if p = x then x else dsuRoot parent p fuel
    else x

/-- A valid DSU forest of size `n` with an explicit depth function proving acyclicity. -/
def dsu_findPre (parent : List C2Prop.I32) (n : C2Prop.I32) (x : C2Prop.I32) : Prop :=
  0 ≤ n.toInt ∧
  n.toInt ≤ parent.length ∧
  0 ≤ x.toInt ∧
  x.toInt < n.toInt ∧
  (∀ (k : Nat) (hk : k < parent.length), k < n.toNat →
    0 ≤ parent[k].toInt ∧ parent[k].toInt < n.toInt) ∧
  (∃ depth : Nat → Nat,
    (∀ k, k < n.toNat → depth k < n.toNat) ∧
    (∀ (k : Nat) (hk : k < parent.length), k < n.toNat →
      parent[k].toNat ≠ k → depth parent[k].toNat < depth k))

/-- The root returned by `dsu_find` equals `dsuRoot parent x.toNat n.toNat`. -/
def dsu_findSpec (parent : List C2Prop.I32) (n : C2Prop.I32) (x : C2Prop.I32) : Int :=
  (dsuRoot parent x.toNat n.toNat : Int)
