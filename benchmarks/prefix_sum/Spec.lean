import C2Prop

def prefix_sumPre (a out : List (BitVec 32)) (n : BitVec 32) : Prop :=
  0 ≤ n.toInt ∧ n.toInt ≤ 1000 ∧
  n.toInt ≤ a.length ∧ n.toInt ≤ out.length ∧
  ∀ (i : Nat) (h : i < a.length), -1000 ≤ a[i].toInt ∧ a[i].toInt ≤ 1000

/-- Sum in mathematical integers, independent of the machine accumulator. -/
def prefixTotal (a : List C2Prop.I32) (k : Nat) : Int :=
  ((a.take k).map BitVec.toInt).sum

def prefixValues (a out : List C2Prop.I32) (k : Nat) : Prop :=
  ∀ j (hj : j < out.length), j < k → out[j].toInt = prefixTotal a (j + 1)

def prefix_sumSpec (a origOut : List (BitVec 32)) (n : BitVec 32) (envOut : C2Prop.Env) : Prop :=
  match envOut.lookup "out" with
  | some (.arrI32 res) =>
    res.length = origOut.length ∧ n.toInt ≤ res.length ∧
    prefixValues a res n.toNat ∧ res.drop n.toNat = origOut.drop n.toNat
  | _ => False
