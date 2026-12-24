import C2Prop

def kadanePre (a : List C2Prop.I32) (n : C2Prop.I32) : Prop :=
  1 ≤ n.toInt ∧ n.toInt ≤ a.length ∧
  ∀ (i : Nat) (hi : i < a.length),
    i < n.toNat → (-10000 : Int) ≤ a[i].toInt ∧ a[i].toInt ≤ 10000 ∧
    (n.toInt ≤ 10000)

/-- Maximum subarray sum ending at index `k` (0-indexed). -/
def maxEndAt (a : List C2Prop.I32) : Nat → Int
  | 0 => if h : 0 < a.length then a[0].toInt else 0
  | k + 1 =>
    let ai := if h : k + 1 < a.length then a[k + 1].toInt else 0
    max (maxEndAt a k + ai) ai

/-- Maximum subarray sum over `a[0..k]` (0-indexed inclusive). -/
def maxSubUpTo (a : List C2Prop.I32) : Nat → Int
  | 0 => maxEndAt a 0
  | k + 1 => max (maxSubUpTo a k) (maxEndAt a (k + 1))

def kadaneSpec (a : List C2Prop.I32) (n : C2Prop.I32) : Int :=
  maxSubUpTo a (n.toNat - 1)
