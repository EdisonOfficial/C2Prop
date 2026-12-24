import C2Prop

/-- Pure mathematical 0/1 knapsack value for the first `i` items and capacity `c`. -/
def knapVal (wt val : List C2Prop.I32) : Nat → Nat → Int
  | 0, _ => 0
  | i + 1, c =>
    let prev := knapVal wt val i c
    if h1 : i < wt.length then
      if h2 : i < val.length then
        let w := wt[i].toNat
        let v := val[i].toInt
        if w ≤ c then
          max prev (knapVal wt val i (c - w) + v)
        else prev
      else prev
    else prev

def knapsack01Pre (wt val : List C2Prop.I32) (n : C2Prop.I32) (dp : List C2Prop.I32) (cap : C2Prop.I32) : Prop :=
  0 ≤ n.toInt ∧
  n.toInt ≤ 1000 ∧
  n.toInt ≤ wt.length ∧
  n.toInt ≤ val.length ∧
  0 ≤ cap.toInt ∧
  cap.toInt ≤ 1000000 ∧
  cap.toInt < dp.length ∧
  (∀ (i : Nat) (h1 : i < wt.length), i < n.toNat → 0 ≤ wt[i].toInt ∧ wt[i].toInt ≤ cap.toInt) ∧
  (∀ (i : Nat) (h2 : i < val.length), i < n.toNat → 0 ≤ val[i].toInt ∧ val[i].toInt ≤ 1000000)

def knapsack01Spec (wt val : List C2Prop.I32) (n : C2Prop.I32) (dp : List C2Prop.I32) (cap : C2Prop.I32) (envOut : C2Prop.Env) : Prop :=
  ∃ dp' : List C2Prop.I32,
    envOut.lookup "dp" = some (.arrI32 dp') ∧
    dp'.length = dp.length ∧
    (∀ (c : Nat) (hc : c < dp'.length), c ≤ cap.toNat →
      dp'[c].toInt = knapVal wt val n.toNat c) ∧
    (∀ (c : Nat) (h1 : c < dp'.length) (h2 : c < dp.length),
      cap.toNat < c → dp'[c] = dp[c])
