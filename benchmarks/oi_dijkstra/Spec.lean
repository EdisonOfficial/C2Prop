import C2Prop

def dijkstraPre (w : List C2Prop.I32) (dist : List C2Prop.I32) (vis : List C2Prop.I32)
    (n : C2Prop.I32) (src : C2Prop.I32) (inf : C2Prop.I32) : Prop :=
  1 ≤ n.toInt ∧
  n.toInt ≤ 1000 ∧
  n.toInt * n.toInt ≤ w.length ∧
  n.toInt ≤ dist.length ∧
  n.toInt ≤ vis.length ∧
  0 ≤ src.toInt ∧
  src.toInt < n.toInt ∧
  1 ≤ inf.toInt ∧
  inf.toInt ≤ 500000000 ∧
  (∀ (idx : Nat) (h : idx < w.length), idx < n.toNat * n.toNat →
    0 ≤ w[idx].toInt ∧ w[idx].toInt ≤ inf.toInt)

def dijkstraSpec (_w : List C2Prop.I32) (dist : List C2Prop.I32) (vis : List C2Prop.I32)
    (n : C2Prop.I32) (src : C2Prop.I32) (inf : C2Prop.I32) (envOut : C2Prop.Env) : Prop :=
  ∃ (dist' vis' : List C2Prop.I32),
    envOut.lookup "dist" = some (.arrI32 dist') ∧
    envOut.lookup "vis" = some (.arrI32 vis') ∧
    dist'.length = dist.length ∧
    vis'.length = vis.length ∧
    (∀ (h : src.toNat < dist'.length), dist'[src.toNat].toInt = 0) ∧
    (∀ (v : Nat) (hv : v < dist'.length), v < n.toNat →
      0 ≤ dist'[v].toInt ∧ dist'[v].toInt ≤ inf.toInt) ∧
    (∀ (u v : Nat) (hu : u < dist'.length) (hv : v < dist'.length)
       (hw : u * n.toNat + v < _w.length),
      u < n.toNat → v < n.toNat → dist'[u].toInt < inf.toInt →
      dist'[v].toInt ≤ dist'[u].toInt + _w[u * n.toNat + v].toInt)
