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

namespace Dijkstra

/-- Row-major directed graph. A weight equal to inf encodes a missing edge.
    Walk costs are mathematical integers, including costs at or above inf. -/
inductive Walk (w : List C2Prop.I32) (n src : Nat) (inf : Int) : Nat → Int → Prop where
  | start : Walk w n src inf src 0
  | step {u v : Nat} {d : Int}
      (prefixWalk : Walk w n src inf u d)
      (hu : u < n) (hv : v < n) (hw : u * n + v < w.length)
      (weight : 0 ≤ w[u * n + v].toInt ∧ w[u * n + v].toInt < inf) :
      Walk w n src inf v (d + w[u * n + v].toInt)

/-- Every label below the sentinel is the exact cost of a walk from src. -/
def Realized (w : List C2Prop.I32) (n src : Nat) (inf : Int) (dist : List C2Prop.I32) : Prop :=
  ∀ v (hv : v < dist.length), v < n → dist[v].toInt < inf →
    Walk w n src inf v dist[v].toInt

/-- Together with Realized and the cap, this gives min(inf, shortest cost).
    An unreachable vertex has no witness, so its label must equal inf. -/
def Optimal (w : List C2Prop.I32) (n src : Nat) (inf : Int) (dist : List C2Prop.I32) : Prop :=
  ∀ v (hv : v < dist.length) d, v < n → Walk w n src inf v d → dist[v].toInt ≤ d

def Settled (n : Nat) (inf : Int) (dist vis : List C2Prop.I32) : Prop :=
  ∀ v (hd : v < dist.length) (hv : v < vis.length), v < n →
    vis[v].toInt = if dist[v].toInt < inf then 1 else 0

end Dijkstra

def dijkstraSpec (w : List C2Prop.I32) (dist : List C2Prop.I32) (vis : List C2Prop.I32)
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
       (hw : u * n.toNat + v < w.length),
      u < n.toNat → v < n.toNat → dist'[u].toInt < inf.toInt →
      dist'[v].toInt ≤ dist'[u].toInt + w[u * n.toNat + v].toInt) ∧
    Dijkstra.Realized w n.toNat src.toNat inf.toInt dist' ∧
    Dijkstra.Optimal w n.toNat src.toNat inf.toInt dist' ∧
    Dijkstra.Settled n.toNat inf.toInt dist' vis' ∧
    dist'.drop n.toNat = dist.drop n.toNat ∧
    vis'.drop n.toNat = vis.drop n.toNat
