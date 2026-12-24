import C2Prop

/-- Directed walk from `src` to `v` using `k` edges with total weight `d`. -/
inductive HasWalkLen (eu ev ew : List (BitVec 32)) (m src : Nat) : Nat → Nat → Int → Prop where
  | refl : HasWalkLen eu ev ew m src 0 src 0
  | step {k u v : Nat} {d : Int} (e : Nat)
      (hWalk : HasWalkLen eu ev ew m src k u d)
      (he : e < m)
      (heu : e < eu.length) (hev : e < ev.length) (hew : e < ew.length)
      (hu : eu[e].toNat = u) (hv : ev[e].toNat = v) :
      HasWalkLen eu ev ew m src (k + 1) v (d + ew[e].toInt)

/-- Directed walk of at most `n - 1` edges (or any finite walk). -/
def HasWalk (eu ev ew : List (BitVec 32)) (m src v : Nat) (d : Int) : Prop :=
  ∃ k : Nat, HasWalkLen eu ev ew m src k v d

def bellman_fordPre (eu ev ew : List (BitVec 32)) (m : BitVec 32)
    (dist : List (BitVec 32)) (n src inf : BitVec 32) : Prop :=
  1 ≤ n.toInt ∧ n.toInt ≤ dist.length ∧
  0 ≤ src.toInt ∧ src.toInt < n.toInt ∧
  0 ≤ m.toInt ∧ m.toInt ≤ eu.length ∧ m.toInt ≤ ev.length ∧ m.toInt ≤ ew.length ∧
  0 < inf.toInt ∧ inf.toInt ≤ 1000000000 ∧
  ∀ (e : Nat) (heu : e < eu.length) (hev : e < ev.length) (hew : e < ew.length),
    e < m.toNat →
      0 ≤ eu[e].toInt ∧ eu[e].toInt < n.toInt ∧
      0 ≤ ev[e].toInt ∧ ev[e].toInt < n.toInt ∧
      0 ≤ ew[e].toInt ∧ inf.toInt + ew[e].toInt ≤ 2147483647

def bellman_fordSpec (eu ev ew : List (BitVec 32)) (m : BitVec 32)
    (dist : List (BitVec 32)) (n src inf : BitVec 32) (envOut : C2Prop.Env) : Prop :=
  match envOut.lookup "dist" with
  | some (.arrI32 res) =>
      res.length = dist.length ∧
      (∀ (hs : src.toNat < res.length), res[src.toNat].toInt = 0) ∧
      (∀ (i : Nat) (hi : i < res.length), i < n.toNat →
        0 ≤ res[i].toInt ∧ res[i].toInt ≤ inf.toInt) ∧
      -- Completeness: res[v] ≤ weight of every walk from src to v using ≤ n - 1 edges
      (∀ (k v : Nat) (d : Int) (hv : v < res.length),
        k ≤ n.toNat - 1 → v < n.toNat →
        HasWalkLen eu ev ew m.toNat src.toNat k v d →
        res[v].toInt ≤ d) ∧
      -- Soundness: every finite distance res[v] < inf is realized by an actual walk src →* v
      (∀ (v : Nat) (hv : v < res.length),
        v < n.toNat → res[v].toInt < inf.toInt →
        HasWalk eu ev ew m.toNat src.toNat v res[v].toInt) ∧
      -- Tail preservation: elements at index ≥ n are untouched
      (∀ (idx : Nat) (h1 : idx < res.length) (h2 : idx < dist.length),
        n.toNat ≤ idx → res[idx] = dist[idx])
  | _ => False

/-- Abstract step-count upper bound: O(V * E). -/
def bellman_fordCost (_eu _ev _ew : List (BitVec 32)) (m : BitVec 32)
    (_dist : List (BitVec 32)) (n _src _inf : BitVec 32) : Nat :=
  44 * n.toNat * m.toNat + 30 * n.toNat + 24
