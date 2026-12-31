import benchmarks.bellman_ford.Spec
import benchmarks.oi_dijkstra.Spec
import benchmarks.oi_heap.Spec
import benchmarks.oi_kmp.Spec
import benchmarks.prefix_sum.Spec

open C2Prop

-- Check candidate outputs directly, independently of each implementation proof.
private theorem two {i : Nat} (h : i < 2) : i = 0 ∨ i = 1 := by omega

namespace DijkstraChecks

-- A two-vertex graph with only one possible edge, 0 → 1. INF is 10.
private def graph (w : I32) : List I32 := [10, w, 10, 10]

private def result (dist vis : List I32) : Env :=
  [("dist", .arrI32 dist), ("vis", .arrI32 vis)]

example : dijkstraPre (graph 5) [0, 0] [0, 0] 2 0 10 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  intro i hi _
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    change i < 4 at hi
    omega
  rcases h with rfl | rfl | rfl | rfl <;> decide +revert

private theorem costs {w : I32} {v : Nat} {d : Int}
    (path : Dijkstra.Walk (graph w) 2 0 10 v d) :
    (v = 0 ∧ d = 0) ∨ (v = 1 ∧ d = w.toInt ∧ w.toInt < 10) := by
  induction path with
  | start => exact .inl ⟨rfl, rfl⟩
  | @step u v d _ hu hv _ weight ih =>
    have edge : u = 0 ∧ v = 1 := by
      rcases two hu with rfl | rfl <;> rcases two hv with rfl | rfl
      all_goals first | exact ⟨rfl, rfl⟩ | exact absurd weight.2 (show ¬ (10#32).toInt < 10 by decide)
    obtain ⟨rfl, rfl⟩ := edge
    have hd : d = 0 := by omega
    subst d
    exact .inr ⟨rfl, Int.zero_add _, weight.2⟩

private theorem single_edge (w : I32) (hw : 0 ≤ w.toInt ∧ w.toInt ≤ 10) :
    dijkstraSpec (graph w) [0, 0] [0, 0] 2 0 10
      (result [0, w] [1, if w.toInt < 10 then 1 else 0]) := by
  refine ⟨[0, w], _, rfl, rfl, rfl, rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro v _ hv
    rcases two hv with rfl | rfl
    · exact (show (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 10 by decide)
    · exact hw
  · intro u v _ _ _ hu hv _
    rcases two hu with rfl | rfl <;> rcases two hv with rfl | rfl
    · exact (show (0 : Int) ≤ 0 + 10 by decide)
    · exact Int.le_of_eq (Int.zero_add w.toInt).symm
    · change 0 ≤ w.toInt + 10
      omega
    · change w.toInt ≤ w.toInt + 10
      omega
  · intro v _ hv hlt
    rcases two hv with rfl | rfl
    · exact .start
    · have step := Dijkstra.Walk.step (w := graph w) (n := 2) (src := 0) (inf := 10)
        (u := 0) (v := 1) (d := 0) .start (by decide) (by decide) (show 1 < 4 by decide) ⟨hw.1, hlt⟩
      rw [Int.zero_add] at step
      exact step
  · intro v _ d _ path
    rcases costs path with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ <;> exact Int.le_refl _
  · intro v _ _ hv
    rcases two hv with rfl | rfl
    · rfl
    · change (if w.toInt < 10 then (1 : I32) else 0).toInt = if w.toInt < 10 then 1 else 0
      split <;> rfl

example : dijkstraSpec (graph 5) [0, 0] [0, 0] 2 0 10 (result [0, 5] [1, 1]) :=
  single_edge 5 (by decide)

-- Keep both visit flags correct. Only the second distance changes.
example : ¬ dijkstraSpec (graph 5) [0, 0] [0, 0] 2 0 10 (result [0, 0] [1, 1]) := by
  rintro ⟨dist, _, hd, _, _, _, _, _, _, paths, _⟩
  change some (Val.arrI32 [0, 0]) = some (.arrI32 dist) at hd
  cases hd
  have impossible := costs (paths 1 (by decide) (by decide) (by decide))
  exact absurd impossible (by decide)

-- Zero is correct for a zero-weight edge. A missing edge leaves the target unvisited.
example : dijkstraSpec (graph 0) [0, 0] [0, 0] 2 0 10 (result [0, 0] [1, 1]) :=
  single_edge 0 (by decide)

example : dijkstraSpec (graph 10) [0, 0] [0, 0] 2 0 10 (result [0, 10] [1, 0]) :=
  single_edge 10 (by decide)

-- The cost of a real walk may exceed INF even though the output is capped.
example : Dijkstra.Walk [10, 6, 10, 10, 10, 5, 10, 10, 10] 3 0 10 2 11 := by
  refine Dijkstra.Walk.step (u := 1) (d := 6) ?_ (by decide) (by decide) (by decide) (by decide)
  exact Dijkstra.Walk.step (u := 0) (d := 0) .start (by decide) (by decide) (by decide) (by decide)

-- A vertex is capped exactly when all walks to it cost at least INF.
-- The condition also holds when the set of walks is empty.
example {w dist vis out : List I32} {n src inf : I32} {env : Env} {v : Nat}
    (h : dijkstraSpec w dist vis n src inf env)
    (hout : env.lookup "dist" = some (.arrI32 out))
    (hv : v < out.length) (hn : v < n.toNat) :
    out[v].toInt = inf.toInt ↔
      ∀ d, Dijkstra.Walk w n.toNat src.toNat inf.toInt v d → inf.toInt ≤ d := by
  obtain ⟨_, _, hd, _, _, _, _, bounds, _, paths, optimal, _⟩ := h
  rw [hout] at hd
  cases hd
  constructor
  · intro eq d path
    exact Int.le_trans (Int.le_of_eq eq.symm) (optimal v hv d hn path)
  · intro lower
    have cap := (bounds v hv hn).2
    by_cases lt : out[v].toInt < inf.toInt
    · have := lower _ (paths v hv hn lt)
      omega
    · omega

-- A direct walk costs 8, but taking 0 → 1 → 2 costs 5.
example : ¬ dijkstraSpec [10, 2, 8, 10, 10, 3, 10, 10, 10] [0, 0, 0] [0, 0, 0]
    3 0 10 (result [0, 2, 8] [1, 1, 1]) := by
  rintro ⟨dist, _, hd, _, _, _, _, _, _, _, optimal, _⟩
  change some (Val.arrI32 [0, 2, 8]) = some (.arrI32 dist) at hd
  cases hd
  have path : Dijkstra.Walk [10, 2, 8, 10, 10, 3, 10, 10, 10] 3 0 10 2 5 := by
    refine Dijkstra.Walk.step (u := 1) (d := 2) ?_ (by decide) (by decide) (by decide) (by decide)
    exact Dijkstra.Walk.step (u := 0) (d := 0) .start (by decide) (by decide) (by decide) (by decide)
  exact absurd (optimal 2 (by decide) 5 (by decide) path) (by decide)

end DijkstraChecks

-- Bellman–Ford uses an edge list. Check the same two-vertex counterexample.
private theorem bf_nonnegative {k v : Nat} {d : Int}
    (path : HasWalkLen [0] [1] [5] 1 0 k v d) : 0 ≤ d ∧ (d = 0 → v = 0) := by
  induction path with
  | refl => exact ⟨by decide, fun _ => rfl⟩
  | @step k u v d e _ he _ _ _ _ _ ih =>
    have : e = 0 := by omega
    subst e
    change 0 ≤ d + 5 ∧ (d + 5 = 0 → v = 0)
    omega

example : ¬ bellman_fordSpec [0] [1] [5] 1 [0, 0] 2 0 10 [("dist", .arrI32 [0, 0])] := by
  rintro ⟨_, _, _, _, paths, _⟩
  obtain ⟨_, path⟩ := paths 1 (by decide) (by decide) (by decide)
  exact absurd ((bf_nonnegative path).2 rfl) (by decide)

-- The second prefix sums to 5. The remaining output slot keeps its original value.
example : prefix_sumSpec [2, 3] [9, 9, 8] 2 [("out", .arrI32 [2, 5, 8])] := by
  refine ⟨rfl, by decide, ?_, rfl⟩
  intro j _ hj
  rcases two hj with rfl | rfl <;> rfl

example : ¬ prefix_sumSpec [2, 3] [9, 9, 8] 2 [("out", .arrI32 [0, 0, 8])] := by
  rintro ⟨_, _, values, _⟩
  exact absurd (values 1 (by decide) (by decide)) (by decide)

example : ¬ prefix_sumSpec [2, 3] [9, 9, 8] 2 [("out", .arrI32 [2, 5, 0])] := by
  rintro ⟨_, _, _, tail⟩
  exact absurd tail (by decide)

-- Both 0 and 1 are proper border lengths of [7, 7]. The longest is 1.
private theorem repeated_border : isBorder [7, 7] 1 1 := by
  refine ⟨by decide, ?_⟩
  intro t _ _ ht
  have : t = 0 := by omega
  subst t
  rfl

example : kmp_prefixSpec [7, 7] [0, 0] 2 [("pi", .arrI32 [0, 1])] := by
  refine ⟨[0, 1], rfl, rfl, ?_, ?_⟩
  · intro i _ hi
    rcases two hi with rfl | rfl
    · refine ⟨by decide +revert, by decide +revert, ⟨by decide +revert, ?_⟩, fun _ h => h.1⟩
      intro _ _ _ ht
      exact absurd ht (Nat.not_lt_zero _)
    · exact ⟨by decide +revert, by decide +revert, repeated_border, fun _ h => h.1⟩
  · intro i hi _ hn
    change i < 2 at hi
    change 2 ≤ i at hn
    omega

example : ¬ kmp_prefixSpec [7, 7] [0, 0] 2 [("pi", .arrI32 [0, 0])] := by
  rintro ⟨pi, hp, _, entries, _⟩
  change some (Val.arrI32 [0, 0]) = some (.arrI32 pi) at hp
  cases hp
  obtain ⟨_, _, _, longest⟩ := entries 1 (by decide) (by decide)
  exact absurd (longest 1 repeated_border) (by decide)

-- Swapping across the active boundary preserves the global permutation.
example : heap_sift_downSpec [2, 1] 1 0 [("h", .arrI32 [2, 1])] := by
  refine ⟨[2, 1], rfl, rfl, .refl _, rfl, ?_, ?_⟩
  · intro p _ _ h
    change 2 * p + 1 < 1 at h
    omega
  · intro p _ _ h
    change 2 * p + 2 < 1 at h
    omega

example : ¬ heap_sift_downSpec [2, 1] 1 0 [("h", .arrI32 [1, 2])] := by
  rintro ⟨h, heq, _, _, tail, _⟩
  change some (Val.arrI32 [1, 2]) = some (.arrI32 h) at heq
  cases heq
  exact absurd tail (by decide)
