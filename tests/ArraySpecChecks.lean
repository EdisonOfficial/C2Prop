import C2Prop
import benchmarks.array_max.Spec
import benchmarks.binary_search.Spec
import benchmarks.linear_search.Spec

/- Validate the recursive reference functions against properties of their
   results. The C execution proofs are checked separately by the verifier. -/
namespace ArraySpecChecks

open C2Prop

private theorem size_eq (n : I32) (h : 0 ≤ n.toInt) : n.toInt = (n.toNat : Int) := by
  have := BitVec.toInt_eq_toNat_cond n
  have := n.isLt
  omega

def Sorted (a : List I32) (n : Nat) : Prop :=
  ∀ i j (hi : i < a.length) (hj : j < a.length), i ≤ j → j < n → a[i].toInt ≤ a[j].toInt

/-- Report absence or return an index of an occurrence in the active prefix. -/
def SearchResult (a : List I32) (n : Nat) (x r : Int) : Prop :=
  (r = -1 ∧ ∀ i (hi : i < a.length), i < n → a[i].toInt ≠ x) ∨
  ∃ (i : Nat) (hi : i < a.length), i < n ∧ (i : Int) = r ∧ a[i].toInt = x

private theorem binary_correct (a : List I32) (n : Nat) (x : Int) (hs : Sorted a n) (hn : n ≤ a.length)
    (lo hi : Int) (hl : 0 ≤ lo) (hh : hi < n)
    (inside : ∀ i (h : i < a.length), i < n → a[i].toInt = x → lo ≤ i ∧ i ≤ hi) :
    SearchResult a n x (binary_searchAux a x lo hi) := by
  rw [binary_searchAux]
  split
  · rename_i hle
    let m := lo + Int.tdiv (hi - lo) 2
    have hm : lo ≤ m ∧ m ≤ hi := by
      unfold m
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
      omega
    have valid : 0 ≤ m ∧ m.toNat < a.length := by omega
    rw [dite_eq_left valid]
    by_cases hit : a[m.toNat].toInt = x
    · rw [ite_eq_left (beq_iff_eq.mpr hit)]
      exact Or.inr ⟨m.toNat, valid.2, by omega, by omega, hit⟩
    · rw [ite_eq_right (mt beq_iff_eq.mp hit)]
      split
      · rename_i hlt
        change a[m.toNat].toInt < x at hlt
        apply binary_correct a n x hs hn (m + 1) hi (by omega) hh
        intro i h hin hx
        have := inside i h hin hx
        by_cases le : i ≤ m.toNat
        · have := hs i m.toNat h valid.2 le (by omega)
          omega
        · omega
      · rename_i hge
        change ¬ a[m.toNat].toInt < x at hge
        apply binary_correct a n x hs hn lo (m - 1) hl (by omega)
        intro i h hin hx
        have := inside i h hin hx
        by_cases le : m.toNat ≤ i
        · have := hs m.toNat i valid.2 h le hin
          omega
        · omega
  · refine Or.inl ⟨rfl, ?_⟩
    intro i h hin heq
    have := inside i h hin heq
    omega
termination_by (hi - lo + 1).toNat
decreasing_by all_goals omega

/-- Binary search is complete on sorted prefixes. Duplicate keys may match at any index. -/
theorem binary_search_sorted (a : List I32) (n x : I32) (pre : binary_searchPre a n x)
    (hs : Sorted a n.toNat) :
    SearchResult a n.toNat x.toInt (binary_searchSpec a n x) := by
  rcases pre with ⟨hlo, hhi⟩
  have := size_eq n (by omega)
  apply binary_correct a n.toNat x.toInt hs (by omega) 0 (n.toInt - 1) (by omega) (by omega)
  intro i _ hin _
  omega

/-- Linear search must return the first occurrence, including on unsorted inputs. -/
def FirstResult (a : List I32) (n : Nat) (target : I32) (r : Int) : Prop :=
  (r = -1 ∧ ∀ i (hi : i < a.length), i < n → a[i] ≠ target) ∨
  ∃ (i : Nat) (hi : i < a.length), i < n ∧ (i : Int) = r ∧ a[i] = target ∧
    ∀ j (hj : j < a.length), j < i → a[j] ≠ target

private theorem linear_correct (a : List I32) (n : Nat) (x : I32) (hn : n ≤ a.length)
    (i : Nat) (prev : ∀ j (hj : j < a.length), j < i → a[j] ≠ x) :
    FirstResult a n x (linear_searchAux a n x.toNat i) := by
  rw [linear_searchAux]
  split
  · rename_i hi
    have h : i < a.length := by omega
    rw [dite_eq_left h]
    split
    · rename_i eq
      exact Or.inr ⟨i, h, hi, rfl, BitVec.eq_of_toNat_eq (beq_iff_eq.mp eq), prev⟩
    · rename_i ne
      apply linear_correct a n x hn (i + 1)
      intro j hj hj'
      by_cases e : j = i
      · subst j
        exact fun eq => ne (beq_iff_eq.mpr (congrArg BitVec.toNat eq))
      · exact prev j hj (by omega)
  · exact Or.inl ⟨rfl, fun j hj hj' => prev j hj (by omega)⟩
termination_by n - i

theorem linear_search_first (a : List I32) (n x : I32) (pre : linear_searchPre a n x) :
    FirstResult a n.toNat x (linear_searchSpec a n x) := by
  rcases pre with ⟨hlo, hhi⟩
  have := size_eq n (by omega)
  exact linear_correct a n.toNat x (by omega) 0 (by intro j hj hj'; omega)

/-- The maximum is attained by an input element and bounds every input element. -/
def PrefixMax (a : List I32) (n : Nat) (r : Int) : Prop :=
  (∃ (i : Nat) (hi : i < a.length), i < n ∧ a[i].toInt = r) ∧
  ∀ j (hj : j < a.length), j < n → a[j].toInt ≤ r

private theorem max_correct (a : List I32) (n : Nat) (hn : n ≤ a.length)
    (i : Nat) (cur : Int) (hi : i ≤ n) (valid : PrefixMax a i cur) :
    PrefixMax a n (array_maxAux a n i cur) := by
  rw [array_maxAux]
  split
  · have h : i < a.length := by omega
    rw [dite_eq_left h]
    apply max_correct a n hn (i + 1) _ (by omega)
    rcases valid with ⟨⟨p, hp, hp', eq⟩, upper⟩
    constructor
    · split
      · exact ⟨i, h, by omega, rfl⟩
      · exact ⟨p, hp, by omega, eq⟩
    · intro j hj hj'
      by_cases e : j = i
      · subst j
        split <;> omega
      · have := upper j hj (by omega)
        split <;> omega
  · have e : i = n := by omega
    subst i
    exact valid
termination_by n - i

theorem maximum_attained (a : List I32) (n : I32) (pre : array_maxPre a n) :
    PrefixMax a n.toNat (array_maxSpec a n) := by
  rcases pre with ⟨hlo, hhi⟩
  have := size_eq n (by omega)
  have head : 0 < a.length := by omega
  unfold array_maxSpec
  rw [dite_eq_left head]
  apply max_correct a n.toNat (by omega) 1 _ (by omega)
  refine ⟨⟨0, head, by decide, rfl⟩, ?_⟩
  intro j _ hj
  have eq : j = 0 := by omega
  subst j
  exact Int.le_refl _

end ArraySpecChecks
