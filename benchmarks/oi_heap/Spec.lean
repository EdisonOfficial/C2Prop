import C2Prop

def isMinHeap (h : List C2Prop.I32) (n : Nat) : Prop :=
  (∀ (p : Nat) (hp : p < h.length) (hl : 2 * p + 1 < h.length),
    2 * p + 1 < n → h[p].toInt ≤ h[2 * p + 1].toInt) ∧
  (∀ (p : Nat) (hp : p < h.length) (hr : 2 * p + 2 < h.length),
    2 * p + 2 < n → h[p].toInt ≤ h[2 * p + 2].toInt)

/-- Min-heap property holds everywhere in `[0, n)` except possibly between `bad` and its children. -/
def isAlmostMinHeap (h : List C2Prop.I32) (n : Nat) (bad : Nat) : Prop :=
  (∀ (p : Nat) (hp : p < h.length) (hl : 2 * p + 1 < h.length),
    p ≠ bad → 2 * p + 1 < n → h[p].toInt ≤ h[2 * p + 1].toInt) ∧
  (∀ (p : Nat) (hp : p < h.length) (hr : 2 * p + 2 < h.length),
    p ≠ bad → 2 * p + 2 < n → h[p].toInt ≤ h[2 * p + 2].toInt)

/-- The parent of `bad` (if `bad > 0`) is already `≤` both children of `bad`. -/
def parentLeGrandchildren (h : List C2Prop.I32) (n : Nat) (bad : Nat) : Prop :=
  ∀ (c : Nat) (hc : c < h.length) (hp : (bad - 1) / 2 < h.length),
    0 < bad → c < n → (c = 2 * bad + 1 ∨ c = 2 * bad + 2) →
    h[(bad - 1) / 2].toInt ≤ h[c].toInt

def heap_sift_downPre (h : List C2Prop.I32) (n : C2Prop.I32) (i : C2Prop.I32) : Prop :=
  0 ≤ n.toInt ∧
  n.toInt ≤ h.length ∧
  n.toInt ≤ 1000000000 ∧
  0 ≤ i.toInt ∧
  i.toInt < n.toInt ∧
  isAlmostMinHeap h n.toNat i.toNat ∧
  parentLeGrandchildren h n.toNat i.toNat

def heap_sift_downSpec (h : List C2Prop.I32) (n : C2Prop.I32) (_i : C2Prop.I32) (envOut : C2Prop.Env) : Prop :=
  ∃ h' : List C2Prop.I32,
    envOut.lookup "h" = some (.arrI32 h') ∧
    h'.length = h.length ∧
    List.Perm h' h ∧
    h'.drop n.toNat = h.drop n.toNat ∧
    isMinHeap h' n.toNat
