module

public import MergeLemmas

@[expose] public section

namespace BloomProof
open Lynx BlocksProof ItemsProof Elixir.Probably.Bloom

/-! Which bits are set, one at a time. -/

/-- Whether bit `p` of a block is set. -/
def On (w : Block) (p : Nat) : Prop := (w (p / 56)).testBit (p % 56) = true

/-- The bits that a seed picks, in order. -/
def positions (seed : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => bit seed :: positions (next seed) k

theorem on_or (w v : Block) (p : Nat) : On (orBlock w v) p ↔ On w p ∨ On v p := by
  simp [On, orBlock, Nat.testBit_or]

theorem on_none (p : Nat) : ¬ On noBlock p := by simp [On, noBlock]

theorem on_oneBit (p q : Nat) : On (oneBit p) q ↔ q = p := by
  unfold On oneBit
  by_cases word : q / 56 = p / 56
  · simp only [word, ite_true, Nat.testBit_two_pow, decide_eq_true_eq]
    omega
  · simp only [word, ite_false, Nat.zero_testBit]
    constructor
    · intro no; cases no
    · rintro rfl; exact absurd rfl word

theorem on_pattern (k : Nat) : ∀ seed p, On (pattern seed k) p ↔ p ∈ positions seed k := by
  induction k with
  | zero => intro seed p; simp [pattern, positions, on_none]
  | succ k ih => intro seed p; simp [pattern, positions, on_or, on_oneBit, ih]

theorem has_pattern (w : Block) (k : Nat) : ∀ seed,
    orBlock w (pattern seed k) = w ↔ ∀ p ∈ positions seed k, On w p := by
  induction k with
  | zero => intro seed; simp [pattern, positions, orBlock_none]
  | succ k ih =>
    intro seed
    have one : orBlock w (oneBit (bit seed)) = w ↔ On w (bit seed) := by
      rw [has_oneBit, On, Nat.testBit_eq_decide_div_mod_eq]; simp
    rw [pattern, or_both, one, ih]
    simp [positions]

/-- The hash of an item. -/
noncomputable def hashOf (item : Term) : Nat := (hash_returns item).choose

/-- The bits of an item, as numbers of a block and of a bit within it. -/
noncomputable def places (n k : Nat) (item : Term) : List (Nat × Nat) :=
  (positions (hashOf item / 536870912) k).map fun p => (hashOf item % n, p)

theorem has_item (w : Bits) (n k : Nat) (item : Term) :
    orBits w (itemBits n k item) = w ↔ ∀ q ∈ places n k item, On (w q.1) q.2 := by
  rw [itemBits, has_hashBits, has_pattern]
  simp [places, hashOf]

theorem on_item (n k : Nat) (item : Term) (i p : Nat) :
    On (itemBits n k item i) p ↔ (i, p) ∈ places n k item := by
  unfold itemBits hashBits
  by_cases here : i = (hash_returns item).choose % n
  · simp [here, on_pattern, places, hashOf]
  · have other : ¬ (hash_returns item).choose % n = i := fun same => here same.symm
    simp [here, on_none, places, hashOf, other]

theorem on_list (n k : Nat) (items : List Term) (i p : Nat) :
    On (listBits n k items i) p ↔ (i, p) ∈ items.flatMap (places n k) := by
  induction items with
  | nil => simp [listBits, noBits, on_none]
  | cons item items ih =>
    rw [List.flatMap_cons, List.mem_append, ← ih, ← on_item, ← on_or]
    rfl

end BloomProof
