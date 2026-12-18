module

public import CountMinLemmas

@[expose] public section

namespace CountMinProof
open Lynx BlocksProof

/-! What estimates are, in terms of how often an item's places were used. -/

theorem itemPlaces_within {a d : Nat} (size : Size a d) (item : Term) :
    ∀ p ∈ itemPlaces a d item, p.1 < d ∧ p.2 < a * 16 :=
  places_within size.wide d (Nat.mod_lt _ (by decide))

/-- How many items have a place. -/
noncomputable def times (a d : Nat) (items : List Term) (p : Nat × Nat) : Nat :=
  items.countP fun item => decide (p ∈ itemPlaces a d item)

theorem counts_at {a : Nat} {ps : List (Nat × Nat)} {p : Nat × Nat} (m : Nat)
    (within : p.2 < a * 16) (all : ∀ q ∈ ps, q.2 < a * 16) :
    counts a ps m (cell a p).1 (cell a p).2 = if p ∈ ps then min m full else 0 := by
  have same : cell a p ∈ ps.map (cell a) ↔ p ∈ ps := by
    constructor
    · intro mem
      obtain ⟨q, inside, eq⟩ := List.mem_map.mp mem
      exact cell_inj (all q inside) within eq ▸ inside
    · exact fun mem => List.mem_map.mpr ⟨p, mem, rfl⟩
  simp only [counts, Prod.eta, same]

/-- A counter holds how many items have its place. -/
theorem list_at {a d : Nat} (size : Size a d) {p : Nat × Nat} (within : p.2 < a * 16)
    (items : List Term) :
    listCounts a d items (cell a p).1 (cell a p).2 = min (times a d items p) full := by
  induction items with
  | nil => simp [listCounts, noBits, noBlock, times]
  | cons item items ih =>
    have one := counts_at 1 within fun q mem => (itemPlaces_within size item q mem).2
    simp only [listCounts, joinBits, one, ih, plus, times, List.countP_cons, decide_eq_true_eq]
    split <;> omega

/-- `itemLeast` is the lowest of the counters, and never above a full one. -/
theorem le_itemLeast (a d : Nat) (w : Bits) (item : Term) (n : Nat) :
    n ≤ itemLeast a d w item ↔
      n ≤ full ∧ ∀ p ∈ itemPlaces a d item, n ≤ w (cell a p).1 (cell a p).2 := by
  unfold itemLeast
  rw [le_least]
  simp only [List.forall_mem_map]

theorem eq_of_le {x y : Nat} (same : ∀ n, n ≤ x ↔ n ≤ y) : x = y :=
  Nat.le_antisymm ((same x).mp (Nat.le_refl x)) ((same y).mpr (Nat.le_refl y))

/-- Every counter of an item goes up by the amount, so its estimate does too. -/
theorem least_added {a d : Nat} (size : Size a d) (w : Bits) (item : Term) (m : Nat) :
    itemLeast a d (sum w (counts a (itemPlaces a d item) m)) item =
      min (itemLeast a d w item + m) full := by
  refine eq_of_le fun n => ?_
  have before := le_itemLeast a d w item (n - m)
  rw [le_itemLeast]
  have each : ∀ p ∈ itemPlaces a d item,
      sum w (counts a (itemPlaces a d item) m) (cell a p).1 (cell a p).2 =
        min (w (cell a p).1 (cell a p).2 + min m full) full := by
    intro p mem
    have one := counts_at m (itemPlaces_within size item p mem).2
      fun q inside => (itemPlaces_within size item q inside).2
    simp only [joinBits, plus, one, mem, ite_true]
  constructor
  · rintro ⟨top, all⟩
    have := before.mpr ⟨by omega, fun p mem => by
      have := all p mem; rw [each p mem] at this; omega⟩
    omega
  · intro under
    obtain ⟨_, all⟩ := before.mp (by omega)
    refine ⟨by omega, fun p mem => ?_⟩
    have := all p mem
    rw [each p mem]; omega

theorem least_grows {a d : Nat} {w : Bits} (good : Good w) (v : Bits) (item : Term) :
    itemLeast a d w item ≤ itemLeast a d (sum w v) item := by
  obtain ⟨top, all⟩ := (le_itemLeast a d w item _).mp (Nat.le_refl _)
  refine (le_itemLeast a d _ item _).mpr ⟨top, fun p mem => ?_⟩
  have := all p mem
  have := small_full good (cell a p).1 (cell a p).2
  simp only [joinBits, plus]; omega

theorem least_merged (a d : Nat) (w v : Bits) (item : Term) :
    min (itemLeast a d w item + itemLeast a d v item) full ≤ itemLeast a d (sum w v) item := by
  obtain ⟨_, left⟩ := (le_itemLeast a d w item _).mp (Nat.le_refl _)
  obtain ⟨_, right⟩ := (le_itemLeast a d v item _).mp (Nat.le_refl _)
  refine (le_itemLeast a d _ item _).mpr ⟨by omega, fun p mem => ?_⟩
  have := left p mem
  have := right p mem
  simp only [joinBits, plus]; omega

/-- No counter holds more than the number of items, and an item has at least one. -/
theorem least_total {a d : Nat} (size : Size a d) (items : List Term) (item : Term) :
    itemLeast a d (listCounts a d items) item ≤ items.length := by
  obtain ⟨_, all⟩ := (le_itemLeast a d (listCounts a d items) item _).mp (Nat.le_refl _)
  obtain ⟨p, mem⟩ : ∃ p, p ∈ itemPlaces a d item := by
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by have := size.one; omega⟩
    exact ⟨_, List.mem_cons_self⟩
  have := all p mem
  rw [list_at size (itemPlaces_within size item p mem).2] at this
  have : times a d items p ≤ items.length := List.countP_le_length
  omega

/-- The estimate that places alone give. -/
theorem least_lowest {a d : Nat} (size : Size a d) (items : List Term) (ps : List (Nat × Nat)) :
    (∀ p ∈ ps, p.2 < a * 16) → ∀ low ≤ full,
      least (listCounts a d items) (ps.map (cell a)) low =
        ps.foldl (fun low p => min (times a d items p) low) low := by
  induction ps with
  | nil => intro _ low _; rfl
  | cons p ps ih =>
    intro within low top
    have first := list_at size (within p List.mem_cons_self) items
    have rest := ih (fun q mem => within q (List.mem_cons_of_mem _ mem))
      (min (times a d items p) low) (by omega)
    simp only [least, List.map_cons, List.foldl_cons, first] at rest ⊢
    rw [← rest, show min (min (times a d items p) full) low = min (times a d items p) low by omega]

end CountMinProof
