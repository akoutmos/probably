module

public import SimpleLemmas
public import Elixir.Probably.MinHashLawsTest

@[expose] public section

namespace Elixir.Probably.MinHashLawsTest
open Lynx BlocksProof ItemsProof MinHashProof Elixir.Probably.MinHash

/-! What the preconditions of the laws give. -/

theorem slots_valid {slots : Term} (valid : «slots?/1» slots = .ok Term.true) :
    ∃ m a : Nat, slots = .integer m ∧ 1 ≤ m ∧ m ≤ 65536 ∧ (m + 15) / 16 = a ∧ Size a := by
  unfold «slots?/1» at valid
  cases slots <;> simp at valid
  rename_i m
  by_cases some : 1 ≤ m
  case neg => simp [some] at valid
  by_cases most : m ≤ 65536
  case neg => simp [some, most] at valid
  obtain ⟨m, rfl⟩ : ∃ n : Nat, m = n := ⟨m.toNat, by omega⟩
  exact ⟨m, _, rfl, by omega, by omega, rfl, ⟨by omega, by omega⟩⟩

theorem inputs {slots xs ys : Term}
    (valid : Except.andAlso
      (Except.andAlso («slots?/1» slots) (Elixir.Probably.LawHelpers.«proper_list?/1» xs) true)
      (Elixir.Probably.LawHelpers.«proper_list?/1» ys) true = .ok Term.true) :
    ∃ (m a : Nat) (left right : List Term), slots = .integer m ∧ xs = Term.list left ∧
      ys = Term.list right ∧ 1 ≤ m ∧ m ≤ 65536 ∧ (m + 15) / 16 = a ∧ Size a := by
  obtain ⟨front, validYs⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨validSlots, validXs⟩ := (Except.andAlso_eq_true _ _ _).mp front
  obtain ⟨m, a, rfl, some, most, rounded, size⟩ := slots_valid validSlots
  obtain ⟨left, rfl⟩ := proper_list validXs
  obtain ⟨right, rfl⟩ := proper_list validYs
  exact ⟨m, a, left, right, rfl, rfl, rfl, some, most, rounded, size⟩

theorem from_list_returns {m a : Nat} (some : 1 ≤ m) (most : m ≤ 65536)
    (rounded : (m + 15) / 16 = a) (size : Size a) (items : List Term) :
    «from_list/2» (.integer m) (Term.list items) =
      .ok (MinHashProof.sketch a (listMarks a items)) := by
  have added := add_all_returns size items noBits
  rw [join_comm, join_none] at added
  simp only [«from_list/2», MinHashProof.new_returns some most rounded, ok_bind, added]

theorem sketch_eq (slots t : Term) : «sketch/2» slots t =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Probably.MinHash"), (.atom "slots", slots),
      (.atom "tree", t)]) := rfl

theorem sketch_valid {slots t : Term} (valid : «sketch?/2» slots t = .ok Term.true) :
    ∃ (a : Nat) (w : Bits), slots = .integer ((a * 16 : Nat) : Int) ∧
      t = tree w (level a) 0 a ∧ Size a ∧ Good w := good_of_valid valid

/-- A second sketch of the same size. -/
theorem another {a : Nat} {t : Term}
    (valid : «sketch?/2» (.integer ((a * 16 : Nat) : Int)) t = .ok Term.true) :
    ∃ w : Bits, t = tree w (level a) 0 a ∧ Good w := by
  obtain ⟨a', w, same, rfl, _, good⟩ := sketch_valid valid
  injection same with same
  obtain rfl : a = a' := by omega
  exact ⟨w, rfl, good⟩

theorem two_sketches {slots s t : Term}
    (valid : Except.andAlso («sketch?/2» slots s) («sketch?/2» slots t) true = .ok Term.true) :
    ∃ (a : Nat) (w v : Bits), slots = .integer ((a * 16 : Nat) : Int) ∧
      s = tree w (level a) 0 a ∧ t = tree v (level a) 0 a ∧ Size a ∧ Good w ∧ Good v := by
  obtain ⟨validS, validT⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨a, w, rfl, rfl, size, goodW⟩ := sketch_valid validS
  obtain ⟨v, rfl, goodV⟩ := another validT
  exact ⟨a, w, v, rfl, rfl, rfl, size, goodW, goodV⟩

theorem same_marks (a : Nat) {xs ys : List Term} (canonicalX : (Term.list xs).Canonical)
    (canonicalY : (Term.list ys).Canonical)
    (valid : «same_items?/2» (Term.list xs) (Term.list ys) = .ok Term.true) :
    listMarks a xs = listMarks a ys := by
  obtain ⟨left, right⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  exact marks_same a (subset_member canonicalY xs canonicalX left)
    (subset_member canonicalX ys canonicalY right)

theorem slot_valid {m a : Nat} {slot : Term} (rounded : (m + 15) / 16 = a)
    (valid : «slot?/2» (.integer m) slot = .ok Term.true) :
    ∃ s : Nat, slot = .integer s ∧ s < a * 16 := by
  unfold «slot?/2» at valid
  cases slot <;> simp at valid
  rename_i s
  by_cases low : 0 ≤ s
  case neg => simp [low] at valid
  simp only [low, round_up_returns rounded] at valid
  by_cases within : s < ((a * 16 : Nat) : Int)
  · exact ⟨s.toNat, by rw [Int.toNat_of_nonneg low], by omega⟩
  · simp [-Int.natCast_mul, within] at valid

theorem value_returns {a s : Nat} (size : Size a) (within : s < a * 16) (w : Bits) :
    «value/2» (MinHashProof.sketch a w) (.integer s) =
      .ok (.integer ((w (s / 16) (s % 16) : Nat) : Int)) := by
  have read := fetch_returns size.count (show s / 16 < a by omega) w
  have old := element_tuple (f := fun j => .integer (w (s / 16) j : Nat))
    (show s % 16 < 16 by omega)
  unfold «value/2»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul]
  rw [show ((a * 16 : Nat) : Int) / 16 = a by omega, show (s : Int) / 16 = ((s / 16 : Nat) : Int) by
    omega, show (s : Int) % 16 = ((s % 16 : Nat) : Int) by omega]
  simp only [read, ok_bind, block, old]

end Elixir.Probably.MinHashLawsTest
