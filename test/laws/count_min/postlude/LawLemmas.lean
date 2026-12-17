module

public import SimpleLemmas
public import Elixir.Probably.CountMinLawsTest

@[expose] public section

namespace Elixir.Probably.CountMinLawsTest
open Lynx BlocksProof ItemsProof CountMinProof Elixir.Probably.CountMin

/-! What the preconditions of the laws give. -/

/-- An integer of at least one, as a guard checks it. -/
theorem positive {t : Term} (int : Erlang.erlang.«is_integer/1» t = .ok Term.true)
    (least : Erlang.erlang.«>=/2» t (.integer 1) = .ok Term.true) :
    ∃ n : Nat, t = .integer n ∧ 1 ≤ n := by
  cases t <;> simp at int
  rename_i n
  by_cases one : 1 ≤ n
  · exact ⟨n.toNat, by rw [Int.toNat_of_nonneg (by omega)], by omega⟩
  · simp [one] at least

/-- The checks are taken apart before looking at what the terms are. Otherwise there
is a case for a depth that is a float, where kernels get lost in its arithmetic. -/
theorem size_valid {width depth : Term} (valid : «size?/2» width depth = .ok Term.true) :
    ∃ m a d : Nat, width = .integer m ∧ depth = .integer d ∧ 1 ≤ m ∧ (m + 15) / 16 = a ∧
      Size a d := by
  unfold «size?/2» at valid
  simp only [Term.true, Except.andAlso_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨intM, leastM⟩, intD⟩, leastD⟩, many⟩, most⟩ := valid
  obtain ⟨m, rfl, some⟩ := positive intM leastM
  obtain ⟨d, rfl, one⟩ := positive intD leastD
  obtain ⟨a, across⟩ : ∃ a : Nat, (m + 15) / 16 = a := ⟨_, rfl⟩
  have quotient : ((m : Int) + 15).tdiv 16 = a := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have product : (a : Int) * d = ((a * d : Nat) : Int) := (Int.natCast_mul _ _).symm
  simp [-Int.natCast_mul, quotient, product] at many most
  exact ⟨m, a, d, rfl, rfl, some, across, ⟨Nat.mul_pos (by omega) one, by omega⟩, one, by omega⟩

theorem inputs {width depth xs : Term}
    (valid : Except.andAlso («size?/2» width depth)
      (Elixir.Probably.LawHelpers.«proper_list?/1» xs) true = .ok Term.true) :
    ∃ (m a d : Nat) (items : List Term), width = .integer m ∧ depth = .integer d ∧
      xs = Term.list items ∧ 1 ≤ m ∧ (m + 15) / 16 = a ∧ Size a d := by
  obtain ⟨validSize, validXs⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨m, a, d, rfl, rfl, some, across, size⟩ := size_valid validSize
  obtain ⟨items, rfl⟩ := proper_list validXs
  exact ⟨m, a, d, items, rfl, rfl, rfl, some, across, size⟩

theorem natural {t : Term} (valid : «natural?/1» t = .ok Term.true) :
    ∃ n : Nat, t = .integer n := by
  unfold «natural?/1» at valid
  cases t <;> simp at valid
  rename_i n
  by_cases low : 0 ≤ n
  · exact ⟨n.toNat, by rw [Int.toNat_of_nonneg low]⟩
  · simp [low] at valid

theorem from_list_returns {m a d : Nat} (size : Size a d) (some : 1 ≤ m)
    (across : (m + 15) / 16 = a) (items : List Term) :
    «from_list/3» (.integer m) (.integer d) (Term.list items) =
      .ok (CountMinProof.sketch a d (listCounts a d items)) := by
  have added := add_all_returns size items noBits_good
  rw [sum_comm, sum_none (listCounts_good a d items)] at added
  simp only [«from_list/3», sized_returns size some across, ok_bind, added]

theorem sketch_eq (width depth t : Term) : «sketch/3» width depth t =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Probably.CountMin"), (.atom "width", width),
      (.atom "depth", depth), (.atom "tree", t)]) := rfl

theorem sketch_valid {width depth t : Term}
    (valid : «sketch?/3» width depth t = .ok Term.true) :
    ∃ (a d : Nat) (w : Bits), width = .integer ((a * 16 : Nat) : Int) ∧ depth = .integer d ∧
      t = tree w (level (a * d)) 0 (a * d) ∧ Size a d ∧ Good w := good_of_valid valid

theorem sketch_and_amount {width depth t amount : Term}
    (valid : Except.andAlso («sketch?/3» width depth t) («natural?/1» amount) true =
      .ok Term.true) :
    ∃ (a d m : Nat) (w : Bits), width = .integer ((a * 16 : Nat) : Int) ∧ depth = .integer d ∧
      t = tree w (level (a * d)) 0 (a * d) ∧ amount = .integer m ∧ Size a d ∧ Good w := by
  obtain ⟨validT, validM⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨a, d, w, rfl, rfl, rfl, size, good⟩ := sketch_valid validT
  obtain ⟨m, rfl⟩ := natural validM
  exact ⟨a, d, m, w, rfl, rfl, rfl, rfl, size, good⟩

/-- A second sketch of the same size. -/
theorem another {a d : Nat} {t : Term}
    (valid : «sketch?/3» (.integer ((a * 16 : Nat) : Int)) (.integer d) t = .ok Term.true) :
    ∃ w : Bits, t = tree w (level (a * d)) 0 (a * d) ∧ Good w := by
  obtain ⟨a', d', w, sameA, sameD, rfl, _, good⟩ := sketch_valid valid
  injection sameA with sameA
  injection sameD with sameD
  obtain rfl : a = a' := by omega
  obtain rfl : d = d' := by omega
  exact ⟨w, rfl, good⟩

theorem two_sketches {width depth s t : Term}
    (valid : Except.andAlso («sketch?/3» width depth s) («sketch?/3» width depth t) true =
      .ok Term.true) :
    ∃ (a d : Nat) (w v : Bits), width = .integer ((a * 16 : Nat) : Int) ∧ depth = .integer d ∧
      s = tree w (level (a * d)) 0 (a * d) ∧ t = tree v (level (a * d)) 0 (a * d) ∧ Size a d ∧
      Good w ∧ Good v := by
  obtain ⟨validS, validT⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨a, d, w, rfl, rfl, rfl, size, goodW⟩ := sketch_valid validS
  obtain ⟨v, rfl, goodV⟩ := another validT
  exact ⟨a, d, w, v, rfl, rfl, rfl, rfl, size, goodW, goodV⟩

/-- Adding in two steps is adding the sum at once. -/
theorem counts_twice (a : Nat) (ps : List (Nat × Nat)) (w : Bits) (m n : Nat) :
    sum (sum w (counts a ps m)) (counts a ps n) = sum w (counts a ps (m + n)) := by
  funext i j
  simp only [joinBits, plus, counts]
  split <;> omega

end Elixir.Probably.CountMinLawsTest
