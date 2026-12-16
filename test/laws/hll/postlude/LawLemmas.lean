module

public import HLLLemmas
public import CodecLemmas
public import EctoLemmas
public import Elixir.Probably.HLLLawsTest

@[expose] public section

namespace Elixir.Probably.HLLLawsTest
open Lynx HLLProof Elixir.Probably.HLL Elixir.Probably.Codec

/-! What the preconditions of the laws give. -/

theorem sketch_eq (p registers : Term) : «sketch/2» p registers = .ok (sk p registers) := rfl

theorem sketch_valid {p registers : Term} (valid : «sketch?/2» p registers = .ok Term.true) :
    ∃ (n : Nat) (bytes : List UInt8), p = .integer n ∧ registers = bin bytes ∧ Good n bytes :=
  good_of_valid valid

theorem same_precision {a b : Nat} (same : Term.integer a = Term.integer b) : a = b := by
  injection same; omega

theorem precision {p : Term} (valid : «precision?/1» p = .ok Term.true) :
    ∃ n : Nat, p = .integer n ∧ 4 ≤ n ∧ n ≤ 16 := by
  unfold «precision?/1» at valid
  cases p <;> simp at valid
  rename_i p
  by_cases low : 4 ≤ p
  case neg => simp [low] at valid
  by_cases high : p ≤ 16
  case neg => simp [low, high] at valid
  exact ⟨p.toNat, by rw [Int.toNat_of_nonneg (by omega)], by omega, by omega⟩

theorem proper_list {xs : Term} (proper : «proper_list?/1» xs = .ok Term.true) :
    ∃ items, xs = Term.list items := by
  induction xs using «proper_list?/1».induct with
  | case1 head tail ih =>
    obtain ⟨items, rfl⟩ := ih (by simpa [«proper_list?/1»] using proper)
    exact ⟨head :: items, rfl⟩
  | case2 => exact ⟨[], rfl⟩
  | case3 xs notCons notNil =>
    rw [«proper_list?/1».eq_def] at proper
    split at proper <;> simp_all

theorem inputs {p xs ys : Term}
    (valid : Except.andAlso (Except.andAlso («precision?/1» p) («proper_list?/1» xs) true)
      («proper_list?/1» ys) true = .ok Term.true) :
    ∃ (n : Nat) (left right : List Term), p = .integer n ∧ xs = Term.list left ∧
      ys = Term.list right ∧ 4 ≤ n ∧ n ≤ 16 := by
  obtain ⟨front, validYs⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨validP, validXs⟩ := (Except.andAlso_eq_true _ _ _).mp front
  obtain ⟨n, rfl, low, high⟩ := precision validP
  obtain ⟨left, rfl⟩ := proper_list validXs
  obtain ⟨right, rfl⟩ := proper_list validYs
  exact ⟨n, left, right, rfl, rfl, rfl, low, high⟩

/-- The registers of a list of items. Those of two lists together join them. -/
theorem from_lists (n : Nat) (low : 4 ≤ n) (high : n ≤ 16) (left right : List Term) :
    ∃ a b : List UInt8, Good n a ∧ Good n b ∧
      «from_list/2» (.integer n) (Term.list left) = .ok (sk (.integer n) (bin a)) ∧
      «from_list/2» (.integer n) (Term.list right) = .ok (sk (.integer n) (bin b)) ∧
      «from_list/2» (.integer n) (Term.list (left ++ right)) =
        .ok (sk (.integer n) (bin (join a b))) ∧
      «from_list/2» (.integer n) (Term.list (right ++ left)) =
        .ok (sk (.integer n) (bin (join a b))) := by
  obtain ⟨a, goodA, addA⟩ := add_all_returns n low high left
  obtain ⟨b, goodB, addB⟩ := add_all_returns n low high right
  have empty := zeros_good n low high
  have fromA := addA _ empty.length
  have fromB := addB _ empty.length
  rw [zeros_join goodA] at fromA
  rw [zeros_join goodB] at fromB
  have both := add_all_append _ left right n low high _ empty.length rfl
  have swapped := add_all_append _ right left n low high _ empty.length rfl
  refine ⟨a, b, goodA, goodB, ?_, ?_, ?_, ?_⟩
  · simp [«from_list/2», new_returns n low high, fromA]
  · simp [«from_list/2», new_returns n low high, fromB]
  · simp [«from_list/2», new_returns n low high, both, fromA, addB a goodA.length]
  · simp [«from_list/2», new_returns n low high, swapped, fromB, addA b goodB.length, join_comm b a]

end Elixir.Probably.HLLLawsTest
