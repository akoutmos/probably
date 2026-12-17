module

public import SimpleLemmas
public import Elixir.Probably.BloomLawsTest

@[expose] public section

namespace Elixir.Probably.BloomLawsTest
open Lynx BloomProof Elixir.Probably.Bloom

/-! What the preconditions of the laws give. -/

theorem size_valid {blocks hashes : Term} (valid : «size?/2» blocks hashes = .ok Term.true) :
    ∃ n k : Nat, blocks = .integer n ∧ hashes = .integer k ∧ Size n k := by
  unfold «size?/2» at valid
  cases blocks <;> simp at valid
  rename_i n
  by_cases some : 1 ≤ n
  case neg => simp [some] at valid
  by_cases most : n ≤ 33554432
  case neg => simp [some, most] at valid
  cases hashes <;> simp [some, most] at valid
  rename_i k
  by_cases one : 1 ≤ k
  case neg => simp [one] at valid
  by_cases many : k ≤ 32
  case neg => simp [one, many] at valid
  exact ⟨n.toNat, k.toNat, by rw [Int.toNat_of_nonneg (by omega)],
    by rw [Int.toNat_of_nonneg (by omega)], by omega, by omega, by omega, by omega⟩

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

theorem inputs {blocks hashes xs ys : Term}
    (valid : Except.andAlso (Except.andAlso («size?/2» blocks hashes) («proper_list?/1» xs) true)
      («proper_list?/1» ys) true = .ok Term.true) :
    ∃ (n k : Nat) (left right : List Term), blocks = .integer n ∧ hashes = .integer k ∧
      xs = Term.list left ∧ ys = Term.list right ∧ Size n k := by
  obtain ⟨front, validYs⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨validSize, validXs⟩ := (Except.andAlso_eq_true _ _ _).mp front
  obtain ⟨n, k, rfl, rfl, size⟩ := size_valid validSize
  obtain ⟨left, rfl⟩ := proper_list validXs
  obtain ⟨right, rfl⟩ := proper_list validYs
  exact ⟨n, k, left, right, rfl, rfl, rfl, rfl, size⟩

theorem from_list_returns {n k : Nat} (size : Size n k) (items : List Term) :
    «from_list/3» (.integer n) (.integer k) (Term.list items) =
      .ok (filter n k (listBits n k items)) := by
  have added := add_all_returns size items noBits
  rw [orBits_comm, orBits_none] at added
  simp [«from_list/3», sized_returns size, added]

theorem filter_eq (blocks hashes t : Term) : «filter/3» blocks hashes t =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Probably.Bloom"), (.atom "blocks", blocks),
      (.atom "hashes", hashes), (.atom "tree", t)]) := rfl

theorem filter_valid {blocks hashes t : Term}
    (valid : «filter?/3» blocks hashes t = .ok Term.true) :
    ∃ (n k : Nat) (w : Bits), blocks = .integer n ∧ hashes = .integer k ∧
      t = tree w (level n) 0 n ∧ Size n k ∧ Good w := good_of_valid valid

/-- A second filter of the same size. -/
theorem another {n k : Nat} {t : Term}
    (valid : «filter?/3» (.integer n) (.integer k) t = .ok Term.true) :
    ∃ w : Bits, t = tree w (level n) 0 n ∧ Good w := by
  obtain ⟨n', k', w, sameN, _, rfl, _, good⟩ := filter_valid valid
  injection sameN with sameN
  obtain rfl : n = n' := by omega
  exact ⟨w, rfl, good⟩

theorem two_filters {blocks hashes a b : Term}
    (valid : Except.andAlso («filter?/3» blocks hashes a) («filter?/3» blocks hashes b) true =
      .ok Term.true) :
    ∃ (n k : Nat) (w v : Bits), blocks = .integer n ∧ hashes = .integer k ∧
      a = tree w (level n) 0 n ∧ b = tree v (level n) 0 n ∧ Size n k ∧ Good w ∧ Good v := by
  obtain ⟨validA, validB⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨n, k, w, rfl, rfl, rfl, size, goodW⟩ := filter_valid validA
  obtain ⟨v, rfl, goodV⟩ := another validB
  exact ⟨n, k, w, v, rfl, rfl, rfl, rfl, size, goodW, goodV⟩

theorem bits_of_member {n k : Nat} (size : Size n k) {w : Bits} {item : Term}
    (member : «member?/2» (filter n k w) item = .ok Term.true) :
    orBits w (itemBits n k item) = w := by
  obtain ⟨answer, returned, means⟩ := member_returns size w item
  cases answer with
  | true => exact means.mp rfl
  | false => rw [returned] at member; simp at member

theorem append_cons (left right : List Term) (item : Term) :
    Erlang.erlang.«++/2» (Term.list left) (.cons item (Term.list right)) =
      .ok (Term.list (left ++ item :: right)) := Erlang.erlang.«++/2_lists» left (item :: right)

/-- A filter that has an item's bits among its own has the item. -/
theorem member_of_bits {n k : Nat} (size : Size n k) {w : Bits} {item : Term}
    (has : orBits w (itemBits n k item) = w) :
    «member?/2» (filter n k w) item = .ok Term.true := by
  obtain ⟨answer, returned, means⟩ := member_returns size w item
  rw [returned, means.mpr has]; rfl

end Elixir.Probably.BloomLawsTest
