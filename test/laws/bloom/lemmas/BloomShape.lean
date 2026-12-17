module

public import BlocksValid
public import Elixir.Probably.Bloom

@[expose] public section

namespace BloomProof
open Lynx BlocksProof Elixir.Probably.Bloom

/-! Whole filters. -/

/-- The struct `%Probably.Bloom{}` of `n` blocks and `k` bits per item. -/
abbrev filter (n k : Nat) (w : Bits) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Probably.Bloom"), (.atom "blocks", .integer n),
    (.atom "hashes", .integer k), (.atom "tree", tree w (level n) 0 n)]

structure Size (n k : Nat) : Prop where
  blocks : Count n
  one : 1 ≤ k
  many : k ≤ 32

/-- The sizes as guards compare them. -/
theorem size_of {n k : Nat} (size : Size n k) :
    (1 : Int) ≤ n ∧ (n : Int) ≤ 33554432 ∧ (1 : Int) ≤ k ∧ (k : Int) ≤ 32 := by
  obtain ⟨⟨some, most⟩, one, many⟩ := size; omega

theorem valid_of_good {n k : Nat} (size : Size n k) {w : Bits} (good : Good w) :
    «valid?/1» (filter n k w) = .ok Term.true := by
  have valid := (valid_iff size.blocks _).mpr ⟨w, good, rfl⟩
  unfold «valid?/1»
  simp [Term.getMapKeys, size_of size, valid]

theorem good_of_valid {blocks hashes t : Term}
    (valid : «valid?/1» (.map [(.atom "__struct__", .atom "Elixir.Probably.Bloom"),
      (.atom "blocks", blocks), (.atom "hashes", hashes), (.atom "tree", t)]) = .ok Term.true) :
    ∃ (n k : Nat) (w : Bits), blocks = .integer n ∧ hashes = .integer k ∧
      t = tree w (level n) 0 n ∧ Size n k ∧ Good w := by
  unfold «valid?/1» at valid
  cases blocks <;> simp [Term.getMapKeys] at valid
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
  obtain ⟨n, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ m : Nat, k = m := ⟨k.toNat, by omega⟩
  simp [one, many] at valid
  have count : Count n := ⟨by omega, by omega⟩
  obtain ⟨w, good, same⟩ := (valid_iff count t).mp valid
  exact ⟨n, k, w, rfl, rfl, same, ⟨count, by omega, by omega⟩, good⟩

end BloomProof
