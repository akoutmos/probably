module

public import BlocksValid
public import Elixir.Probably.CountMin

@[expose] public section

namespace CountMinProof
open Lynx BlocksProof Elixir.Probably.CountMin

/-! Whole sketches. A row is `a` blocks, so `16 * a` counters. -/

/-- The struct `%Probably.CountMin{}` of `d` rows of `a` blocks. -/
abbrev sketch (a d : Nat) (w : Bits) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Probably.CountMin"),
    (.atom "width", .integer ((a * 16 : Nat) : Int)), (.atom "depth", .integer d),
    (.atom "tree", tree w (level (a * d)) 0 (a * d))]

structure Size (a d : Nat) : Prop where
  blocks : Count (a * d)
  one : 1 ≤ d
  many : d ≤ 32

theorem Size.wide {a d : Nat} (size : Size a d) : 1 ≤ a := by
  rcases Nat.eq_zero_or_pos a with rfl | some
  · have := size.blocks.some; simp at this
  · exact some

/-- A row has at most `2 ^ 29` counters. -/
theorem Size.narrow {a d : Nat} (size : Size a d) : a ≤ 33554432 := by
  have := Nat.le_mul_of_pos_right a size.one
  have := size.blocks.most
  omega

/-- The size as guards compute it. -/
theorem size_of {a d : Nat} (size : Size a d) :
    ((a * 16 : Nat) : Int) % 16 = 0 ∧ ((a * 16 : Nat) : Int) / 16 = a ∧
    (a : Int) * d = ((a * d : Nat) : Int) ∧ (0 : Int) ≤ ((a * 16 : Nat) : Int) ∧
    (1 : Int) ≤ ((a * 16 : Nat) : Int) ∧ (1 : Int) ≤ d ∧ (d : Int) ≤ 32 ∧
    (1 : Int) ≤ ((a * d : Nat) : Int) ∧ ((a * d : Nat) : Int) ≤ 33554432 := by
  have wide := size.wide
  obtain ⟨⟨some, most⟩, one, many⟩ := size
  exact ⟨by omega, by omega, (Int.natCast_mul _ _).symm, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

theorem valid_of_good {a d : Nat} (size : Size a d) {w : Bits} (good : Good w) :
    «valid?/1» (sketch a d w) = .ok Term.true := by
  have valid := (valid_iff size.blocks _).mpr ⟨w, good, rfl⟩
  unfold «valid?/1»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, size_of size, valid]

theorem good_of_valid {width depth t : Term}
    (valid : «valid?/1» (.map [(.atom "__struct__", .atom "Elixir.Probably.CountMin"),
      (.atom "width", width), (.atom "depth", depth), (.atom "tree", t)]) = .ok Term.true) :
    ∃ (a d : Nat) (w : Bits), width = .integer ((a * 16 : Nat) : Int) ∧ depth = .integer d ∧
      t = tree w (level (a * d)) 0 (a * d) ∧ Size a d ∧ Good w := by
  unfold «valid?/1» at valid
  cases width <;> simp [Term.getMapKeys] at valid
  rename_i m
  by_cases some : 1 ≤ m
  case neg => simp [some] at valid
  have remainder : m.tmod 16 = m % 16 := Int.tmod_eq_emod_of_nonneg (by omega)
  have quotient : m.tdiv 16 = m / 16 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  by_cases whole : m % 16 = 0
  case neg => simp [some, remainder, whole] at valid
  cases depth <;> simp [some, remainder, whole] at valid
  rename_i k
  by_cases one : 1 ≤ k
  case neg => simp [one] at valid
  by_cases many : k ≤ 32
  case neg => simp [one, many] at valid
  obtain ⟨a, rfl⟩ : ∃ a : Nat, m = ((a * 16 : Nat) : Int) := ⟨(m / 16).toNat, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d : Nat, k = d := ⟨k.toNat, by omega⟩
  rw [show ((a * 16 : Nat) : Int) / 16 = a by omega] at quotient
  have product : (a : Int) * d = ((a * d : Nat) : Int) := (Int.natCast_mul _ _).symm
  simp only [quotient, product] at valid
  by_cases least : (1 : Int) ≤ ((a * d : Nat) : Int)
  case neg => simp [-Int.natCast_mul, one, many, least] at valid
  by_cases most : ((a * d : Nat) : Int) ≤ 33554432
  case neg => simp [-Int.natCast_mul, one, many, least, most] at valid
  simp [-Int.natCast_mul, one, many, least, most] at valid
  have count : Count (a * d) := ⟨by omega, by omega⟩
  obtain ⟨w, good, same⟩ := (valid_iff count t).mp valid
  exact ⟨a, d, w, rfl, rfl, same, ⟨count, by omega, by omega⟩, good⟩

end CountMinProof
