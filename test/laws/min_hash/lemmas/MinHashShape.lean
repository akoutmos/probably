module

public import BlocksValid
public import Elixir.Probably.MinHash

@[expose] public section

namespace MinHashProof
open Lynx BlocksProof Elixir.Probably.MinHash

/-! Whole sketches, of `a` blocks of 16 slots. -/

/-- The struct `%Probably.MinHash{}` of `16 * a` slots. -/
abbrev sketch (a : Nat) (w : Bits) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Probably.MinHash"),
    (.atom "slots", .integer ((a * 16 : Nat) : Int)), (.atom "tree", tree w (level a) 0 a)]

structure Size (a : Nat) : Prop where
  some : 1 ≤ a
  most : a ≤ 4096

theorem Size.count {a : Nat} (size : Size a) : Count a :=
  ⟨size.some, Nat.le_trans size.most (by decide)⟩

/-- The size as guards compute it. -/
theorem size_of {a : Nat} (size : Size a) :
    ((a * 16 : Nat) : Int) % 16 = 0 ∧ ((a * 16 : Nat) : Int) / 16 = a ∧
    (0 : Int) ≤ ((a * 16 : Nat) : Int) ∧ (16 : Int) ≤ ((a * 16 : Nat) : Int) ∧
    ((a * 16 : Nat) : Int) ≤ 65536 := by
  obtain ⟨some, most⟩ := size
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem valid_of_good {a : Nat} (size : Size a) {w : Bits} (good : Good w) :
    «valid?/1» (sketch a w) = .ok Term.true := by
  have valid := (valid_iff size.count _).mpr ⟨w, good, rfl⟩
  unfold «valid?/1»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, size_of size, valid]

theorem good_of_valid {slots t : Term}
    (valid : «valid?/1» (.map [(.atom "__struct__", .atom "Elixir.Probably.MinHash"),
      (.atom "slots", slots), (.atom "tree", t)]) = .ok Term.true) :
    ∃ (a : Nat) (w : Bits), slots = .integer ((a * 16 : Nat) : Int) ∧
      t = tree w (level a) 0 a ∧ Size a ∧ Good w := by
  unfold «valid?/1» at valid
  cases slots <;> simp [Term.getMapKeys] at valid
  rename_i m
  by_cases some : 16 ≤ m
  case neg => simp [some] at valid
  by_cases most : m ≤ 65536
  case neg => simp [some, most] at valid
  have remainder : m.tmod 16 = m % 16 := Int.tmod_eq_emod_of_nonneg (by omega)
  have quotient : m.tdiv 16 = m / 16 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  by_cases whole : m % 16 = 0
  case neg => simp [some, most, remainder, whole] at valid
  obtain ⟨a, rfl⟩ : ∃ a : Nat, m = ((a * 16 : Nat) : Int) := ⟨(m / 16).toNat, by omega⟩
  rw [show ((a * 16 : Nat) : Int) / 16 = a by omega] at quotient
  simp [-Int.natCast_mul, some, most, remainder, whole, quotient] at valid
  have size : Size a := ⟨by omega, by omega⟩
  obtain ⟨w, good, same⟩ := (valid_iff size.count t).mp valid
  exact ⟨a, w, rfl, same, size, good⟩

end MinHashProof
