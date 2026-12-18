module

public import Lynx
public import Lynx.Modules.Erlang.erlang

@[expose] public section

namespace MinHashProof
open Lynx Lynx.Term

/-! Dividing two counts, as floats. -/

abbrev zero : FiniteFloat := ⟨Bool.false, 0, 0⟩
abbrev one : FiniteFloat := ⟨Bool.false, 1023, 0⟩

theorem zero_is : zero.toRat = 0 := FiniteFloat.toRat_zero _
theorem one_is : one.toRat = 1 := by
  have back : (2 : Rat) ^ (-52 : Int) = ((2 : Rat) ^ 52)⁻¹ := Rat.zpow_neg 2 52
  have whole : ((2 ^ 52 + 0 : Nat) : Rat) = (2 : Rat) ^ 52 := by rw [Nat.add_zero, Rat.natCast_pow]; rfl
  show ((2 ^ 52 + 0 : Nat) : Rat) * (2 : Rat) ^ (-52 : Int) = 1
  rw [back, whole]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos (by decide)))

theorem rat_le_one {s u : Nat} (positive : 1 ≤ u) (part : s ≤ u) : (s : Rat) / (u : Rat) ≤ 1 := by
  have : (0 : Rat) < u := Rat.natCast_pos.mpr positive
  apply Classical.byContradiction
  intro more
  have more := (Rat.lt_div_iff this).mp (Rat.not_le.mp more)
  rw [Rat.one_mul] at more
  exact absurd (Rat.natCast_le_natCast.mpr part) (Rat.not_le.mpr more)

theorem rat_nonneg {s u : Nat} (positive : 1 ≤ u) : (0 : Rat) ≤ (s : Rat) / (u : Rat) := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr positive)))

/-- The nearest float of a number between zero and one is between them too. -/
theorem nearest_fraction {x : Rat} {q : FiniteFloat} (low : 0 ≤ x) (high : x ≤ 1)
    (nearest : FiniteFloat.Nearest x q) : 0 ≤ q.toRat ∧ q.toRat ≤ 1 := by
  have below := (nearest zero).1
  have above := (nearest one).1
  rw [zero_is] at below
  rw [one_is] at above
  constructor
  · apply Classical.byContradiction
    intro negative
    have negative := Rat.not_le.mp negative
    have square := Rat.mul_pos (show 0 < -q.toRat by grind) (show 0 < -q.toRat by grind)
    have mixed := Rat.mul_nonneg (show 0 ≤ -q.toRat by grind) low
    grind
  · apply Classical.byContradiction
    intro more
    have more := Rat.not_le.mp more
    have square := Rat.mul_pos (show 0 < q.toRat - 1 by grind)
      (show 0 < q.toRat + 1 - 2 * x by grind)
    grind

/-- A count as a float is exact. -/
theorem count_float (n : Nat) (small : n ≤ 2 ^ 53) : ∃ f : FiniteFloat,
    FiniteFloat.ofInt n = some f ∧ f.toRat = n ∧ f.magnitude = n := by
  obtain ⟨f, converted, exact⟩ := FiniteFloat.ofInt_exact n (by omega)
  have sign := (FiniteFloat.ofInt_bounds converted).2.2
  have positive : f.negative = Bool.false := by rw [sign]; simp
  have value : f.toRat = (n : Rat) := by rw [exact]; rfl
  refine ⟨f, converted, value, ?_⟩
  rw [← value]
  simp [FiniteFloat.toRat, positive]

theorem power_gap (a b : Nat) (some : 1 ≤ a) (more : a + 1 ≤ b) :
    (2 : Rat) ≤ 2 ^ b - 2 ^ a := by
  have whole : 2 ^ a + 2 ≤ 2 ^ b := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) more
    have := Nat.pow_le_pow_right (n := 2) (by decide) some
    rw [Nat.pow_succ] at *
    omega
  have whole := Rat.natCast_le_natCast.mpr whole
  rw [Rat.natCast_add, Rat.natCast_pow, Rat.natCast_pow, Rat.natCast_ofNat] at whole
  grind

/-- A quotient of at most one is finite. -/
theorem divides {a b : FiniteFloat} (positive : 0 < b.magnitude) (nonzero : b.toRat ≠ 0)
    (part : a.magnitude ≤ b.magnitude) : (a.div b).isSome := by
  refine FiniteFloat.div_isSome_of_lt a b nonzero ?_
  have twice := Rat.mul_le_mul_of_nonneg_right (power_gap 970 1024 (by decide) (by decide))
    (Rat.le_of_lt positive)
  have chain : ∀ x y z : Rat, 0 < y → x ≤ y → 2 * y ≤ z → x < z := by
    intro x y z; grind
  exact chain _ _ _ positive part twice

/-- For any operation, as some kernels would compute out a division of floats. -/
theorem both_some {α β : Type} (op : α → α → Option α) {x y : Option α} {a b q : α}
    (left : x = some a) (right : y = some b) (result : op a b = some q) (failed : β)
    (next : α → β) : (x >>= fun a => y >>= op a).elim failed next = next q := by
  subst left right
  show (op a b).elim failed next = next q
  rw [result]; rfl

theorem divide_floats {s u : Int} {a b q : FiniteFloat} (left : FiniteFloat.ofInt s = some a)
    (right : FiniteFloat.ofInt u = some b) (divided : a.div b = some q) :
    Erlang.erlang.«//2» (.integer s) (.integer u) = .ok (.float q) :=
  both_some FiniteFloat.div left right divided _ _

theorem divide_returns {s u : Nat} (some : 1 ≤ u) (part : s ≤ u) (small : u ≤ 2 ^ 53) :
    ∃ q : FiniteFloat, Erlang.erlang.«//2» (.integer s) (.integer u) = .ok (.float q) ∧
      0 ≤ q.toRat ∧ q.toRat ≤ 1 := by
  obtain ⟨a, fromS, valueS, sizeS⟩ := count_float s (Nat.le_trans part small)
  obtain ⟨b, fromU, valueU, sizeU⟩ := count_float u small
  have positive : (0 : Rat) < u := Rat.natCast_pos.mpr some
  obtain ⟨q, divided⟩ := Option.isSome_iff_exists.mp (divides (a := a) (b := b)
    (by rw [sizeU]; exact positive) (by rw [valueU]; exact (Rat.ne_of_lt positive).symm)
    (by rw [sizeS, sizeU]; exact Rat.natCast_le_natCast.mpr part))
  have nearest := FiniteFloat.div_nearest divided
  rw [valueS, valueU] at nearest
  exact ⟨q, divide_floats fromS fromU divided,
    nearest_fraction (rat_nonneg some) (rat_le_one some part) nearest⟩

theorem fraction_le {a b : FiniteFloat} (under : a.toRat ≤ b.toRat) :
    Erlang.erlang.«=</2» (.float a) (.float b) = .ok Term.true := by
  unfold Erlang.erlang.«=</2»
  rw [compare_floats]
  have : (compareOfLessAndEq a.toRat b.toRat).isLE := by
    unfold compareOfLessAndEq
    split
    · rfl
    · split
      · rfl
      · rename_i more other
        exact absurd (Rat.le_antisymm under (Rat.not_lt.mp more)) other
  simp [this]

end MinHashProof
