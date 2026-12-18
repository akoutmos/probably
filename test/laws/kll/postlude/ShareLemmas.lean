module

public import KLLShape

@[expose] public section

namespace KLLProof
open Lynx Lynx.Term

/-! The place of a share among all items, which takes a product of a float and an integer. -/

/-- The value of a number. -/
def num : Term → Rat
  | .integer n => n
  | .float f => f.toRat
  | _ => 0

def Number (t : Term) : Prop := (∃ n, t = .integer n) ∨ ∃ f, t = .float f

theorem compare_numbers {a b : Term} (left : Number a) (right : Number b) :
    Term.compare (Term.fuel a b) a b = Compare.ratCompare (num a) (num b) := by
  rcases left with ⟨n, rfl⟩ | ⟨f, rfl⟩ <;> rcases right with ⟨m, rfl⟩ | ⟨g, rfl⟩ <;>
    rw [Term.compare_step] <;> rfl

/-- Numbers compare by their values, also when one is a float and the other is not. -/
theorem le_iff {a b : Term} (left : Number a) (right : Number b) : LE a b ↔ num a ≤ num b := by
  unfold LE Term.sortLE
  rw [compare_numbers left right, Compare.ratCompare]
  unfold compareOfLessAndEq
  split
  · rename_i less; simp [Ordering.isLE, Rat.le_of_lt less]
  · rename_i more
    split
    · rename_i same; simp [Ordering.isLE, same]
    · rename_i other
      simp only [Ordering.isLE, Bool.false_eq_true, false_iff]
      exact fun le => other (Rat.le_antisymm le (Rat.not_lt.mp more))

/-- A number from 0 to 1. -/
structure Share (t : Term) : Prop where
  number : Number t
  low : 0 ≤ num t
  high : num t ≤ 1

/-- Rounding to the nearest float keeps numbers in order. -/
theorem nearest_mono {x y : Rat} {a b : FiniteFloat} (less : x < y)
    (first : FiniteFloat.Nearest x a) (second : FiniteFloat.Nearest y b) : a.toRat ≤ b.toRat := by
  have left := (first b).1
  have right := (second a).1
  apply Classical.byContradiction
  intro more
  have more := Rat.not_le.mp more
  have product := Rat.mul_pos (show 0 < a.toRat - b.toRat by grind) (show 0 < y - x by grind)
  grind

theorem power_room {a b c : Nat} (small : c ≤ a) (more : a + 1 ≤ b) :
    (2 : Rat) ^ c ≤ 2 ^ b - 2 ^ a := by
  have whole : 2 ^ c + 2 ^ a ≤ 2 ^ b := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) more
    have := Nat.pow_le_pow_right (n := 2) (by decide) small
    rw [Nat.pow_succ] at *
    omega
  have whole := Rat.natCast_le_natCast.mpr whole
  rw [Rat.natCast_add, Rat.natCast_pow, Rat.natCast_pow, Rat.natCast_pow, Rat.natCast_ofNat]
    at whole
  grind

/-- A total as a float. -/
theorem total_float {n : Nat} (some : 1 ≤ n) (small : n ≤ 72057594037927935) :
    ∃ t : FiniteFloat, FiniteFloat.ofInt n = .some t ∧ 0 < t.toRat ∧ t.toRat = t.magnitude ∧
      t.magnitude ≤ 2 ^ 57 := by
  have under : (n : Rat) ≤ 2 ^ 56 := by
    have := Rat.natCast_le_natCast.mpr (show n ≤ 2 ^ 56 by omega)
    rwa [Rat.natCast_pow, Rat.natCast_ofNat] at this
  have above : (1 : Rat) ≤ n := by
    have := Rat.natCast_le_natCast.mpr some
    exact this
  have finite : (FiniteFloat.ofInt n).isSome := by
    refine FiniteFloat.ofInt_isSome n ?_
    have room := power_room (a := 970) (b := 1024) (c := 57) (by decide) (by decide)
    have same : ((n : Int).natAbs : Rat) = n := by simp
    rw [same]
    have : (2 : Rat) ^ 56 < 2 ^ 57 := by
      rw [Rat.pow_succ]; have : (0 : Rat) < 2 ^ 56 := Rat.pow_pos (by decide)
      grind
    generalize (2 : Rat) ^ 1024 - 2 ^ 970 = top at *
    grind
  obtain ⟨t, converted⟩ := Option.isSome_iff_exists.mp finite
  obtain ⟨low, high, sign⟩ := FiniteFloat.ofInt_bounds converted
  have same : ((n : Int).natAbs : Rat) = n := by simp
  rw [same] at low high
  have positive : t.negative = Bool.false := by rw [sign]; simp
  have value : t.toRat = t.magnitude := by simp [FiniteFloat.toRat, positive]
  refine ⟨t, converted, ?_, value, ?_⟩
  · rw [value]; grind
  · grind

/-- A product of a float and an integer, for any operations, as some kernels would compute out
a product of floats. -/
theorem then_some {α β : Type} (op : α → Option α) {x : Option α} {a q : α} (right : x = some a)
    (result : op a = some q) (failed : β) (next : α → β) :
    (x >>= op).elim failed next = next q := by
  subst right
  show (op a).elim failed next = next q
  rw [result]; rfl

/-- The product of a share and a total, and the integer above it. -/
def Ceil (share : Term) (total : Nat) (m : Int) : Prop :=
  ∃ v, Erlang.erlang.«*/2» share (.integer total) = .ok v ∧
    Erlang.erlang.«ceil/1» v = .ok (.integer m)

theorem ceil_unique {share : Term} {total : Nat} {m m' : Int} (one : Ceil share total m)
    (other : Ceil share total m') : m = m' := by
  obtain ⟨v, times, up⟩ := one
  obtain ⟨v', times', up'⟩ := other
  rw [times] at times'
  injection times' with same
  subst same
  rw [up] at up'
  injection up' with same
  injection same

/-- The product, as the float that is nearest to it. -/
theorem float_ceil {share : FiniteFloat} {total : Nat} (low : 0 ≤ share.toRat)
    (high : share.toRat ≤ 1) (some : 1 ≤ total) (small : total ≤ 72057594037927935) :
    ∃ t product : FiniteFloat, FiniteFloat.ofInt total = .some t ∧ 0 < t.toRat ∧
      FiniteFloat.Nearest (share.toRat * t.toRat) product ∧
      Ceil (.float share) total product.toRat.ceil := by
  obtain ⟨t, converted, positive, value, under⟩ := total_float some small
  have size : share.magnitude ≤ 1 := by
    unfold FiniteFloat.toRat at low high
    split at low <;> rename_i sign <;> simp only [sign, ite_true] at high <;> grind
  have nonneg : 0 ≤ t.magnitude := by rw [← value]; exact Rat.le_of_lt positive
  have room := power_room (a := 970) (b := 1024) (c := 58) (by decide) (by decide)
  have finite : (share.mul t).isSome := by
    refine FiniteFloat.mul_isSome_of_lt share t ?_
    have : share.magnitude * t.magnitude ≤ 1 * t.magnitude :=
      Rat.mul_le_mul_of_nonneg_right size nonneg
    have more : (2 : Rat) ^ 57 < 2 ^ 58 := by
      rw [Rat.pow_succ]; have : (0 : Rat) < 2 ^ 57 := Rat.pow_pos (by decide)
      grind
    generalize (2 : Rat) ^ 1024 - 2 ^ 970 = top at *
    generalize share.magnitude * t.magnitude = product at *
    grind
  obtain ⟨product, multiplied⟩ := Option.isSome_iff_exists.mp finite
  refine ⟨t, product, converted, positive, FiniteFloat.mul_nearest multiplied, .float product, ?_,
    rfl⟩
  exact then_some share.mul converted multiplied _ _

theorem share_ceil {share : Term} {total : Nat} (is : Share share) (some : 1 ≤ total)
    (small : total ≤ 72057594037927935) : ∃ m, Ceil share total m := by
  rcases is.number with ⟨n, rfl⟩ | ⟨f, rfl⟩
  · exact ⟨n * total, _, rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, up⟩ := float_ceil is.low is.high some small
    exact ⟨_, up⟩

theorem ceil_mono {x y : Rat} (le : x ≤ y) : x.ceil ≤ y.ceil :=
  Rat.ceil_le_iff.mpr (Rat.le_trans le Rat.le_ceil)

/-- A higher share has no lower place, except that the whole may be rounded. -/
theorem share_mono {p q : Term} {total : Nat} {m n : Int} (isP : Share p) (isQ : Share q)
    (less : num p < num q) (whole : num q ≠ 1) (some : 1 ≤ total)
    (small : total ≤ 72057594037927935) (first : Ceil p total m) (second : Ceil q total n) :
    m ≤ n ∨ m ≤ 0 := by
  have integers : ∀ {t : Term} {k : Int}, t = .integer k → 0 ≤ num t → num t < 1 → k = 0 := by
    intro t k same low high
    subst same
    simp only [num] at low high
    have : (0 : Int) ≤ k := by exact_mod_cast low
    have : k < 1 := by exact_mod_cast high
    omega
  have lowP := isP.low
  have lowQ := isQ.low
  have highQ := isQ.high
  rcases isP.number with ⟨k, rfl⟩ | ⟨f, rfl⟩
  · have : k = 0 := integers rfl isP.low (by grind)
    subst this
    obtain ⟨v, times, up⟩ := first
    simp at times
    subst times
    injection up with same
    injection same with same
    exact .inr (by omega)
  · rcases isQ.number with ⟨k, rfl⟩ | ⟨g, rfl⟩
    · have : k = 0 := integers rfl isQ.low (by grind)
      subst this
      simp only [num] at less lowP
      have : ((0 : Int) : Rat) = 0 := rfl
      grind
    · obtain ⟨t, a, converted, positive, nearA, upA⟩ :=
        float_ceil isP.low isP.high some small
      obtain ⟨t', b, converted', _, nearB, upB⟩ := float_ceil isQ.low isQ.high some small
      rw [converted] at converted'
      injection converted' with same
      subst same
      rw [ceil_unique first upA, ceil_unique second upB]
      refine .inl (ceil_mono (nearest_mono ?_ nearA nearB))
      exact Rat.mul_lt_mul_of_pos_right less positive

end KLLProof
