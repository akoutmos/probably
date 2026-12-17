module

public import CompareLemmas
public import Elixir.Probably.MinHashLawsTest

@[expose] public section

namespace Elixir.Probably.MinHashLawsTest
open Lynx BlocksProof ItemsProof MinHashProof

/-! The simple sketch that the laws compare with. -/

/-- The highest value among the items of a slot. -/
noncomputable def highestOf (a slot : Nat) : List Term → Nat
  | [] => 0
  | item :: items =>
    if slotOf a (hashOf item) = slot then max (highestOf a slot items) (valueOf a (hashOf item))
    else highestOf a slot items

theorem highest_returns {a : Nat} (some : 1 ≤ a) (slot : Nat) (items : List Term) :
    «highest/3» (.integer ((a * 16 : Nat) : Int)) (.integer slot) (Term.list items) =
      .ok (.integer ((highestOf a slot items : Nat) : Int)) := by
  induction items with
  | nil => rw [«highest/3».eq_def]; simp [highestOf]
  | cons item items ih =>
    obtain ⟨hashed, _⟩ := (hash_returns item).choose_spec
    unfold highestOf hashOf
    generalize (hash_returns item).choose = h at *
    have picked := Erlang.erlang.«rem/2_nonneg» (h : Int) ((a * 16 : Nat) : Int) (by omega)
      (by omega)
    have divided := Erlang.erlang.«div/2_nonneg» (h : Int) ((a * 16 : Nat) : Int) (by omega)
      (by omega)
    rw [show (h : Int) % ((a * 16 : Nat) : Int) = ((slotOf a h : Nat) : Int) by
      unfold slotOf; rw [← Int.natCast_emod]] at picked
    have value : (h : Int) / ((a * 16 : Nat) : Int) + 1 = ((valueOf a h : Nat) : Int) := by
      unfold valueOf; rw [← Int.natCast_ediv]; rfl
    have here : (((slotOf a h : Nat) : Int) = slot) = (slotOf a h = slot) := by
      apply propext; omega
    have top : ∀ x y : Nat, max (x : Int) (y : Int) = ((max x y : Nat) : Int) := by
      intro x y; omega
    rw [«highest/3».eq_def]
    simp only [hashed, ok_bind, ih, picked, Erlang.erlang.«==/2_integers», here]
    by_cases mine : slotOf a h = slot
    · simp only [mine, ite_true, Term.true, divided, ok_bind, Erlang.erlang.«+/2_integers», value,
        Erlang.erlang.«max/2_integers», top]
    · simp only [mine, ite_false, Term.false]; rfl

theorem marks_at (a slot : Nat) (items : List Term) :
    listMarks a items (slot / 16) (slot % 16) = highestOf a slot items := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    have here : (slot / 16 = slotOf a (hashOf item) / 16 ∧
        slot % 16 = slotOf a (hashOf item) % 16) = (slotOf a (hashOf item) = slot) := by
      apply propext; omega
    simp only [listMarks, joinBits, ih, mark, highestOf, here]
    split <;> omega

theorem compare_returns {a : Nat} (some : 1 ≤ a) (xs ys : List Term) (left : Nat) :
    «compare/4» (.integer left) (.integer ((a * 16 : Nat) : Int)) (Term.list xs) (Term.list ys) =
      .ok (counts (total (fun s => same (highestOf a s xs) (highestOf a s ys)) left)
        (total (fun s => used (highestOf a s xs) (highestOf a s ys)) left)) := by
  induction left with
  | zero => rw [«compare/4».eq_def]; simp [total]
  | succ left ih =>
    have fewer : ((left + 1 : Nat) : Int) - 1 = (left : Int) := by omega
    have more : ∀ x : Nat, (x : Int) + 1 = ((x + 1 : Nat) : Int) := by intro x; omega
    have none : ∀ x : Nat, ((x : Int) = 0) = (x = 0) := by intro x; apply propext; omega
    have equal : ∀ x y : Nat, ((x : Int) = y) = (x = y) := by intro x y; apply propext; omega
    rw [«compare/4».eq_def, total, total]
    split
    · rename_i zero; injection zero; omega
    · simp only [Erlang.erlang.«-/2_integers», ok_bind, fewer, ih, highest_returns some,
        Erlang.erlang.«==/2_integers», none, equal, Erlang.erlang.«+/2_integers», more]
      generalize highestOf a left xs = x
      generalize highestOf a left ys = y
      by_cases zeroX : x = 0
      · by_cases zeroY : y = 0
        · simp [zeroX, zeroY, same, used]
        · have differ : ¬ 0 = y := fun z => zeroY z.symm
          subst zeroX
          simp only [same, used, zeroY, differ, and_false, ite_false]
          simp
      · by_cases both : x = y
        · subst both; simp [zeroX, same, used]
        · simp [zeroX, both, same, used]

/-- Counting over blocks and words is counting over slots. -/
theorem count_slots (c : Nat → Nat → Nat) (a : Nat) (xs ys : List Term) :
    count c (listMarks a xs) (listMarks a ys) 0 a =
      total (fun s => c (highestOf a s xs) (highestOf a s ys)) (a * 16) := by
  rw [total_rows]
  unfold count
  refine total_congr a fun i _ => total_congr 16 fun j small => ?_
  have left := marks_at a (i * 16 + j) xs
  have right := marks_at a (i * 16 + j) ys
  rw [show (i * 16 + j) / 16 = i by omega, show (i * 16 + j) % 16 = j by omega] at left right
  rw [Nat.zero_add, left, right]

theorem round_up_returns {m a : Nat} (rounded : (m + 15) / 16 = a) :
    «round_up/1» (.integer m) = .ok (.integer ((a * 16 : Nat) : Int)) := by
  have quotient : ((m : Int) + 15).tdiv 16 = a := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have slots : (a : Int) * 16 = ((a * 16 : Nat) : Int) := by omega
  unfold «round_up/1»
  simp [-Int.natCast_mul, quotient, slots]

/-- `similarity/2` and the simple sketch give the same float. -/
theorem simple_returns {m a : Nat} (size : Size a) (rounded : (m + 15) / 16 = a)
    (xs ys : List Term) {q : Term.FiniteFloat}
    (is : Share (count same (listMarks a xs) (listMarks a ys) 0 a)
      (count used (listMarks a xs) (listMarks a ys) 0 a) q) :
    «simple_similarity/3» (.integer m) (Term.list xs) (Term.list ys) = .ok (.float q) := by
  have compared := compare_returns size.some xs ys (a * 16)
  rw [← count_slots, ← count_slots] at compared
  generalize count same (listMarks a xs) (listMarks a ys) 0 a = s at *
  generalize count used (listMarks a xs) (listMarks a ys) 0 a = u at *
  unfold «simple_similarity/3»
  simp only [round_up_returns rounded, ok_bind, compared]
  unfold Share at is
  by_cases all : s = u
  · subst all; simp at is; subst is; simp
  · have differ : ¬ (u : Int) = s := by omega
    simp only [all, ite_false] at is
    simp [differ, is]

/-! Sets with the same items. -/

theorem has_member {item : Term} (canonical : item.Canonical) (items : List Term) :
    (Term.list items).Canonical →
    Elixir.Probably.LawHelpers.«has?/2» (Term.list items) item = .ok Term.true → item ∈ items := by
  induction items with
  | nil => intro _ has; rw [Elixir.Probably.LawHelpers.«has?/2».eq_def] at has; simp at has
  | cons other items ih =>
    intro all has
    cases all with
    | cons _ _ first rest =>
      by_cases equal : Term.compareExact (Term.fuel item other) item other = .eq
      · rw [Term.eq_of_canonical canonical first equal]; exact List.mem_cons_self
      · rw [Elixir.Probably.LawHelpers.«has?/2».eq_def] at has
        simp [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide, equal] at has
        exact List.mem_cons_of_mem _ (ih rest (by simpa using has))

theorem subset_member {ys : List Term} (canonicalY : (Term.list ys).Canonical) (xs : List Term) :
    (Term.list xs).Canonical →
    Elixir.Probably.LawHelpers.«subset?/2» (Term.list xs) (Term.list ys) = .ok Term.true →
    ∀ x ∈ xs, x ∈ ys := by
  induction xs with
  | nil => intro _ _ x mem; cases mem
  | cons head xs ih =>
    intro all subset
    cases all with
    | cons _ _ first rest =>
      rw [Elixir.Probably.LawHelpers.«subset?/2».eq_def] at subset
      obtain ⟨has, others⟩ := (Except.andAlso_eq_true _ _ _).mp subset
      intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact has_member first ys canonicalY has
      · exact ih rest others x mem

theorem mark_under (a : Nat) {item : Term} {items : List Term} (mem : item ∈ items) (i j : Nat) :
    mark a (hashOf item) i j ≤ listMarks a items i j := by
  induction items with
  | nil => cases mem
  | cons other items ih =>
    simp only [listMarks, joinBits]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

theorem marks_under (a : Nat) {xs ys : List Term} (part : ∀ x ∈ xs, x ∈ ys) (i j : Nat) :
    listMarks a xs i j ≤ listMarks a ys i j := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons item xs ih =>
    simp only [listMarks, joinBits]
    exact Nat.max_le.mpr ⟨mark_under a (part item List.mem_cons_self) i j,
      ih fun x mem => part x (List.mem_cons_of_mem _ mem)⟩

theorem marks_same (a : Nat) {xs ys : List Term} (left : ∀ x ∈ xs, x ∈ ys)
    (right : ∀ y ∈ ys, y ∈ xs) : listMarks a xs = listMarks a ys := by
  funext i j
  exact Nat.le_antisymm (marks_under a left i j) (marks_under a right i j)

end Elixir.Probably.MinHashLawsTest
