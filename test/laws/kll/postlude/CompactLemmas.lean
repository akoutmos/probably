module

public import CapacityLemmas
public import Lynx.Modules.Erlang.lists

@[expose] public section

namespace KLLProof
open Lynx Elixir.Probably.KLL

/-! Compacting levels until there is room. -/

/-! Compacting a level. -/

theorem halve_returns (side : Nat) (which : side = 0 ∨ side = 1) : ∀ (n : Nat)
    (items : List Term), items.length = 2 * n →
      «halve/2» (Term.list items) (.integer side) = .ok (Term.list (halve items side)) := by
  intro n
  induction n with
  | zero =>
    intro items none
    rw [none_left none, «halve/2».eq_def]
    rcases which with rfl | rfl <;> rfl
  | succ n ih =>
    intro items even
    match items, even with
    | a :: b :: items, even =>
      simp only [List.length_cons] at even
      have rest := ih items (by omega)
      rw [show Term.list (a :: b :: items) = .cons a (.cons b (Term.list items)) from rfl,
        «halve/2».eq_def]
      rcases which with rfl | rfl
      · have rest' : «halve/2» (Term.list items) (.integer 0) = _ := rest
        simp only [Int.cast_ofNat_Int]
        simp [rest', halve, Term.list]
      · have rest' : «halve/2» (Term.list items) (.integer 1) = _ := rest
        simp [rest', halve, Term.list]

theorem above_returns (items : List Term) (ls : Levels) :
    «above/2» (Term.list items) (enc ls) = .ok (enc (above items ls)) := by
  cases ls with
  | nil => rw [«above/2».eq_def]; rfl
  | cons l ls =>
    rw [enc_cons, «above/2».eq_def]
    simp only [Erlang.erlang.«++/2_lists», ok_bind]
    rfl

/-- The items that are halved, and the one that is left when their number is odd. -/
theorem even_returns (items : List Term) : ∃ left pairs : List Term, ∃ n : Nat,
    left ++ pairs = items ∧ pairs.length = 2 * n ∧ left.length ≤ 1 ∧
      «even/2» (Term.list items) (.integer (items.length % 2 : Nat)) =
        .ok (.tuple #[Term.list left, Term.list pairs]) := by
  rcases Nat.mod_two_eq_zero_or_one items.length with even | odd
  · refine ⟨[], items, items.length / 2, rfl, by omega, by simp, ?_⟩
    rw [even, «even/2».eq_def]
    cases items <;> rfl
  · cases items with
    | nil => simp at odd
    | cons item items =>
      simp only [List.length_cons] at odd
      refine ⟨[item], items, items.length / 2, rfl, by omega, by simp, ?_⟩
      simp only [List.length_cons, odd]
      rw [«even/2».eq_def]; rfl

theorem enc_list (ls : Levels) : enc ls = Term.list (ls.map Term.list) := rfl

/-- When items do not fit, there is a level to compact. -/
theorem compact_returns (total least : Nat) (small : 2 ≤ least) : ∀ (ls : Levels) (cs : List Nat)
    (w t : Nat), cs.length = ls.length → (∀ c ∈ cs, least ≤ c) → ls ≠ [] → cs.sum ≤ held ls →
      least % 2 = 0 → Topped ls → ∃ (ls' : Levels) (side off : Nat), (side = 0 ∨ side = 1) ∧
        «compact/4» (enc ls) (numbers cs) (.integer w) (.integer total) =
          .ok (.tuple #[enc ls', .integer side, .integer off]) ∧
        Step w t least ls ls' side off := by
  intro ls
  induction ls with
  | nil => intro _ _ _ _ _ none; exact absurd rfl none
  | cons l ls ih =>
    intro cs w t lengths all _ full even topped
    cases cs with
    | nil => simp at lengths
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
      simp only [List.sum_cons, held] at full
      have enough := all c List.mem_cons_self
      rw [enc_cons, show numbers (c :: cs) = .cons (.integer c) (numbers cs) from rfl,
        «compact/4».eq_def]
      simp only [length_returns, ok_bind, Erlang.erlang.«</2_integers»]
      by_cases fits : l.length < c
      · -- This one is not full, so it is one further up.
        have some : ls ≠ [] := by rintro rfl; simp [held] at full; omega
        have topped' : Topped ls := by
          cases ls with
          | nil => exact absurd rfl some
          | cons k ls => exact topped
        have twice : (2 : Int) * w = ((2 * w : Nat) : Int) := by omega
        obtain ⟨ls', side, off, which, returned, step⟩ := ih cs (2 * w) (t + 1) lengths
          (fun d mem => all d (List.mem_cons_of_mem _ mem)) some (by omega) even topped'
        refine ⟨l :: ls', side, off, which, ?_, step_up step⟩
        have fits' : (l.length : Int) < c := by omega
        simp only [fits', ite_true, Erlang.erlang.«*/2_integers», twice, ok_bind, returned]
        rfl
      · have fits' : ¬ (l.length : Int) < c := by omega
        have odd := Erlang.erlang.«rem/2_nonneg» (l.length : Int) 2 (by omega) (by decide)
        have sorted : Erlang.lists.«sort/1» (Term.list l) = .ok (Term.list (Term.sort l)) := by
          simp [Erlang.lists.«sort/1»]
        have perm := Term.sort_perm l
        have order := Term.ascending_sort l
        obtain ⟨left, pairs, n, whole, twice, one, returned⟩ := even_returns (Term.sort l)
        rw [perm.length_eq] at returned
        rw [← whole] at perm order
        have length := perm.length_eq
        rw [List.length_append] at length
        obtain ⟨side, hashed, which⟩ := Erlang.erlang.phash2_range_bounded
          (.tuple #[.integer total, .integer w, Term.list pairs]) 2 (by decide) (by decide)
        have which' : side = 0 ∨ side = 1 := by omega
        have hashed' : Erlang.erlang.«phash2/2»
          (.tuple #[.integer total, .integer w, Term.list pairs]) (.integer 2) =
            .ok (.integer side) := hashed
        refine ⟨left :: above (halve pairs side) ls, side, w, which', ?_,
          step_here perm (List.pairwise_append.mp order).2.1 twice (by omega) (by omega) topped⟩
        have mod : (l.length : Int) % 2 = ((l.length % 2 : Nat) : Int) := by omega
        simp only [fits', ite_false, sorted, ok_bind, odd, mod, returned, hashed',
          halve_returns side which' n pairs twice, above_returns]
        rfl

/-! Until there is room. -/

/-- What a sketch says about ranks after it is compacted: each is off by as much as before, and
what was added to the error. -/
structure Follows (over under : Nat) (ls : Levels) (over' under' : Nat) (ls' : Levels) : Prop where
  rise : ∀ p, Down p → count p 1 ls' + over ≤ count p 1 ls + over'
  fall : ∀ p, Down p → count p 1 ls + under ≤ count p 1 ls' + under'
  within : ∀ p, Within p ls → Within p ls'

theorem fit_returns {size total : Nat} {low high : Term} (some : 64 ≤ size) (most : size ≤ 65535)
    (positive : 1 ≤ total) (small : total ≤ 72057594037927935) (lowest : IsItem low)
    (highest : IsItem high) : ∀ (n : Nat) (over under : Nat) (ls : Levels), held ls ≤ n →
      Topped ls → Within (Between low high) ls → weight 1 ls = total →
      (over + under) * least size ≤ moved 1 0 ls →
      ∃ (over' under' : Nat) (ls' : Levels),
        «fit/7» (.integer size) (.integer total) low high (.integer over) (.integer under)
          (enc ls) = .ok (sketch size total low high over' under' ls') ∧
        Full size total low high over' under' ls' ∧ Follows over under ls over' under' ls' := by
  have bounds := least_bounds some
  intro n
  induction n with
  | zero =>
    intro over under ls none topped within weighed _
    have : ∀ (ls : Levels) (w : Nat), held ls = 0 → weight w ls = 0 := by
      intro ls
      induction ls with
      | nil => intro _ _; rfl
      | cons l ls ih =>
        intro w zero
        simp only [held] at zero
        simp [weight, show l.length = 0 by omega, ih (2 * w) (by omega)]
    have := this ls 1 (by omega)
    omega
  | succ n ih =>
    intro over under ls few topped within weighed share
    have summed := sum_returns (capacities size ls)
    rw [«fit/7».eq_def]
    simp only [capacities_returns, summed, held_returns, ok_bind, Erlang.erlang.«-/2_integers»]
    by_cases room : held ls < limit size ls
    · have room' : (0 : Int) < ((capacities size ls).sum : Nat) - (held ls : Nat) := by
        unfold limit at room; omega
      refine ⟨over, under, ls, ?_, ⟨some, most, positive, small, lowest, highest, topped, within,
        weighed, share, room⟩, fun _ _ => Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ all => all⟩
      simp only [Erlang.erlang.«>/2_integers», room', ite_true, Except.guard_ok, Term.true]
      rfl
    · have room' : ¬ (0 : Int) < ((capacities size ls).sum : Nat) - (held ls : Nat) := by
        unfold limit at room; omega
      have filled : ls ≠ [] := by rintro rfl; cases topped
      obtain ⟨ls', side, off, which, returned, step⟩ := compact_returns total (least size)
        bounds.1 ls (capacities size ls) 1 0 (capacities_length size ls)
        (capacities_least some ls) filled (by unfold limit at room; omega)
        (by unfold least; omega) topped
      have fewer := step.fewer
      have more := step.more
      simp only [Erlang.erlang.«>/2_integers», room', ite_false, Except.guard_ok, Term.false]
      simp only [Int.cast_ofNat_Int] at returned
      rcases which with rfl | rfl
      · obtain ⟨over', under', ls'', rest, full, follows⟩ := ih (over + off) under ls' (by omega)
          step.topped (step.within _ within) (step.same.trans weighed) (by
            rw [show over + off + under = (over + under) + off by omega, Nat.add_mul]; omega)
        refine ⟨over', under', ls'', ?_, full, fun p down => ?_, fun p down => ?_,
          fun p all => follows.within p (step.within p all)⟩
        · simp only [Int.natCast_add] at rest
          simp [returned, rest]
        · have := step.rise p down; have := follows.rise p down
          simp only [ite_true] at *; omega
        · have := step.fall p down; have := follows.fall p down
          simp only [ite_true] at *; omega
      · obtain ⟨over', under', ls'', rest, full, follows⟩ := ih over (under + off) ls' (by omega)
          step.topped (step.within _ within) (step.same.trans weighed) (by
            rw [show over + (under + off) = (over + under) + off by omega, Nat.add_mul]; omega)
        refine ⟨over', under', ls'', ?_, full, fun p down => ?_, fun p down => ?_,
          fun p all => follows.within p (step.within p all)⟩
        · simp only [Int.natCast_add] at rest
          simp [returned, rest]
        · have := step.rise p down; have := follows.rise p down
          simp only [Nat.one_ne_zero, ite_false] at *; omega
        · have := step.fall p down; have := follows.fall p down
          simp only [Nat.one_ne_zero, ite_false] at *; omega

end KLLProof
