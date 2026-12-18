module

public import CompactLemmas
public import ShareLemmas

@[expose] public section

namespace KLLProof
open Lynx Elixir.Probably.KLL

/-! What the functions of `Probably.KLL` return. -/

/-! The lowest and the highest. -/

def lowerOf (low x : Term) : Term := if LE low x then low else x
def higherOf (high x : Term) : Term := if LE x high then high else x

theorem item_not_nil {t : Term} (is : IsItem t) : t ≠ .atom "nil" := by
  rcases is with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> exact nofun

theorem lower_returns {low x : Term} (isLow : IsItem low) (isX : IsItem x) :
    «lower/2» low x = .ok (lowerOf low x) := by
  unfold «lower/2» lowerOf
  split
  · exact absurd rfl (item_not_nil isLow)
  · exact absurd rfl (item_not_nil isX)
  · show Except.guard (Erlang.erlang.«</2» x low) (fun _ => pure x) (fun _ => pure low) = _
    rw [lt_returns]; by_cases le : LE low x <;> simp [le]

theorem higher_returns {high x : Term} (isHigh : IsItem high) (isX : IsItem x) :
    «higher/2» high x = .ok (higherOf high x) := by
  unfold «higher/2» higherOf
  split
  · exact absurd rfl (item_not_nil isHigh)
  · exact absurd rfl (item_not_nil isX)
  · show Except.guard (Erlang.erlang.«>/2» x high) (fun _ => pure x) (fun _ => pure high) = _
    rw [gt_returns]; by_cases le : LE x high <;> simp [le]

theorem lowerOf_spec {low x : Term} (isLow : IsItem low) (isX : IsItem x) :
    IsItem (lowerOf low x) ∧ LE (lowerOf low x) low ∧ LE (lowerOf low x) x ∧
      (lowerOf low x = low ∨ lowerOf low x = x) := by
  unfold lowerOf
  split
  · rename_i le; exact ⟨isLow, le_refl _, le, .inl rfl⟩
  · rename_i no; exact ⟨isX, not_le no, le_refl _, .inr rfl⟩

theorem higherOf_spec {high x : Term} (isHigh : IsItem high) (isX : IsItem x) :
    IsItem (higherOf high x) ∧ LE high (higherOf high x) ∧ LE x (higherOf high x) ∧
      (higherOf high x = high ∨ higherOf high x = x) := by
  unfold higherOf
  split
  · rename_i le; exact ⟨isHigh, le_refl _, le, .inl rfl⟩
  · rename_i no; exact ⟨isX, not_le no, le_refl _, .inr rfl⟩

theorem Within.widen {low high low' high' : Term} {ls : Levels} (within : Within (Between low high) ls)
    (down : LE low' low) (up : LE high high') : Within (Between low' high') ls :=
  fun l mem x inside =>
    have good := within l mem x inside
    ⟨good.1, le_trans down good.2.1, le_trans good.2.2 up⟩

/-! Adding. -/

theorem add_up_returns {a b : Nat} (small : a + b ≤ 72057594037927935) :
    «add_up/2» (.integer a) (.integer b) = .ok (.integer (a + b : Nat)) := by
  have small' : (a : Int) + b ≤ 72057594037927935 := by omega
  unfold «add_up/2»
  simp [small']

/-- The levels with one more item in the first. -/
def push (x : Term) : Levels → Levels
  | [] => [[x]]
  | l :: ls => (x :: l) :: ls

theorem push_count (p : Term → Bool) (x : Term) (ls : Levels) :
    count p 1 (push x ls) = (if p x then 1 else 0) + count p 1 ls := by
  cases ls with
  | nil => simp [push, count, List.countP_cons]
  | cons l ls => simp [push, count, List.countP_cons]; split <;> omega

theorem push_weight (x : Term) (ls : Levels) : weight 1 (push x ls) = 1 + weight 1 ls := by
  cases ls <;> simp [push, weight]; omega

theorem push_held (x : Term) (ls : Levels) : held (push x ls) = 1 + held ls := by
  cases ls <;> simp [push, held]; omega

theorem push_moved (x : Term) (ls : Levels) : moved 1 0 (push x ls) = moved 1 0 ls := by
  cases ls <;> simp [push, moved]

theorem push_limit (size : Nat) (x : Term) (ls : Levels) (some : ls ≠ []) :
    limit size (push x ls) = limit size ls := by
  cases ls with
  | nil => exact absurd rfl some
  | cons l ls => rfl

theorem push_topped (x : Term) {ls : Levels} (topped : Topped ls ∨ ls = [[]]) :
    Topped (push x ls) := by
  match ls, topped with
  | [l], _ => simp [push, Topped]
  | l :: k :: ls, .inl topped => exact topped

theorem push_within {p : Term → Prop} {x : Term} {ls : Levels} (here : p x) (all : Within p ls) :
    Within p (push x ls) := by
  cases ls with
  | nil =>
    intro l mem y inside
    rw [push, List.mem_singleton] at mem; subst mem
    rw [List.mem_singleton] at inside; subst inside; exact here
  | cons l ls =>
    intro k mem y inside
    rcases List.mem_cons.mp mem with rfl | mem
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact here
      · exact all l List.mem_cons_self y inside
    · exact all k (List.mem_cons_of_mem _ mem) y inside

/-- The bounds after one more item. -/
structure Bounds (low high x low' high' : Term) : Prop where
  below : LE low' x
  above : LE x high'
  low : (low = .atom "nil" ∧ low' = x) ∨ (LE low' low ∧ (low' = low ∨ low' = x))
  high : (high = .atom "nil" ∧ high' = x) ∨ (LE high high' ∧ (high' = high ∨ high' = x))

theorem add_returns {size total over under : Nat} {low high x : Term} {ls : Levels}
    (good : Good size total low high over under ls) (is : IsItem x)
    (small : total + 1 ≤ 72057594037927935) :
    ∃ (low' high' : Term) (over' under' : Nat) (ls' : Levels),
      «add/2» (sketch size total low high over under ls) x =
        .ok (sketch size (total + 1) low' high' over' under' ls') ∧
      Full size (total + 1) low' high' over' under' ls' ∧
      Follows over under (push x ls) over' under' ls' ∧ Bounds low high x low' high' := by
  have passed := guard_of_item is
  have total' := add_up_returns (a := total) (b := 1) small
  simp only [Int.cast_ofNat_Int] at total'
  -- Everything that is known before it is decided whether to compact.
  obtain ⟨low', high', some, most, lowest, highest, isLow, isHigh, bounds, filled, topped, within,
      weighed, share, room⟩ : ∃ low' high' : Term, 64 ≤ size ∧ size ≤ 65535 ∧
        «lower/2» low x = .ok low' ∧ «higher/2» high x = .ok high' ∧ IsItem low' ∧ IsItem high' ∧
        Bounds low high x low' high' ∧ ls ≠ [] ∧ Topped (push x ls) ∧
        Within (Between low' high') (push x ls) ∧ weight 1 (push x ls) = total + 1 ∧
        (over + under) * least size ≤ moved 1 0 (push x ls) ∧ held ls < limit size ls := by
    cases good with
    | empty some most =>
      refine ⟨x, x, some, most, rfl, rfl, is, is, ⟨le_refl _, le_refl _, .inl ⟨rfl, rfl⟩,
        .inl ⟨rfl, rfl⟩⟩, by simp, by simp [push, Topped], ?_, by simp [push, weight], by simp, ?_⟩
      · exact push_within ⟨is, le_refl _, le_refl _⟩ (by intro l mem; simp at mem; subst mem; simp)
      · simp [limit, capacities, shrink, held]; omega
    | full full =>
      have lowSpec := lowerOf_spec full.lowest is
      have highSpec := higherOf_spec full.highest is
      refine ⟨_, _, full.some, full.most, lower_returns full.lowest is,
        higher_returns full.highest is, lowSpec.1, highSpec.1, ⟨lowSpec.2.2.1, highSpec.2.2.1,
        .inr ⟨lowSpec.2.1, lowSpec.2.2.2⟩, .inr ⟨highSpec.2.1, highSpec.2.2.2⟩⟩, ?_,
        push_topped x (.inl full.topped),
        push_within ⟨is, lowSpec.2.2.1, highSpec.2.2.1⟩
          (full.within.widen lowSpec.2.1 highSpec.2.1), ?_, ?_, full.room⟩
      · rintro rfl; exact full.topped
      · rw [push_weight, full.weight]; omega
      · rw [push_moved]; exact full.share
  have some' : (64 : Int) ≤ size := by omega
  have most' : (size : Int) ≤ 65535 := by omega
  by_cases more : 1 < limit size ls - held ls
  · -- There is room, so the item is all that changes.
    have left : (limit size ls : Int) - held ls - 1 =
        (limit size (push x ls) : Int) - held (push x ls) := by
      rw [push_limit size x ls filled, push_held]; omega
    have more' : (1 : Int) < (limit size ls : Int) - held ls := by omega
    refine ⟨low', high', over, under, push x ls, ?_, ⟨some, most, by omega, small, isLow, isHigh,
      topped, within, weighed, share, by rw [push_limit size x ls filled, push_held]; omega⟩,
      ⟨fun _ _ => Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ all => all⟩, bounds⟩
    have made : sketch size (total + 1) low' high' over under (push x ls) =
        struct (.integer size) (.integer (total + 1 : Nat)) low' high' (.integer over)
          (.integer under) (.integer (limit size ls - held ls - 1)) (enc (push x ls)) := by
      rw [left]
    rw [made]
    cases ls with
    | nil => exact absurd rfl filled
    | cons l ls =>
      unfold «add/2»
      simp only [Term.getMapKeys, enc_cons, push]
      rcases is with ⟨f, rfl⟩ | ⟨n, rfl, low'', high''⟩
      · simp [-Int.natCast_add, some', most', total', lowest, highest, more']
      · simp [-Int.natCast_add, some', most', low'', high'', total', lowest, highest, more']
  · obtain ⟨over', under', ls', returned, full, follows⟩ := fit_returns some most
      (show 1 ≤ total + 1 by omega) small isLow isHigh (held (push x ls)) over under (push x ls)
      (Nat.le_refl _) topped within weighed share
    refine ⟨low', high', over', under', ls', ?_, full, follows, bounds⟩
    have more' : ¬ (1 : Int) < (limit size ls : Int) - held ls := by omega
    cases ls with
    | nil => exact absurd rfl filled
    | cons l ls =>
      rw [push, enc_cons] at returned
      have returned' : «fit/7» (.integer size) (.integer (total + 1 : Nat)) low' high'
          (.integer over) (.integer under) (.cons (.cons x (Term.list l)) (enc ls)) = _ := returned
      unfold «add/2»
      simp only [Term.getMapKeys, enc_cons]
      rcases is with ⟨f, rfl⟩ | ⟨n, rfl, low'', high''⟩
      · simp [-Int.natCast_add, some', most', total', lowest, highest, more', returned']
      · simp [-Int.natCast_add, some', most', low'', high'', total', lowest, highest, more',
          returned']

/-! Merging. -/

theorem join_returns : ∀ ls ks : Levels,
    «join/2» (enc ls) (enc ks) = .ok (enc (join ls ks)) := by
  intro ls
  induction ls with
  | nil => intro ks; rw [«join/2».eq_def]; cases ks <;> rfl
  | cons l ls ih =>
    intro ks
    cases ks with
    | nil => rw [«join/2».eq_def]; rfl
    | cons k ks =>
      rw [enc_cons, enc_cons, «join/2».eq_def]
      simp only [Erlang.erlang.«++/2_lists», ok_bind, ih]
      rfl

theorem merge_step {size t t' o u o' u' : Nat} {low high low' high' : Term} {r r' : Int}
    {ls ks : Levels} (some : 64 ≤ size) (most : size ≤ 65535)
    (small : t + t' ≤ 72057594037927935) {newLow newHigh : Term}
    (lowest : «lower/2» low low' = .ok newLow) (highest : «higher/2» high high' = .ok newHigh) :
    «merge/2»
        (struct (.integer size) (.integer t) low high (.integer o) (.integer u) (.integer r)
          (enc ls))
        (struct (.integer size) (.integer t') low' high' (.integer o') (.integer u') (.integer r')
          (enc ks)) =
      «fit/7» (.integer size) (.integer (t + t' : Nat)) newLow newHigh (.integer (o + o' : Nat))
        (.integer (u + u' : Nat)) (enc (join ls ks)) := by
  have some' : (64 : Int) ≤ size := by omega
  have most' : (size : Int) ≤ 65535 := by omega
  unfold «merge/2»
  simp only [Term.getMapKeys]
  simp [some', most', add_up_returns small, lowest, highest, join_returns,
    Erlang.erlang.«and/2»]

/-- What the bounds of a merged sketch are: those of both. -/
theorem merge_returns {size t t' o u o' u' : Nat} {low high low' high' : Term} {ls ks : Levels}
    (full : Full size t low high o u ls) (full' : Full size t' low' high' o' u' ks)
    (small : t + t' ≤ 72057594037927935) :
    ∃ (over under : Nat) (ms : Levels),
      «merge/2» (sketch size t low high o u ls) (sketch size t' low' high' o' u' ks) =
        .ok (sketch size (t + t') (lowerOf low low') (higherOf high high') over under ms) ∧
      Full size (t + t') (lowerOf low low') (higherOf high high') over under ms ∧
      Follows (o + o') (u + u') (join ls ks) over under ms := by
  have lowSpec := lowerOf_spec full.lowest full'.lowest
  have highSpec := higherOf_spec full.highest full'.highest
  obtain ⟨over, under, ms, returned, good, follows⟩ := fit_returns full.some full.most
    (show 1 ≤ t + t' by have := full.positive; omega) small lowSpec.1 highSpec.1
    (held (join ls ks)) (o + o') (u + u') (join ls ks) (Nat.le_refl _)
    (join_topped full.topped full'.topped)
    (join_within (full.within.widen lowSpec.2.1 highSpec.2.1)
      (full'.within.widen lowSpec.2.2.1 highSpec.2.2.1))
    (by rw [join_weight, full.weight, full'.weight])
    (by
      rw [join_moved, show o + o' + (u + u') = (o + u) + (o' + u') by omega, Nat.add_mul]
      exact Nat.add_le_add full.share full'.share)
  exact ⟨over, under, ms, (merge_step full.some full.most small
    (lower_returns full.lowest full'.lowest) (higher_returns full.highest full'.highest)).trans
      returned, good, follows⟩

theorem lower_nil (low : Term) : «lower/2» low (.atom "nil") = .ok low ∧
    «lower/2» (.atom "nil") low = .ok low := by
  constructor <;> unfold «lower/2» <;> split <;> first | rfl | simp_all

theorem higher_nil (high : Term) : «higher/2» high (.atom "nil") = .ok high ∧
    «higher/2» (.atom "nil") high = .ok high := by
  constructor <;> unfold «higher/2» <;> split <;> first | rfl | simp_all

/-- Levels that fit stay as they are. -/
theorem fit_fits {size total over under : Nat} {low high : Term} {ls : Levels}
    (room : held ls < limit size ls) :
    «fit/7» (.integer size) (.integer total) low high (.integer over) (.integer under) (enc ls) =
      .ok (sketch size total low high over under ls) := by
  have room' : (0 : Int) < ((capacities size ls).sum : Nat) - (held ls : Nat) := by
    unfold limit at room; omega
  rw [«fit/7».eq_def]
  simp only [capacities_returns, sum_returns, held_returns, ok_bind, Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«>/2_integers», room', ite_true, Except.guard_ok, Term.true]
  rfl

theorem new_returns {size : Nat} (some : 64 ≤ size) (most : size ≤ 65535) :
    «new/1» (.integer size) =
      .ok (sketch size 0 (.atom "nil") (.atom "nil") 0 0 [[]]) := by
  have some' : (64 : Int) ≤ size := by omega
  have most' : (size : Int) ≤ 65535 := by omega
  have room : (limit size [[]] : Int) - held [[]] = size := by
    simp [limit, capacities, shrink, held]
  rw [sketch, room]
  unfold «new/1»
  simp [some', most']
  rfl

/-- Merging with an empty sketch, on either side. -/
theorem merge_empty {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) :
    «merge/2» (sketch size total low high over under ls)
        (sketch size 0 (.atom "nil") (.atom "nil") 0 0 [[]]) =
      .ok (sketch size total low high over under ls) ∧
    «merge/2» (sketch size 0 (.atom "nil") (.atom "nil") 0 0 [[]])
        (sketch size total low high over under ls) =
      .ok (sketch size total low high over under ls) := by
  obtain ⟨some, most⟩ := good.some
  have small := good.small
  have joined := join_empty ls good.filled
  constructor
  · rw [merge_step some most small (lower_nil low).1 (higher_nil high).1, joined.1]
    exact fit_fits good.room
  · rw [merge_step some most (by omega) (lower_nil low).2 (higher_nil high).2, joined.2,
      Nat.zero_add, Nat.zero_add, Nat.zero_add]
    exact fit_fits good.room

/-! Ranks. -/

/-- Being at most a value, and being below it. -/
def upTo (v : Term) : Term → Bool := fun x => decide (LE x v)
def below (v : Term) : Term → Bool := fun x => decide (¬ LE v x)

theorem upTo_down (v : Term) : Down (upTo v) := by
  intro a b le here
  simp only [upTo, decide_eq_true_eq] at *
  exact le_trans le here

theorem below_down (v : Term) : Down (below v) := by
  intro a b le here
  simp only [below, decide_eq_true_eq] at *
  exact fun above => here (le_trans above le)

theorem below_returns (v : Term) (l : List Term) :
    «below/2» (Term.list l) v = .ok (.integer (l.countP (upTo v))) := by
  induction l with
  | nil => rw [«below/2».eq_def]; rfl
  | cons x l ih =>
    rw [show Term.list (x :: l) = .cons x (Term.list l) from rfl, «below/2».eq_def]
    simp only [le_returns]
    by_cases le : LE x v
    · simp only [le, ite_true, Except.guard_ok, Term.true, ih, ok_bind,
        Erlang.erlang.«+/2_integers», List.countP_cons, upTo, decide_true]
      congr 2; omega
    · simp only [le, ite_false, Except.guard_ok, Term.false, ih, List.countP_cons, upTo,
        decide_false]
      rfl

theorem count_returns (v : Term) (ls : Levels) : ∀ w : Nat,
    «count/3» (enc ls) v (.integer w) = .ok (.integer (count (upTo v) w ls)) := by
  induction ls with
  | nil => intro w; rw [«count/3».eq_def]; rfl
  | cons l ls ih =>
    intro w
    have twice : (2 : Int) * w = ((2 * w : Nat) : Int) := by omega
    rw [enc_cons, «count/3».eq_def]
    simp only [below_returns, ok_bind, Erlang.erlang.«*/2_integers», twice, ih,
      Erlang.erlang.«+/2_integers», count]
    congr 2

theorem at_most_returns {size total low high over under room v : Term} {ls : Levels}
    (number : Erlang.erlang.«is_number/1» v = .ok Term.true) :
    «at_most/2» (struct size total low high over under room (enc ls)) v =
      .ok (.integer (count (upTo v) 1 ls)) := by
  have counted := count_returns v ls 1
  simp only [Int.cast_ofNat_Int] at counted
  unfold «at_most/2»
  simp only [Term.getMapKeys]
  simp [number, counted]

theorem error_returns {size total low high room levels : Term} {over under : Nat} :
    «error/1» (struct size total low high (.integer over) (.integer under) room levels) =
      .ok (.integer (max over under : Nat)) := by
  unfold «error/1»
  simp only [Term.getMapKeys]
  simp
  omega

theorem total_returns {size total low high over under room levels : Term} :
    «total/1» (struct size total low high over under room levels) = .ok total := by
  unfold «total/1»
  simp [Term.getMapKeys]

end KLLProof
