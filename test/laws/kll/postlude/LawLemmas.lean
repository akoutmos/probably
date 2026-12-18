module

public import QuantileLemmas
public import Elixir.Probably.LawHelpers
public import Elixir.Probably.KLLLawsTest

@[expose] public section

namespace Elixir.Probably.KLLLawsTest
open Lynx KLLProof

/-! What the preconditions of the laws give. -/

theorem size_valid {size : Term} (valid : «size?/1» size = .ok Term.true) :
    ∃ n : Nat, size = .integer n ∧ 64 ≤ n ∧ n ≤ 65535 := by
  unfold «size?/1» at valid
  cases size <;> simp at valid
  rename_i n
  by_cases some : 64 ≤ n
  case neg => simp [some] at valid
  by_cases most : n ≤ 65535
  case neg => simp [some, most] at valid
  exact ⟨n.toNat, by rw [Int.toNat_of_nonneg (by omega)], by omega, by omega⟩

theorem natural {t : Term} (valid : «natural?/1» t = .ok Term.true) :
    ∃ n : Nat, t = .integer n := by
  unfold «natural?/1» at valid
  obtain ⟨whole, low⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  exact natural_of whole low

theorem share_valid {t : Term} (valid : «share?/1» t = .ok Term.true) : Share t := by
  unfold «share?/1» at valid
  simp only [Term.true, Except.andAlso_eq_true] at valid
  exact share_of valid.1.1 valid.1.2 valid.2

theorem item_valid {t : Term} (valid : «item?/1» t = .ok Term.true) : IsItem t := by
  unfold «item?/1» at valid
  split at valid
  · rename_i n
    by_cases low : -9223372036854775808 ≤ n
    case neg => simp [low] at valid
    by_cases high : n < 9223372036854775808
    case neg => simp [low, high] at valid
    exact .inr ⟨n, rfl, low, high⟩
  · cases t <;> first
      | exact .inl ⟨_, rfl⟩
      | simp [Erlang.erlang.«is_float/1»] at valid

theorem items_valid {xs : Term} (valid : «items?/1» xs = .ok Term.true) :
    ∃ items : List Term, xs = Term.list items ∧ ∀ item ∈ items, IsItem item := by
  induction xs using «items?/1».induct with
  | case1 head tail ih =>
    rw [«items?/1».eq_def] at valid
    obtain ⟨first, rest⟩ := (Except.andAlso_eq_true _ _ _).mp valid
    obtain ⟨items, rfl, all⟩ := ih rest
    refine ⟨head :: items, rfl, fun item mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact item_valid first
    · exact all item mem
  | case2 => exact ⟨[], rfl, fun _ mem => (by cases mem)⟩
  | case3 xs notCons notNil =>
    rw [«items?/1».eq_def] at valid
    split at valid <;> simp_all

theorem under_valid {t n : Nat} {limit : Int}
    (valid : (do
      let sum ← Erlang.erlang.«+/2» (.integer t) (.integer n)
      Erlang.erlang.«=</2» sum (.integer limit)) = .ok Term.true) : (t : Int) + n ≤ limit := by
  apply Classical.byContradiction
  intro over
  simp [over] at valid

theorem length_valid {items : List Term} (valid : (do
      let length ← Erlang.erlang.«length/1» (Term.list items)
      Erlang.erlang.«=</2» length (.integer 72057594037927935)) = .ok Term.true) :
    items.length ≤ 72057594037927935 := by
  apply Classical.byContradiction
  intro long
  simp [show ¬ (items.length : Int) ≤ 72057594037927935 by omega] at valid

theorem filled_valid {items : List Term}
    (valid : Erlang.erlang.«=/=/2» (Term.list items) .nil = .ok Term.true) : items ≠ [] := by
  rintro rfl
  simp [Term.list, Erlang.erlang.«=/=/2»] at valid

/-- Any valid sketch, as the laws write one. -/
theorem sketch_valid {size total bounds off room levels : Term}
    (valid : «sketch?/6» size total bounds off room levels = .ok Term.true) :
    ∃ (n t o u : Nat) (low high : Term) (ls : Levels), size = .integer n ∧ total = .integer t ∧
      bounds = .tuple #[low, high] ∧ off = .tuple #[.integer o, .integer u] ∧
      room = .integer (limit n ls - held ls) ∧ levels = enc ls ∧ Good n t low high o u ls := by
  unfold «sketch?/6» at valid
  split at valid
  · rename_i low high over under
    have valid' : Elixir.Probably.KLL.«valid?/1»
        (struct size total low high over under room levels) = .ok Term.true := valid
    obtain ⟨n, t, o, u, ls, rfl, rfl, rfl, rfl, rfl, rfl, good⟩ := good_of_valid valid'
    exact ⟨n, t, o, u, low, high, ls, rfl, rfl, rfl, rfl, rfl, rfl, good⟩
  · simp at valid

theorem sketch_eq (size total low high over under room levels : Term) :
    «sketch/6» size total (.tuple #[low, high]) (.tuple #[over, under]) room levels =
      .ok (struct size total low high over under room levels) := rfl

/-! Counting for real. -/

theorem at_most_returns (items : List Term) (v : Term) :
    «at_most/2» (Term.list items) v = .ok (.integer (items.countP (upTo v))) := by
  induction items with
  | nil => rw [«at_most/2».eq_def]; rfl
  | cons x l ih =>
    rw [show Term.list (x :: l) = .cons x (Term.list l) from rfl, «at_most/2».eq_def]
    simp only [le_returns]
    by_cases le : LE x v
    · simp only [le, ite_true, Term.true, ih, ok_bind, Erlang.erlang.«+/2_integers»,
        List.countP_cons, upTo, decide_true]
      congr 2; omega
    · simp only [le, ite_false, Term.false, ih, ok_bind, List.countP_cons, upTo, decide_false]
      rfl

theorem below_returns (items : List Term) (v : Term) :
    «below/2» (Term.list items) v = .ok (.integer (items.countP (below v))) := by
  induction items with
  | nil => rw [«below/2».eq_def]; rfl
  | cons x l ih =>
    rw [show Term.list (x :: l) = .cons x (Term.list l) from rfl, «below/2».eq_def]
    simp only [lt_returns]
    by_cases le : LE v x
    · simp only [le, ite_true, Term.false, ih, ok_bind, List.countP_cons, below, not_true,
        decide_false]
      rfl
    · simp only [le, ite_false, Term.true, ih, ok_bind, Erlang.erlang.«+/2_integers»,
        List.countP_cons, below, not_false_eq_true, decide_true]
      simp only [ite_true]
      congr 2; omega

theorem right_returns {size total low high room v : Term} {over under c : Nat} {ls : Levels}
    (number : Erlang.erlang.«is_number/1» v = .ok Term.true) :
    «right?/3» (struct size total low high (.integer over) (.integer under) room (enc ls)) v
        (.integer c) =
      .ok (if count (upTo v) 1 ls ≤ c + over ∧ c ≤ count (upTo v) 1 ls + under then Term.true
        else Term.false) := by
  have estimate := KLLProof.at_most_returns (size := size) (total := total) (low := low)
    (high := high) (over := .integer over) (under := .integer under) (room := room) (ls := ls)
    number
  unfold «right?/3»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_add, estimate]
  by_cases one : count (upTo v) 1 ls ≤ c + over <;>
    by_cases other : c ≤ count (upTo v) 1 ls + under <;>
    simp [one, other, show ((count (upTo v) 1 ls : Nat) : Int) ≤ c + over ↔
      count (upTo v) 1 ls ≤ c + over by omega, show (c : Int) ≤ count (upTo v) 1 ls + under ↔
      c ≤ count (upTo v) 1 ls + under by omega]

/-! Adding a list. -/

/-- What a sketch knows of the items that were added to it. -/
structure Holds (items : List Term) (low high : Term) (over under : Nat) (ls : Levels) :
    Prop where
  rise : ∀ p, Down p → count p 1 ls ≤ items.countP p + over
  fall : ∀ p, Down p → items.countP p ≤ count p 1 ls + under
  within : Within (· ∈ items) ls
  low : items ≠ [] → low ∈ items ∧ ∀ x ∈ items, LE low x
  high : items ≠ [] → high ∈ items ∧ ∀ x ∈ items, LE x high

theorem Holds.next {done : List Term} {size over under over' under' : Nat}
    {low high low' high' x : Term} {ls ls' : Levels}
    (good : Good size done.length low high over under ls)
    (full : Full size (done.length + 1) low' high' over' under' ls')
    (follows : Follows over under (push x ls) over' under' ls')
    (bounds : Bounds low high x low' high') (holds : Holds done low high over under ls) :
    Holds (x :: done) low' high' over' under' ls' := by
  refine ⟨fun p down => ?_, fun p down => ?_, ?_, fun _ => ?_, fun _ => ?_⟩
  · have step := follows.rise p down
    have before := holds.rise p down
    rw [push_count] at step
    rw [List.countP_cons]; omega
  · have step := follows.fall p down
    have before := holds.fall p down
    rw [push_count] at step
    rw [List.countP_cons]; omega
  · exact follows.within _ (push_within List.mem_cons_self fun l mem y inside =>
      List.mem_cons_of_mem _ (holds.within l mem y inside))
  · cases done with
    | nil =>
      have is : low' = x := by
        cases good with
        | empty =>
          rcases bounds.low with ⟨_, is⟩ | ⟨_, same | is⟩
          · exact is
          · exact absurd same (item_not_nil full.lowest)
          · exact is
        | full full' => have := full'.positive; simp at this
      subst is; exact ⟨by simp, by simp [le_refl]⟩
    | cons y done =>
      obtain ⟨inside, under⟩ := holds.low (by simp)
      have item : IsItem low := by
        cases good with
        | full full' => exact full'.lowest
      rcases bounds.low with ⟨none, _⟩ | ⟨down, which⟩
      · exact absurd none (item_not_nil item)
      refine ⟨?_, fun z mem => ?_⟩
      · rcases which with same | same
        · rw [same]; exact List.mem_cons_of_mem _ inside
        · rw [same]; exact List.mem_cons_self
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact bounds.below
        · exact le_trans down (under z mem)
  · cases done with
    | nil =>
      have is : high' = x := by
        cases good with
        | empty =>
          rcases bounds.high with ⟨_, is⟩ | ⟨_, same | is⟩
          · exact is
          · exact absurd same (item_not_nil full.highest)
          · exact is
        | full full' => have := full'.positive; simp at this
      subst is; exact ⟨by simp, by simp [le_refl]⟩
    | cons y done =>
      obtain ⟨inside, over⟩ := holds.high (by simp)
      have item : IsItem high := by
        cases good with
        | full full' => exact full'.highest
      rcases bounds.high with ⟨none, _⟩ | ⟨up, which⟩
      · exact absurd none (item_not_nil item)
      refine ⟨?_, fun z mem => ?_⟩
      · rcases which with same | same
        · rw [same]; exact List.mem_cons_of_mem _ inside
        · rw [same]; exact List.mem_cons_self
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact bounds.above
        · exact le_trans (over z mem) up

theorem add_all_returns {size : Nat} (items : List Term) : ∀ {over under : Nat}
    {low high : Term} {ls : Levels} {done : List Term},
    Good size done.length low high over under ls →
    done.length + items.length ≤ 72057594037927935 → (∀ x ∈ items, IsItem x) →
    Holds done low high over under ls →
      ∃ (low' high' : Term) (over' under' : Nat) (ls' : Levels),
        Elixir.Probably.KLL.«add_all/2» (sketch size done.length low high over under ls)
          (Term.list items) =
            .ok (sketch size (items.reverse ++ done).length low' high' over' under' ls') ∧
        Good size (items.reverse ++ done).length low' high' over' under' ls' ∧
        Holds (items.reverse ++ done) low' high' over' under' ls' := by
  induction items with
  | nil =>
    intro over under low high ls done good _ _ holds
    refine ⟨low, high, over, under, ls, ?_, good, holds⟩
    rw [Elixir.Probably.KLL.«add_all/2».eq_def]
    simp [Term.getMapKeys]
  | cons x items ih =>
    intro over under low high ls done good small all holds
    simp only [List.length_cons] at small
    obtain ⟨low₁, high₁, over₁, under₁, ls₁, added, full, follows, bounds⟩ :=
      add_returns good (all x List.mem_cons_self) (by omega)
    obtain ⟨low', high', over', under', ls', rest, good', holds'⟩ :=
      ih (done := x :: done) (.full full) (by simp only [List.length_cons]; omega)
        (fun y mem => all y (List.mem_cons_of_mem _ mem)) (holds.next good full follows bounds)
    have same : (x :: items).reverse ++ done = items.reverse ++ (x :: done) := by simp
    rw [same]
    refine ⟨low', high', over', under', ls', ?_, good', holds'⟩
    rw [Elixir.Probably.KLL.«add_all/2».eq_def]
    simp only [Term.getMapKeys]
    simp [-Int.natCast_add, added]
    simp [-Int.natCast_add] at rest
    exact rest

theorem from_list_returns {size : Nat} (some : 64 ≤ size) (most : size ≤ 65535)
    {items : List Term} (all : ∀ x ∈ items, IsItem x) (small : items.length ≤ 72057594037927935) :
    ∃ (low high : Term) (over under : Nat) (ls : Levels),
      «from_list/2» (.integer size) (Term.list items) =
        .ok (sketch size items.length low high over under ls) ∧
      Good size items.length low high over under ls ∧ Holds items low high over under ls := by
  obtain ⟨low, high, over, under, ls, added, good, holds⟩ :=
    add_all_returns (size := size) items (done := []) (.empty some most) (by simpa using small) all
      ⟨fun p _ => by simp [count], fun p _ => by simp [count], by simp [Within],
        fun no => absurd rfl no, fun no => absurd rfl no⟩
  simp only [List.append_nil, List.length_reverse] at added good holds
  refine ⟨low, high, over, under, ls, ?_, good, ?_⟩
  · unfold «from_list/2»
    rw [new_returns some most, ok_bind]
    exact added
  · refine ⟨fun p down => ?_, fun p down => ?_, fun l mem x inside => ?_, fun some => ?_,
      fun some => ?_⟩
    · have := holds.rise p down; rwa [List.countP_reverse] at this
    · have := holds.fall p down; rwa [List.countP_reverse] at this
    · have := holds.within l mem x inside; simpa using this
    · simpa using holds.low (by simpa using some)
    · simpa using holds.high (by simpa using some)

theorem _root_.KLLProof.Good.full_of {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) (some : total ≠ 0) :
    Full size total low high over under ls := by
  cases good with
  | empty => exact absurd rfl some
  | full full => exact full

/-! Places. -/

/-- The place of a share in the laws is the one the code uses, within the items. -/
theorem rank_returns {share : Term} {total : Nat} {m : Int} (is : Share share)
    (up : Ceil share total m) : «rank/2» share (.integer total) =
      .ok (.integer (if num share = 1 then (total : Int) else min (max m 1) total)) := by
  obtain ⟨v, times, up⟩ := up
  unfold «rank/2»
  by_cases whole : num share = 1
  · simp [one_returns is.number, whole]
  · simp [one_returns is.number, whole, times, up]

theorem has_returns {items : List Term} (all : ∀ x ∈ items, IsItem x) {y : Term}
    (inside : y ∈ items) :
    Elixir.Probably.LawHelpers.«has?/2» (Term.list items) y = .ok Term.true := by
  induction items with
  | nil => cases inside
  | cons x items ih =>
    rw [show Term.list (x :: items) = .cons x (Term.list items) from rfl,
      Elixir.Probably.LawHelpers.«has?/2».eq_def]
    by_cases same : y = x
    · subst same; simp [Erlang.erlang.«=:=/2_self»]
    · have other : Erlang.erlang.«=:=/2» y x = .ok Term.false := by
        have apart : ¬ Term.compareExact (Term.fuel y x) y x = .eq := fun equal =>
          same (Term.eq_of_canonical (all y inside).canonical (all x List.mem_cons_self).canonical
            equal)
        simp [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide, apart]
      have rest := ih (fun z mem => all z (List.mem_cons_of_mem _ mem))
        ((List.mem_cons.mp inside).resolve_left same)
      simp [other, rest]

/-- What a quantile's rank is, when estimates are off by no more than `Holds` says. -/
theorem _root_.KLLProof.Quantile.right {items : List Term} {size over under : Nat}
    {low high share x : Term} {ls : Levels} {m : Int}
    (full : Full size items.length low high over under ls)
    (holds : Holds items low high over under ls) (filled : items ≠ [])
    (up : Ceil share items.length m) (quantile : Quantile ls low high items.length share x) :
    (if num share = 1 then (items.length : Int) else min (max m 1) items.length) ≤
      items.countP (upTo x) + (max over under : Nat) ∧
    (items.countP (KLLProof.below x) : Int) <
      (if num share = 1 then (items.length : Int) else min (max m 1) items.length) +
        (max over under : Nat) := by
  obtain ⟨lowIn, lowest⟩ := holds.low filled
  obtain ⟨highIn, highest⟩ := holds.high filled
  -- Everything is at most the highest, which is not below itself.
  have atHigh : items.countP (upTo high) = items.length := by
    rw [List.countP_eq_length]; intro y mem; simp [upTo, highest y mem]
  have belowHigh : items.countP (KLLProof.below high) < items.length := by
    have le := List.countP_le_length (p := KLLProof.below high) (l := items)
    have : items.countP (KLLProof.below high) ≠ items.length := fun same => by
      have := List.countP_eq_length.mp same high highIn
      simp [KLLProof.below, le_refl] at this
    omega
  have atLow : 0 < items.countP (upTo low) := by
    rw [List.countP_pos_iff]; exact ⟨low, lowIn, by simp [upTo, le_refl]⟩
  have belowLow : items.countP (KLLProof.below low) = 0 := by
    rw [List.countP_eq_zero]; intro y mem; simp [KLLProof.below, lowest y mem]
  have positive := full.positive
  cases quantile with
  | whole one is => subst is; simp only [one, ite_true]; omega
  | first part up' place is =>
    obtain rfl := ceil_unique up up'
    subst is; simp only [part, ite_false]; omega
  | last part up' more place is =>
    obtain rfl := ceil_unique up up'
    subst is; simp only [part, ite_false]; omega
  | inside part up' more less _ enough few =>
    obtain rfl := ceil_unique up up'
    have rise := holds.rise _ (upTo_down x)
    have fall := holds.fall _ (below_down x)
    simp only [part, ite_false]; omega

theorem quantile_zero {size total over under : Nat} {low high : Term} {ls : Levels}
    (full : Full size total low high over under ls) :
    Elixir.Probably.KLL.«quantile/2» (sketch size total low high over under ls) (.integer 0) =
      .ok low := by
  have zero : num (.integer 0) = 0 := rfl
  have is : Share (.integer 0) := ⟨.inl ⟨0, rfl⟩, by rw [zero]; exact Rat.le_refl, by
    rw [zero]; decide⟩
  have part : num (.integer 0) ≠ 1 := by rw [zero]; decide
  have up : Ceil (.integer 0) total 0 := ⟨.integer 0, by simp, rfl⟩
  obtain ⟨x, returned, quantile⟩ := quantile_returns full is
  rw [returned]
  cases quantile with
  | whole one => exact absurd one part
  | first _ _ _ is => rw [is]
  | last _ up' more => have := ceil_unique up up'; omega
  | inside _ up' more => have := ceil_unique up up'; omega

theorem quantile_one {size total over under : Nat} {low high : Term} {ls : Levels}
    (full : Full size total low high over under ls) :
    Elixir.Probably.KLL.«quantile/2» (sketch size total low high over under ls) (.integer 1) =
      .ok high := by
  have one : num (.integer 1) = 1 := rfl
  have is : Share (.integer 1) := ⟨.inl ⟨1, rfl⟩, by rw [one]; decide, by
    rw [one]; exact Rat.le_refl⟩
  obtain ⟨x, returned, quantile⟩ := quantile_returns full is
  rw [returned]
  cases quantile with
  | whole _ is => rw [is]
  | first part => exact absurd one part
  | last part => exact absurd one part
  | inside part => exact absurd one part

/-! Two sketches. -/

theorem two_sketches {size total bounds off room levels total' bounds' off' room' levels' : Term}
    (valid : Except.andAlso (Except.andAlso («sketch?/6» size total bounds off room levels)
      («sketch?/6» size total' bounds' off' room' levels') true) (do
        let sum ← Erlang.erlang.«+/2» total total'
        Erlang.erlang.«=</2» sum (.integer 72057594037927935)) true = .ok Term.true) :
    ∃ (n t o u : Nat) (low high : Term) (ls : Levels) (t' o' u' : Nat) (low' high' : Term)
      (ks : Levels), size = .integer n ∧ total = .integer t ∧ bounds = .tuple #[low, high] ∧
      off = .tuple #[.integer o, .integer u] ∧ room = .integer (limit n ls - held ls) ∧
      levels = enc ls ∧ total' = .integer t' ∧ bounds' = .tuple #[low', high'] ∧
      off' = .tuple #[.integer o', .integer u'] ∧ room' = .integer (limit n ks - held ks) ∧
      levels' = enc ks ∧ Good n t low high o u ls ∧ Good n t' low' high' o' u' ks ∧
      t + t' ≤ 72057594037927935 := by
  obtain ⟨front, small⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨validA, validB⟩ := (Except.andAlso_eq_true _ _ _).mp front
  obtain ⟨n, t, o, u, low, high, ls, rfl, rfl, rfl, rfl, rfl, rfl, goodA⟩ := sketch_valid validA
  obtain ⟨m, t', o', u', low', high', ks, same, rfl, rfl, rfl, rfl, rfl, goodB⟩ :=
    sketch_valid validB
  injection same with same
  obtain rfl : n = m := by omega
  have small := under_valid small
  exact ⟨n, t, o, u, low, high, ls, t', o', u', low', high', ks, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, goodA, goodB, by omega⟩

/-- Merging any two sketches, of which one or both may be empty. -/
theorem merge_any {size t t' o u o' u' : Nat} {low high low' high' : Term} {ls ks : Levels}
    (good : Good size t low high o u ls) (good' : Good size t' low' high' o' u' ks)
    (small : t + t' ≤ 72057594037927935) :
    ∃ (newLow newHigh : Term) (over under : Nat) (ms : Levels),
      Elixir.Probably.KLL.«merge/2» (sketch size t low high o u ls)
          (sketch size t' low' high' o' u' ks) =
        .ok (sketch size (t + t') newLow newHigh over under ms) ∧
      Good size (t + t') newLow newHigh over under ms ∧
      Follows (o + o') (u + u') (join ls ks) over under ms := by
  cases good' with
  | empty =>
    refine ⟨low, high, o, u, ls, (merge_empty good).1, good, ?_⟩
    rw [(join_empty ls good.filled).1]
    exact ⟨fun _ _ => Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ all => all⟩
  | full full' =>
    cases good with
    | empty some most =>
      refine ⟨low', high', o', u', ks, ?_, ?_, ?_⟩
      · rw [Nat.zero_add]; exact (merge_empty (.full full')).2
      · rw [Nat.zero_add]; exact .full full'
      · rw [(join_empty ks (by rintro rfl; exact full'.topped)).2, Nat.zero_add, Nat.zero_add]
        exact ⟨fun _ _ => Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ all => all⟩
    | full full =>
      obtain ⟨over, under, ms, merged, good, follows⟩ := merge_returns full full' small
      exact ⟨_, _, over, under, ms, merged, .full good, follows⟩

/-! Sizes. -/

theorem power_returns (n : Nat) : «power/1» (.integer n) = .ok (.integer (2 ^ n : Nat)) := by
  induction n with
  | zero => rw [«power/1».eq_def]; rfl
  | succ n ih =>
    rw [«power/1».eq_def]
    have less : ((n + 1 : Nat) : Int) - 1 = n := by omega
    split
    · rename_i zero; injection zero; omega
    · simp only [Erlang.erlang.«-/2_integers», less, ok_bind, ih, Erlang.erlang.«*/2_integers»]
      congr 2
      rw [Nat.pow_succ]; omega

theorem held_real (ls : Levels) : «held/1» (enc ls) = .ok (.integer (held ls)) := by
  induction ls with
  | nil => rw [«held/1».eq_def]; rfl
  | cons l ls ih =>
    rw [enc_cons, «held/1».eq_def]
    simp only [length_returns, ih, ok_bind, Erlang.erlang.«+/2_integers», held]
    congr 2

theorem levels_length (ls : Levels) :
    Erlang.erlang.«length/1» (enc ls) = .ok (.integer ls.length) := by
  rw [enc, Erlang.erlang.«length/1_list», List.length_map]

end Elixir.Probably.KLLLawsTest
