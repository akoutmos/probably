defmodule Probably.KLLLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import Probably.LawHelpers
  alias Probably.KLL

  # Totals cannot get higher.
  @max 72_057_594_037_927_935

  defp from_list(size, items), do: KLL.add_all(KLL.new(size), items)

  defp size?(size), do: is_integer(size) and size >= 8 and size <= 65_535
  defp natural?(n), do: is_integer(n) and n >= 0
  defp share?(share), do: is_number(share) and share >= 0 and share <= 1

  defp item?(item) when is_integer(item),
    do: item >= -9_223_372_036_854_775_808 and item < 9_223_372_036_854_775_808

  defp item?(item), do: is_float(item)

  defp items?([item | items]), do: item?(item) and items?(items)
  defp items?([]), do: true
  defp items?(_), do: false

  defp sketch(size, total, {lowest, highest}, {over, under}, room, levels) do
    %KLL{
      size: size,
      total: total,
      lowest: lowest,
      highest: highest,
      over: over,
      under: under,
      room: room,
      levels: levels
    }
  end

  defp sketch?(size, total, {_, _} = bounds, {_, _} = off, room, levels),
    do: KLL.valid?(sketch(size, total, bounds, off, room, levels))

  defp sketch?(_size, _total, _bounds, _off, _room, _levels), do: false

  # How many items really are at most a value, and how many are below it.
  defp at_most([item | items], value),
    do: if(item <= value, do: 1 + at_most(items, value), else: at_most(items, value))

  defp at_most([], _value), do: 0

  defp below([item | items], value),
    do: if(item < value, do: 1 + below(items, value), else: below(items, value))

  defp below([], _value), do: 0

  # Whether a sketch is right about how many items are at most a value: it may say
  # more or less, by no more than it keeps track of.
  defp right?(%KLL{over: over, under: under} = sketch, value, count) do
    estimate = KLL.at_most(sketch, value)
    estimate <= count + over and count <= estimate + under
  end

  # The place of a share among items in order, which starts at 1.
  defp rank(share, total) when share == 1, do: total
  defp rank(share, total), do: min(max(ceil(share * total), 1), total)

  defp held([level | levels]), do: length(level) + held(levels)
  defp held([]), do: 0

  defp power(0), do: 1
  defp power(n), do: 2 * power(n - 1)

  laws "KLL" do
    postlude ["sorted/lemmas", "kll/lemmas", "kll/postlude"]

    # Reached only for items, sizes and totals that the laws rule out.
    cutoff(&ArgumentError.exception/1)
    termination_suffix &KLL.fit/7, ~LEAN"partial_fixpoint"
    termination_suffix &__MODULE__.power/1, ~LEAN"partial_fixpoint"

    law ranks_are_off_by_at_most_the_error(size, items, value),
      requires: size?(size) and items?(items) and length(items) <= @max and is_number(value),
      ensures:
        KLL.at_most(from_list(size, items), value) <=
          at_most(items, value) + KLL.error(from_list(size, items)) and
          at_most(items, value) <=
            KLL.at_most(from_list(size, items), value) + KLL.error(from_list(size, items)),
      proof: ~LEAN"""
      open KLLProof in
      obtain ⟨front, number⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨front, short⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨validSize, validItems⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, rfl, some, most⟩ := size_valid validSize
      obtain ⟨items, rfl, all⟩ := items_valid validItems
      obtain ⟨low, high, over, under, ls, made, good, holds⟩ :=
        from_list_returns some most all (length_valid short)
      have rise := holds.rise _ (upTo_down value)
      have fall := holds.fall _ (upTo_down value)
      unfold «ranks_are_off_by_at_most_the_error:ensures/3»
      simp only [made, ok_bind, KLLProof.at_most_returns number, at_most_returns, error_returns,
        Erlang.erlang.«+/2_integers», Erlang.erlang.«=</2_integers»]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      rfl
      """

    law quantiles_have_about_the_right_rank(size, items, share),
      requires:
        size?(size) and items?(items) and items !== [] and length(items) <= @max and
          share?(share),
      ensures:
        at_most(items, KLL.quantile(from_list(size, items), share)) +
          KLL.error(from_list(size, items)) >= rank(share, length(items)) and
          below(items, KLL.quantile(from_list(size, items), share)) <
            rank(share, length(items)) + KLL.error(from_list(size, items)),
      proof: ~LEAN"""
      open KLLProof in
      obtain ⟨front, validShare⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨front, short⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨front, filled⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨validSize, validItems⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, rfl, some, most⟩ := size_valid validSize
      obtain ⟨items, rfl, all⟩ := items_valid validItems
      have filled := filled_valid filled
      have positive : 1 ≤ items.length := List.length_pos_iff.mpr filled
      have is := share_valid validShare
      obtain ⟨low, high, over, under, ls, made, good, holds⟩ :=
        from_list_returns some most all (length_valid short)
      have full := good.full_of (by omega)
      obtain ⟨x, returned, quantile⟩ := quantile_returns full is
      obtain ⟨m, up⟩ := share_ceil is positive full.small
      have ranked := rank_returns is up
      obtain ⟨enough, few⟩ := quantile.right full holds filled up
      unfold «quantiles_have_about_the_right_rank:ensures/3»
      simp only [made, ok_bind, returned, at_most_returns, below_returns, error_returns,
        KLLProof.length_returns, ranked, Erlang.erlang.«+/2_integers»,
        Erlang.erlang.«>=/2_integers», Erlang.erlang.«</2_integers»]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      rfl
      """

    law quantiles_are_items(size, items, share),
      requires:
        size?(size) and items?(items) and items !== [] and length(items) <= @max and
          share?(share),
      ensures: has?(items, KLL.quantile(from_list(size, items), share)),
      proof: ~LEAN"""
      open KLLProof in
      obtain ⟨front, validShare⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨front, short⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨front, filled⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨validSize, validItems⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, rfl, some, most⟩ := size_valid validSize
      obtain ⟨items, rfl, all⟩ := items_valid validItems
      have filled := filled_valid filled
      have positive : 1 ≤ items.length := List.length_pos_iff.mpr filled
      obtain ⟨low, high, over, under, ls, made, good, holds⟩ :=
        from_list_returns some most all (length_valid short)
      have full := good.full_of (by omega)
      obtain ⟨x, returned, quantile⟩ := quantile_returns full (share_valid validShare)
      have inside : x ∈ items := by
        cases quantile with
        | whole _ is => rw [is]; exact (holds.high filled).1
        | first _ _ _ is => rw [is]; exact (holds.low filled).1
        | last _ _ _ _ is => rw [is]; exact (holds.high filled).1
        | inside _ _ _ _ found =>
          obtain ⟨l, mem, here⟩ := found
          exact holds.within l mem x here
      unfold «quantiles_are_items:ensures/3»
      simp only [made, ok_bind, returned]
      exact has_returns all inside
      """

    law quantiles_go_up(size, total, bounds, off, room, levels, lower, higher),
      requires:
        sketch?(size, total, bounds, off, room, levels) and total > 0 and share?(lower) and
          share?(higher) and lower < higher,
      ensures:
        KLL.quantile(sketch(size, total, bounds, off, room, levels), lower) <=
          KLL.quantile(sketch(size, total, bounds, off, room, levels), higher),
      proof: ~LEAN"""
      open KLLProof in
      obtain ⟨front, less⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨front, validHigher⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨front, validLower⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨valid, positive⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, t, o, u, low, high, ls, rfl, rfl, rfl, rfl, rfl, rfl, good⟩ := sketch_valid valid
      have isP := share_valid validLower
      have isQ := share_valid validHigher
      have full := good.full_of (by rintro rfl; simp at positive)
      obtain ⟨x, first, quantileX⟩ := quantile_returns full isP
      obtain ⟨y, second, quantileY⟩ := quantile_returns full isQ
      have less' : num lower < num higher := by
        rw [lt_returns] at less
        have : ¬ LE higher lower := by intro no; simp [no] at less
        rw [le_iff isQ.number isP.number] at this
        exact Rat.not_le.mp this
      have le := quantile_mono full isP isQ less' quantileX quantileY
      unfold «quantiles_go_up:ensures/8»
      simp only [sketch_eq, ok_bind, first, second, le_returns, le, ite_true]
      """

    law the_lowest_and_the_highest_are_exact(size, items),
      requires: size?(size) and items?(items) and items !== [] and length(items) <= @max,
      ensures:
        below(items, KLL.quantile(from_list(size, items), 0)) === 0 and
          at_most(items, KLL.quantile(from_list(size, items), 1)) === length(items),
      proof: ~LEAN"""
      open KLLProof in
      obtain ⟨front, short⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨front, filled⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨validSize, validItems⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, rfl, some, most⟩ := size_valid validSize
      obtain ⟨items, rfl, all⟩ := items_valid validItems
      have filled := filled_valid filled
      have positive : 1 ≤ items.length := List.length_pos_iff.mpr filled
      obtain ⟨low, high, over, under, ls, made, good, holds⟩ :=
        from_list_returns some most all (length_valid short)
      have full := good.full_of (by omega)
      have first := quantile_zero full
      have last := quantile_one full
      have none : items.countP (KLLProof.below low) = 0 := by
        rw [List.countP_eq_zero]
        intro x mem
        simp [KLLProof.below, (holds.low filled).2 x mem]
      have every : items.countP (upTo high) = items.length := by
        rw [List.countP_eq_length]
        intro x mem
        simp [upTo, (holds.high filled).2 x mem]
      unfold «the_lowest_and_the_highest_are_exact:ensures/2»
      simp only [made, ok_bind, first, last, below_returns, at_most_returns, none, every,
        KLLProof.length_returns, Erlang.erlang.«=:=/2_self»]
      rfl
      """

    law the_total_is_exact(size, items),
      requires: size?(size) and items?(items) and length(items) <= @max,
      ensures: KLL.total(from_list(size, items)) === length(items),
      proof: ~LEAN"""
      open KLLProof in
      obtain ⟨front, short⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨validSize, validItems⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, rfl, some, most⟩ := size_valid validSize
      obtain ⟨items, rfl, all⟩ := items_valid validItems
      obtain ⟨low, high, over, under, ls, made, good, holds⟩ :=
        from_list_returns some most all (length_valid short)
      unfold «the_total_is_exact:ensures/2»
      simp only [made, ok_bind, total_returns, KLLProof.length_returns, Erlang.erlang.«=:=/2_self»]
      """

    law the_error_is_a_small_share_of_the_total(size, total, bounds, off, room, levels),
      requires: sketch?(size, total, bounds, off, room, levels),
      ensures:
        KLL.error(sketch(size, total, bounds, off, room, levels)) * (2 * div(size, 8)) <=
          (length(levels) - 1) * total,
      proof: ~LEAN"""
      open KLLProof in
      obtain ⟨n, t, o, u, low, high, ls, rfl, rfl, rfl, rfl, rfl, rfl, good⟩ :=
        sketch_valid requires
      have small : max o u * (2 * (n / 8)) ≤ (ls.length - 1) * t := by
        cases good with
        | empty => simp
        | full full =>
          have share := full.share
          have moves := moved_weight ls 1 0
          rw [full.weight, Nat.zero_add] at moves
          have most := Nat.mul_le_mul_right (least n) (show max o u ≤ o + u by omega)
          exact Nat.le_trans most (Nat.le_trans share moves)
      have some : 1 ≤ ls.length := List.length_pos_iff.mpr good.filled
      have quotient := Erlang.erlang.«div/2_nonneg» (n : Int) 8 (by omega) (by decide)
      have small' : ((max o u : Nat) : Int) * (2 * ((n : Int) / 8)) ≤ ((ls.length : Int) - 1) * t := by
        have : (((ls.length - 1 : Nat) : Int)) = (ls.length : Int) - 1 := by omega
        rw [← this]
        have := Int.ofNat_le.mpr small
        push_cast at this ⊢
        exact this
      unfold «the_error_is_a_small_share_of_the_total:ensures/6»
      simp only [sketch_eq, ok_bind, error_returns, quotient, levels_length,
        Erlang.erlang.«*/2_integers», Erlang.erlang.«-/2_integers», Erlang.erlang.«=</2_integers»,
        small', ite_true]
      """

    law sketches_stay_small(size, total, bounds, off, room, levels),
      requires: sketch?(size, total, bounds, off, room, levels),
      ensures:
        held(levels) < size * length(levels) and
          (length(levels) === 1 or power(length(levels) - 1) <= total),
      proof: ~LEAN"""
      open KLLProof in
      obtain ⟨n, t, o, u, low, high, ls, rfl, rfl, rfl, rfl, rfl, rfl, good⟩ :=
        sketch_valid requires
      have room := good.room
      have most := limit_most good.some.1 ls
      have some : 1 ≤ ls.length := List.length_pos_iff.mpr good.filled
      have few : (held ls : Int) < (n : Int) * ls.length := by
        have := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le room most)
        push_cast at this
        exact this
      have less : (ls.length : Int) - 1 = ((ls.length - 1 : Nat) : Int) := by omega
      have power := power_returns (ls.length - 1)
      unfold «sketches_stay_small:ensures/6»
      simp only [ok_bind, held_real, levels_length, Erlang.erlang.«*/2_integers»,
        Erlang.erlang.«</2_integers», few, ite_true, Erlang.erlang.«-/2_integers», less, power]
      cases good with
      | empty => rfl
      | full full =>
        have topped := topped_weight ls 1 full.topped
        rw [full.weight, Nat.one_mul] at topped
        have topped' : ((2 ^ (ls.length - 1) : Nat) : Int) ≤ t := by exact_mod_cast topped
        by_cases one : ls.length = 1
        · simp [one, Erlang.erlang.«=:=/2_self»]
        · have one' : ¬ (ls.length : Int) = 1 := by omega
          rw [Erlang.erlang.«=</2_integers», ite_eq_left topped']
          simp [one']
      """

    law adding_keeps_ranks_right(size, total, bounds, off, room, levels, item, value, count),
      requires:
        sketch?(size, total, bounds, off, room, levels) and item?(item) and total < @max and
          is_number(value) and natural?(count) and
          right?(sketch(size, total, bounds, off, room, levels), value, count),
      ensures:
        right?(
          KLL.add(sketch(size, total, bounds, off, room, levels), item),
          value,
          if(item <= value, do: count + 1, else: count)
        ),
      proof: ~LEAN"""
      open KLLProof in
      obtain ⟨front, before⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨front, validCount⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨front, number⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨front, small⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨valid, validItem⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, t, o, u, low, high, ls, rfl, rfl, rfl, rfl, rfl, rfl, good⟩ := sketch_valid valid
      obtain ⟨c, rfl⟩ := natural validCount
      have small : t + 1 ≤ 72057594037927935 := by
        have : (t : Int) < 72057594037927935 := by
          apply Classical.byContradiction; intro no; simp [no] at small
        omega
      obtain ⟨low', high', o', u', ls', added, full, follows, _⟩ :=
        add_returns good (item_valid validItem) small
      simp only [sketch_eq, ok_bind, right_returns number] at before
      have right : count (upTo value) 1 ls ≤ c + o ∧ c ≤ count (upTo value) 1 ls + u := by
        apply Classical.byContradiction; intro wrong; simp [wrong] at before
      have rise := follows.rise _ (upTo_down value)
      have fall := follows.fall _ (upTo_down value)
      rw [push_count] at rise fall
      have one : (c : Int) + 1 = ((c + 1 : Nat) : Int) := by omega
      unfold «adding_keeps_ranks_right:ensures/9»
      simp only [sketch_eq, ok_bind, added, le_returns]
      by_cases le : LE item value
      · have here : upTo value item = true := by simp [upTo, le]
        simp only [here, ite_true] at rise fall
        simp only [le, ite_true, Lynx.Term.true, Erlang.erlang.«+/2_integers», one, ok_bind,
          right_returns number]
        rw [ite_eq_left (by omega)]
      · have here : upTo value item = false := by simp [upTo, le]
        simp only [here, Bool.false_eq_true, ite_false] at rise fall
        simp only [le, ite_false, Lynx.Term.false, pure, Except.pure, ok_bind,
          right_returns number]
        rw [ite_eq_left (by omega)]
      """

    law merging_keeps_ranks_right(
          size,
          total_a,
          bounds_a,
          off_a,
          room_a,
          a,
          count_a,
          total_b,
          bounds_b,
          off_b,
          room_b,
          b,
          count_b,
          value
        ),
        requires:
          sketch?(size, total_a, bounds_a, off_a, room_a, a) and
            sketch?(size, total_b, bounds_b, off_b, room_b, b) and total_a + total_b <= @max and
            is_number(value) and natural?(count_a) and natural?(count_b) and
            right?(sketch(size, total_a, bounds_a, off_a, room_a, a), value, count_a) and
            right?(sketch(size, total_b, bounds_b, off_b, room_b, b), value, count_b),
        ensures:
          right?(
            KLL.merge(
              sketch(size, total_a, bounds_a, off_a, room_a, a),
              sketch(size, total_b, bounds_b, off_b, room_b, b)
            ),
            value,
            count_a + count_b
          ),
        proof: ~LEAN"""
        open KLLProof in
        obtain ⟨front, beforeB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
        obtain ⟨front, beforeA⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
        obtain ⟨front, validB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
        obtain ⟨front, validA⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
        obtain ⟨both, number⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
        obtain ⟨c, rfl⟩ := natural validA
        obtain ⟨d, rfl⟩ := natural validB
        obtain ⟨n, t, o, u, low, high, ls, t', o', u', low', high', ks, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, goodA, goodB, small⟩ := two_sketches both
        obtain ⟨_, _, over, under, ms, merged, _, follows⟩ := merge_any goodA goodB small
        simp only [sketch_eq, ok_bind, right_returns number] at beforeA beforeB
        have rightA : count (upTo value) 1 ls ≤ c + o ∧ c ≤ count (upTo value) 1 ls + u := by
          apply Classical.byContradiction; intro wrong; simp [wrong] at beforeA
        have rightB : count (upTo value) 1 ks ≤ d + o' ∧ d ≤ count (upTo value) 1 ks + u' := by
          apply Classical.byContradiction; intro wrong; simp [wrong] at beforeB
        have rise := follows.rise _ (upTo_down value)
        have fall := follows.fall _ (upTo_down value)
        rw [join_count] at rise fall
        have sum : (c : Int) + d = ((c + d : Nat) : Int) := by omega
        unfold «merging_keeps_ranks_right:ensures/14»
        simp only [sketch_eq, ok_bind, merged, Erlang.erlang.«+/2_integers», sum,
          right_returns number]
        rw [ite_eq_left (by omega)]
        """

    law merging_adds_the_totals(
          size,
          total_a,
          bounds_a,
          off_a,
          room_a,
          a,
          total_b,
          bounds_b,
          off_b,
          room_b,
          b
        ),
        requires:
          sketch?(size, total_a, bounds_a, off_a, room_a, a) and
            sketch?(size, total_b, bounds_b, off_b, room_b, b) and total_a + total_b <= @max,
        ensures:
          KLL.total(
            KLL.merge(
              sketch(size, total_a, bounds_a, off_a, room_a, a),
              sketch(size, total_b, bounds_b, off_b, room_b, b)
            )
          ) === total_a + total_b,
        proof: ~LEAN"""
        open KLLProof in
        obtain ⟨n, t, o, u, low, high, ls, t', o', u', low', high', ks, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, goodA, goodB, small⟩ := two_sketches requires
        obtain ⟨_, _, _, _, _, merged, _, _⟩ := merge_any goodA goodB small
        have both : (t : Int) + t' = ((t + t' : Nat) : Int) := by omega
        unfold «merging_adds_the_totals:ensures/11»
        simp only [sketch_eq, ok_bind, merged, total_returns, Erlang.erlang.«+/2_integers», both,
          Erlang.erlang.«=:=/2_self»]
        """

    law merging_an_empty_sketch_changes_nothing(size, total, bounds, off, room, levels),
      requires: sketch?(size, total, bounds, off, room, levels),
      ensures:
        KLL.merge(sketch(size, total, bounds, off, room, levels), KLL.new(size)) ===
          sketch(size, total, bounds, off, room, levels) and
          KLL.merge(KLL.new(size), sketch(size, total, bounds, off, room, levels)) ===
            sketch(size, total, bounds, off, room, levels),
      proof: ~LEAN"""
      open KLLProof in
      obtain ⟨n, t, o, u, low, high, ls, rfl, rfl, rfl, rfl, rfl, rfl, good⟩ :=
        sketch_valid requires
      obtain ⟨left, right⟩ := merge_empty good
      unfold «merging_an_empty_sketch_changes_nothing:ensures/6»
      simp only [sketch_eq, ok_bind, new_returns good.some.1 good.some.2, left, right,
        Erlang.erlang.«=:=/2_self»]
      rfl
      """

    law new_is_valid(size),
      requires: size?(size),
      ensures: KLL.valid?(KLL.new(size)),
      proof: ~LEAN"""
      open KLLProof in
      obtain ⟨n, rfl, some, most⟩ := size_valid requires
      unfold «new_is_valid:ensures/1»
      simp only [new_returns some most, ok_bind]
      exact valid_of_good (.empty some most)
      """

    law add_stays_valid(size, total, bounds, off, room, levels, item),
      requires: sketch?(size, total, bounds, off, room, levels) and item?(item) and total < @max,
      ensures: KLL.valid?(KLL.add(sketch(size, total, bounds, off, room, levels), item)),
      proof: ~LEAN"""
      open KLLProof in
      obtain ⟨front, small⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨valid, validItem⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, t, o, u, low, high, ls, rfl, rfl, rfl, rfl, rfl, rfl, good⟩ := sketch_valid valid
      have small : t + 1 ≤ 72057594037927935 := by
        have : (t : Int) < 72057594037927935 := by
          apply Classical.byContradiction; intro no; simp [no] at small
        omega
      obtain ⟨_, _, _, _, _, added, full, _, _⟩ := add_returns good (item_valid validItem) small
      unfold «add_stays_valid:ensures/7»
      simp only [sketch_eq, ok_bind, added]
      exact valid_of_good (.full full)
      """

    law merge_stays_valid(
          size,
          total_a,
          bounds_a,
          off_a,
          room_a,
          a,
          total_b,
          bounds_b,
          off_b,
          room_b,
          b
        ),
        requires:
          sketch?(size, total_a, bounds_a, off_a, room_a, a) and
            sketch?(size, total_b, bounds_b, off_b, room_b, b) and total_a + total_b <= @max,
        ensures:
          KLL.valid?(
            KLL.merge(
              sketch(size, total_a, bounds_a, off_a, room_a, a),
              sketch(size, total_b, bounds_b, off_b, room_b, b)
            )
          ),
        proof: ~LEAN"""
        open KLLProof in
        obtain ⟨n, t, o, u, low, high, ls, t', o', u', low', high', ks, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, goodA, goodB, small⟩ := two_sketches requires
        obtain ⟨_, _, _, _, _, merged, good, _⟩ := merge_any goodA goodB small
        unfold «merge_stays_valid:ensures/11»
        simp only [sketch_eq, ok_bind, merged]
        exact valid_of_good good
        """
  end
end
