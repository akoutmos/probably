defmodule Probably.MisraGriesLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Probably.MisraGries

  # Totals cannot get higher.
  @max 72_057_594_037_927_935

  defp from_list(size, items), do: MisraGries.add_all(MisraGries.new(size), items)

  defp size?(size), do: is_integer(size) and size >= 1 and size <= 65_535
  defp natural?(n), do: is_integer(n) and n >= 0

  defp item?(item) when is_integer(item),
    do: item >= -9_223_372_036_854_775_808 and item < 9_223_372_036_854_775_808

  defp item?(item) when is_binary(item), do: byte_size(item) <= 65_535
  defp item?(_), do: false

  defp items?([item | items]), do: item?(item) and items?(items)
  defp items?([]), do: true
  defp items?(_), do: false

  defp sketch(size, counts, total, error),
    do: %MisraGries{size: size, counts: counts, total: total, error: error}

  defp sketch?(size, counts, total, error),
    do: MisraGries.valid?(sketch(size, counts, total, error))

  defp occurrences([], _item), do: 0

  defp occurrences([other | items], item),
    do: if(other === item, do: 1 + occurrences(items, item), else: occurrences(items, item))

  # Whether a sketch is right about an item that was added `count` times: it may
  # say less, by at most its error, but not more.
  defp right?(sketch, item, count) do
    estimate = MisraGries.estimate(sketch, item)
    estimate <= count and count <= estimate + MisraGries.error(sketch)
  end

  defp listed?([], _item), do: false
  defp listed?([{item, _count} | _], item), do: true
  defp listed?([_ | entries], item), do: listed?(entries, item)

  defp estimates?([], _sketch), do: true

  defp estimates?([{item, count} | entries], sketch),
    do: MisraGries.estimate(sketch, item) === count and estimates?(entries, sketch)

  defp descending?([{_, count} | entries]),
    do: at_most?(entries, count) and descending?(entries)

  defp descending?([]), do: true

  defp at_most?([], _most), do: true
  defp at_most?([{_item, count} | entries], most), do: count <= most and at_most?(entries, most)

  defp at_least?([], _least), do: true

  defp at_least?([{_item, count} | entries], least),
    do: count >= least and at_least?(entries, least)

  laws "MisraGries" do
    postlude ["entries/lemmas", "kept/lemmas", "misra_gries/lemmas", "misra_gries/postlude"]

    # Reached only for items, sizes and totals that the laws rule out.
    cutoff(&ArgumentError.exception/1)

    law never_overcounts(size, items, item),
      requires: size?(size) and items?(items) and length(items) <= @max,
      ensures: MisraGries.estimate(from_list(size, items), item) <= occurrences(items, item),
      proof: ~LEAN"""
      obtain ⟨n, items, rfl, rfl, some, most, all, under⟩ := inputs requires
      obtain ⟨es, e, made, good, bounds⟩ := from_list_returns some most all under
      have low : ((EntriesProof.look es item : Nat) : Int) ≤ (MisraGriesProof.occ items item : Nat) := by
        have := (bounds item).1; omega
      unfold «never_overcounts:ensures/3»
      simp only [made, MisraGriesProof.ok_bind, MisraGriesProof.estimate_returns,
        occurrences_returns, Erlang.erlang.«=</2_integers», low, ite_true]
      """

    law undercounts_by_at_most_the_error(size, items, item),
      requires: size?(size) and items?(items) and length(items) <= @max,
      ensures:
        occurrences(items, item) <=
          MisraGries.estimate(from_list(size, items), item) +
            MisraGries.error(from_list(size, items)),
      proof: ~LEAN"""
      obtain ⟨n, items, rfl, rfl, some, most, all, under⟩ := inputs requires
      obtain ⟨es, e, made, good, bounds⟩ := from_list_returns some most all under
      have high : ((MisraGriesProof.occ items item : Nat) : Int) ≤
          (EntriesProof.look es item : Nat) + (e : Nat) := by
        have := (bounds item).2; omega
      unfold «undercounts_by_at_most_the_error:ensures/3»
      simp only [made, MisraGriesProof.ok_bind, MisraGriesProof.estimate_returns,
        MisraGriesProof.error_returns, occurrences_returns, Erlang.erlang.«+/2_integers»,
        Erlang.erlang.«=</2_integers», high, ite_true]
      """

    law the_total_is_exact(size, items),
      requires: size?(size) and items?(items) and length(items) <= @max,
      ensures: MisraGries.total(from_list(size, items)) === length(items),
      proof: ~LEAN"""
      obtain ⟨n, items, rfl, rfl, some, most, all, under⟩ := inputs requires
      obtain ⟨es, e, made, good, bounds⟩ := from_list_returns some most all under
      unfold «the_total_is_exact:ensures/2»
      simp only [made, MisraGriesProof.ok_bind, MisraGriesProof.total_returns,
        Erlang.erlang.«length/1_list», Erlang.erlang.«=:=/2_self»]
      """

    law the_error_is_a_small_share_of_the_total(size, counts, total, error),
      requires: sketch?(size, counts, total, error),
      ensures:
        MisraGries.error(sketch(size, counts, total, error)) * (size + 1) <=
          MisraGries.total(sketch(size, counts, total, error)),
      proof: ~LEAN"""
      obtain ⟨n, es, t, e, rfl, rfl, rfl, rfl, good⟩ := sketch_valid canonical_counts requires
      have share := good.share
      have small : (e : Int) * ((n : Int) + 1) ≤ t := by
        have : e * (n + 1) ≤ t := by rw [Nat.mul_comm]; omega
        exact_mod_cast this
      unfold «the_error_is_a_small_share_of_the_total:ensures/4»
      simp only [sketch_eq, MisraGriesProof.ok_bind, MisraGriesProof.error_returns,
        MisraGriesProof.total_returns, Erlang.erlang.«+/2_integers», Erlang.erlang.«*/2_integers»,
        Erlang.erlang.«=</2_integers», small, ite_true]
      """

    law frequent_items_are_in_the_top(size, items, item),
      requires:
        size?(size) and items?(items) and length(items) <= @max and
          occurrences(items, item) * (size + 1) > length(items),
      ensures: listed?(MisraGries.top(from_list(size, items), 2 * size), item),
      proof: ~LEAN"""
      obtain ⟨front, frequent⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨n, items, rfl, rfl, some, most, all, under⟩ := inputs front
      obtain ⟨es, e, made, good, bounds⟩ := from_list_returns some most all under
      obtain ⟨fs, perm, _, top⟩ := MisraGriesProof.top_returns (size := n)
        (total := items.length) (error := e) good.distinct (2 * n)
      have whole : fs.take (2 * n) = fs :=
        List.take_of_length_le (by rw [perm.length_eq]; exact good.few)
      have often : items.length < MisraGriesProof.occ items item * (n + 1) := by
        apply Classical.byContradiction
        intro rare
        have : ¬ (items.length : Int) <
            (MisraGriesProof.occ items item : Nat) * ((n : Int) + 1) := by
          intro h; exact rare (by exact_mod_cast h)
        simp [occurrences_returns, this] at frequent
      have kept : (EntriesProof.find fs item).isSome := by
        rw [EntriesProof.find_perm good.distinct perm, MisraGriesProof.find_of_look good.counters]
        have share := good.share
        have high := (bounds item).2
        have : EntriesProof.look es item ≠ 0 := by
          intro zero
          rw [zero, Nat.zero_add] at high
          have := Nat.mul_le_mul_right (n + 1) high
          rw [Nat.mul_comm e] at this
          omega
        simp [this]
      have twice : (2 : Int) * n = ((2 * n : Nat) : Int) := by omega
      unfold «frequent_items_are_in_the_top:ensures/3»
      simp only [made, MisraGriesProof.ok_bind, Erlang.erlang.«*/2_integers», twice, top, whole,
        listed_returns, kept, ite_true]
      """

    law the_top_has_the_estimates(size, counts, total, error, limit),
      requires: sketch?(size, counts, total, error) and natural?(limit),
      ensures:
        estimates?(
          MisraGries.top(sketch(size, counts, total, error), limit),
          sketch(size, counts, total, error)
        ),
      proof: ~LEAN"""
      obtain ⟨valid, validLimit⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨n, es, t, e, rfl, rfl, rfl, rfl, good⟩ := sketch_valid canonical_counts valid
      obtain ⟨k, rfl⟩ := natural validLimit
      obtain ⟨fs, perm, order, top⟩ := MisraGriesProof.top_returns (size := n) (total := t)
        (error := e) good.distinct k
      unfold «the_top_has_the_estimates:ensures/5»
      simp only [sketch_eq, MisraGriesProof.ok_bind, top]
      exact estimates_returns good.distinct _ fun f mem =>
        perm.mem_iff.mp (List.mem_of_mem_take mem)
      """

    law the_top_is_in_order(size, counts, total, error, limit),
      requires: sketch?(size, counts, total, error) and natural?(limit),
      ensures: descending?(MisraGries.top(sketch(size, counts, total, error), limit)),
      proof: ~LEAN"""
      obtain ⟨valid, validLimit⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨n, es, t, e, rfl, rfl, rfl, rfl, good⟩ := sketch_valid canonical_counts valid
      obtain ⟨k, rfl⟩ := natural validLimit
      obtain ⟨fs, perm, order, top⟩ := MisraGriesProof.top_returns (size := n) (total := t)
        (error := e) good.distinct k
      unfold «the_top_is_in_order:ensures/5»
      simp only [sketch_eq, MisraGriesProof.ok_bind, top]
      exact descending_returns _ (order.sublist (List.take_sublist _ _))
      """

    law nothing_left_out_is_higher(size, counts, total, error, limit, item),
      requires:
        sketch?(size, counts, total, error) and natural?(limit) and
          not listed?(MisraGries.top(sketch(size, counts, total, error), limit), item),
      ensures:
        at_least?(
          MisraGries.top(sketch(size, counts, total, error), limit),
          MisraGries.estimate(sketch(size, counts, total, error), item)
        ),
      proof: ~LEAN"""
      obtain ⟨front, missing⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨valid, validLimit⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, es, t, e, rfl, rfl, rfl, rfl, good⟩ := sketch_valid canonical_counts valid
      obtain ⟨k, rfl⟩ := natural validLimit
      obtain ⟨fs, perm, order, top⟩ := MisraGriesProof.top_returns (size := n) (total := t)
        (error := e) good.distinct k
      simp only [sketch_eq, MisraGriesProof.ok_bind, top, listed_returns] at missing
      have none : EntriesProof.find (fs.take k) item = none := by
        cases found : EntriesProof.find (fs.take k) item with
        | none => rfl
        | some _ => simp [found, Erlang.erlang.«not/1»] at missing
      unfold «nothing_left_out_is_higher:ensures/6»
      simp only [sketch_eq, MisraGriesProof.ok_bind, top, MisraGriesProof.estimate_returns]
      exact at_least_returns _ _ (left_out good.distinct perm order k none)
      """

    law adding_keeps_counts_right(size, counts, total, error, other, amount, item, count),
      requires:
        sketch?(size, counts, total, error) and item?(other) and natural?(amount) and
          total + amount <= @max and natural?(count) and
          right?(sketch(size, counts, total, error), item, count),
      ensures:
        right?(
          MisraGries.add(sketch(size, counts, total, error), other, amount),
          item,
          if(other === item, do: count + amount, else: count)
        ),
      proof: ~LEAN"""
      obtain ⟨front, before⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨front, validCount⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨front, validTotal⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨front, validAmount⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨valid, validItem⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, es, t, e, rfl, rfl, rfl, rfl, good⟩ := sketch_valid canonical_counts valid
      obtain ⟨m, rfl⟩ := natural validAmount
      obtain ⟨c, rfl⟩ := natural validCount
      obtain ⟨fs, e', added, _, follows⟩ := MisraGriesProof.add_returns good
        (item_valid validItem) (under_valid validTotal)
      simp only [sketch_eq, MisraGriesProof.ok_bind, right_returns] at before
      have right : EntriesProof.look es item ≤ c ∧ c ≤ EntriesProof.look es item + e := by
        apply Classical.byContradiction; intro wrong; simp [wrong] at before
      have now := follows item
      simp only at now
      unfold «adding_keeps_counts_right:ensures/8»
      simp only [sketch_eq, MisraGriesProof.ok_bind, added, same_returns]
      by_cases same : EntriesProof.Same other item
      · have more : (c : Int) + m = ((c + m : Nat) : Int) := by omega
        rw [ite_eq_left same.symm] at now
        have after : EntriesProof.look fs item ≤ c + m ∧
            c + m ≤ EntriesProof.look fs item + e' := by omega
        rw [ite_eq_left same]
        simp only [Lynx.Term.true, Erlang.erlang.«+/2_integers», more, MisraGriesProof.ok_bind,
          right_returns, after, and_self, ite_true]
      · have other' : ¬ EntriesProof.Same item other := fun h => same h.symm
        rw [ite_eq_right other'] at now
        have after : EntriesProof.look fs item ≤ c ∧ c ≤ EntriesProof.look fs item + e' := by
          omega
        rw [ite_eq_right same]
        simp only [Lynx.Term.false, pure, Except.pure, MisraGriesProof.ok_bind, right_returns,
          after, and_self, ite_true]
      """

    law merging_keeps_counts_right(
          size,
          a,
          total_a,
          error_a,
          count_a,
          b,
          total_b,
          error_b,
          count_b,
          item
        ),
        requires:
          sketch?(size, a, total_a, error_a) and sketch?(size, b, total_b, error_b) and
            total_a + total_b <= @max and natural?(count_a) and natural?(count_b) and
            right?(sketch(size, a, total_a, error_a), item, count_a) and
            right?(sketch(size, b, total_b, error_b), item, count_b),
        ensures:
          right?(
            MisraGries.merge(
              sketch(size, a, total_a, error_a),
              sketch(size, b, total_b, error_b)
            ),
            item,
            count_a + count_b
          ),
        proof: ~LEAN"""
        obtain ⟨front, beforeB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
        obtain ⟨front, beforeA⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
        obtain ⟨front, validB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
        obtain ⟨front, validA⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
        obtain ⟨n, es, fs, t, e, t', e', rfl, rfl, rfl, rfl, rfl, rfl, rfl, goodA, goodB, under⟩ :=
          two_sketches canonical_a canonical_b front
        obtain ⟨c, rfl⟩ := natural validA
        obtain ⟨d, rfl⟩ := natural validB
        obtain ⟨fs', gs, _, _, merged, _, looks⟩ := MisraGriesProof.merge_returns goodA goodB under
        simp only [sketch_eq, MisraGriesProof.ok_bind, right_returns] at beforeA beforeB
        have rightA : EntriesProof.look es item ≤ c ∧ c ≤ EntriesProof.look es item + e := by
          apply Classical.byContradiction; intro wrong; simp [wrong] at beforeA
        have rightB : EntriesProof.look fs item ≤ d ∧ d ≤ EntriesProof.look fs item + e' := by
          apply Classical.byContradiction; intro wrong; simp [wrong] at beforeB
        have now := looks item
        have both : (c : Int) + d = ((c + d : Nat) : Int) := by omega
        generalize EntriesProof.cutOf n ((EntriesProof.bumpAll es fs').map Prod.snd) = cut at *
        have after : EntriesProof.look gs item ≤ c + d ∧
            c + d ≤ EntriesProof.look gs item + (e + e' + cut) := by omega
        unfold «merging_keeps_counts_right:ensures/10»
        simp only [sketch_eq, MisraGriesProof.ok_bind, merged, Erlang.erlang.«+/2_integers», both,
          right_returns, after, and_self, ite_true]
        """

    law merging_adds_the_totals(size, a, total_a, error_a, b, total_b, error_b),
      requires:
        sketch?(size, a, total_a, error_a) and sketch?(size, b, total_b, error_b) and
          total_a + total_b <= @max,
      ensures:
        MisraGries.total(
          MisraGries.merge(sketch(size, a, total_a, error_a), sketch(size, b, total_b, error_b))
        ) === total_a + total_b,
      proof: ~LEAN"""
      obtain ⟨n, es, fs, t, e, t', e', rfl, rfl, rfl, rfl, rfl, rfl, rfl, goodA, goodB, under⟩ :=
        two_sketches canonical_a canonical_b requires
      obtain ⟨_, _, _, _, merged, _, _⟩ := MisraGriesProof.merge_returns goodA goodB under
      have both : (t : Int) + t' = ((t + t' : Nat) : Int) := by omega
      unfold «merging_adds_the_totals:ensures/7»
      simp only [sketch_eq, MisraGriesProof.ok_bind, merged, MisraGriesProof.total_returns,
        Erlang.erlang.«+/2_integers», both, Erlang.erlang.«=:=/2_self»]
      """

    law merge_commutes(size, a, total_a, error_a, b, total_b, error_b),
      requires:
        sketch?(size, a, total_a, error_a) and sketch?(size, b, total_b, error_b) and
          total_a + total_b <= @max,
      ensures:
        MisraGries.merge(sketch(size, a, total_a, error_a), sketch(size, b, total_b, error_b)) ===
          MisraGries.merge(sketch(size, b, total_b, error_b), sketch(size, a, total_a, error_a)),
      proof: ~LEAN"""
      obtain ⟨n, es, fs, t, e, t', e', rfl, rfl, rfl, rfl, rfl, rfl, rfl, goodA, goodB, under⟩ :=
        two_sketches canonical_a canonical_b requires
      obtain ⟨gs, hs, _, one, other, distinct, perm⟩ :=
        MisraGriesProof.merge_either_way goodA goodB under
      unfold «merge_commutes:ensures/7»
      simp only [sketch_eq, MisraGriesProof.ok_bind, one, other,
        MisraGriesProof.sketches_equal distinct perm]
      """

    law merging_an_empty_sketch_changes_nothing(size, counts, total, error),
      requires: sketch?(size, counts, total, error),
      ensures:
        MisraGries.merge(sketch(size, counts, total, error), MisraGries.new(size)) ===
          sketch(size, counts, total, error),
      proof: ~LEAN"""
      obtain ⟨n, es, t, e, rfl, rfl, rfl, rfl, good⟩ := sketch_valid canonical_counts requires
      have under := good.under
      obtain ⟨fs, gs, permF, permG, merged, _, _⟩ := MisraGriesProof.merge_returns good
        (MisraGriesProof.new_good good.some good.most) (by omega)
      obtain rfl : fs = [] := List.Perm.eq_nil permF
      have kept : EntriesProof.cutOf n (es.map Prod.snd) = 0 := by
        simp [EntriesProof.cutOf, good.few]
      simp only [EntriesProof.bumpAll, EntriesProof.cutBack, kept, Nat.add_zero,
        EntriesProof.lowered_zero fun e mem => (good.counters e mem).2] at merged permG
      unfold «merging_an_empty_sketch_changes_nothing:ensures/4»
      simp only [sketch_eq, MisraGriesProof.new_returns good.some good.most,
        MisraGriesProof.ok_bind, merged]
      exact MisraGriesProof.sketches_equal (good.distinct.perm permG) permG.symm
      """

    law new_is_valid(size),
      requires: size?(size),
      ensures: MisraGries.valid?(MisraGries.new(size)),
      proof: ~LEAN"""
      obtain ⟨n, rfl, some, most⟩ := size_valid requires
      unfold «new_is_valid:ensures/1»
      simp only [MisraGriesProof.new_returns some most, MisraGriesProof.ok_bind]
      exact MisraGriesProof.valid_of_good (MisraGriesProof.new_good some most)
      """

    law add_stays_valid(size, counts, total, error, item, amount),
      requires:
        sketch?(size, counts, total, error) and item?(item) and natural?(amount) and
          total + amount <= @max,
      ensures:
        MisraGries.valid?(MisraGries.add(sketch(size, counts, total, error), item, amount)),
      proof: ~LEAN"""
      obtain ⟨front, validTotal⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨front, validAmount⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨valid, validItem⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, es, t, e, rfl, rfl, rfl, rfl, good⟩ := sketch_valid canonical_counts valid
      obtain ⟨m, rfl⟩ := natural validAmount
      obtain ⟨fs, e', added, good', _⟩ := MisraGriesProof.add_returns good
        (item_valid validItem) (under_valid validTotal)
      unfold «add_stays_valid:ensures/6»
      simp only [sketch_eq, MisraGriesProof.ok_bind, added]
      exact MisraGriesProof.valid_of_good good'
      """

    law merge_stays_valid(size, a, total_a, error_a, b, total_b, error_b),
      requires:
        sketch?(size, a, total_a, error_a) and sketch?(size, b, total_b, error_b) and
          total_a + total_b <= @max,
      ensures:
        MisraGries.valid?(
          MisraGries.merge(sketch(size, a, total_a, error_a), sketch(size, b, total_b, error_b))
        ),
      proof: ~LEAN"""
      obtain ⟨n, es, fs, t, e, t', e', rfl, rfl, rfl, rfl, rfl, rfl, rfl, goodA, goodB, under⟩ :=
        two_sketches canonical_a canonical_b requires
      obtain ⟨_, _, _, _, merged, good, _⟩ := MisraGriesProof.merge_returns goodA goodB under
      unfold «merge_stays_valid:ensures/7»
      simp only [sketch_eq, MisraGriesProof.ok_bind, merged]
      exact MisraGriesProof.valid_of_good good
      """
  end
end
