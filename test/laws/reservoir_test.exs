defmodule Probably.ReservoirLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Probably.Reservoir

  # Totals stop here.
  @max 72_057_594_037_927_935

  # A draw is an item with the random number it gets.
  defp from_draws(size, draws), do: add_draws(Reservoir.new(size), draws)

  defp add_draws(sketch, []), do: sketch

  defp add_draws(sketch, [{item, random} | draws]),
    do: add_draws(Reservoir.add_random(sketch, item, random), draws)

  defp size?(size), do: is_integer(size) and size >= 1 and size <= 10_000

  defp draws?([{item, random} | draws]), do: item?(item) and random?(random) and draws?(draws)
  defp draws?([]), do: true
  defp draws?(_), do: false

  defp random?(random),
    do: is_integer(random) and random >= 0 and random < 288_230_376_151_711_744

  defp item?(item) when is_integer(item),
    do: item >= -9_223_372_036_854_775_808 and item < 9_223_372_036_854_775_808

  defp item?(item) when is_binary(item), do: byte_size(item) <= 65_535
  defp item?(_), do: false

  defp sketch(size, total, count, entries),
    do: %Reservoir{size: size, total: total, count: count, entries: entries}

  defp sketch?(size, total, count, entries),
    do: Reservoir.valid?(sketch(size, total, count, entries))

  # What a reservoir is: of all draws, without the same one twice, the items with
  # the lowest numbers. Items with the same number are in term order.
  defp lowest(draws, size), do: first(:lists.usort(by_number(draws)), size)

  defp by_number([{item, random} | draws]), do: [{random, item} | by_number(draws)]
  defp by_number([]), do: []

  defp first([{_random, item} | entries], size) when size > 0,
    do: [item | first(entries, size - 1)]

  defp first(_entries, _size), do: []

  laws "Reservoir" do
    postlude ["kept/lemmas", "sorted/lemmas", "reservoir/lemmas", "reservoir/postlude"]

    # Reached only for items and sizes that the laws rule out.
    cutoff(&ArgumentError.exception/1)
    termination_suffix &Reservoir.join/2, ~LEAN"partial_fixpoint"

    law the_items_with_the_lowest_numbers_are_kept(size, draws),
      requires: size?(size) and draws?(draws),
      ensures: Reservoir.sample(from_draws(size, draws)) === lowest(draws, size),
      proof: ~LEAN"""
      open ReservoirProof in
      obtain ⟨validSize, validDraws⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨n, rfl, some, most⟩ := size_valid validSize
      obtain ⟨ds, rfl, all⟩ := draws_valid validDraws
      obtain ⟨made, _⟩ := from_draws_returns some most all
      unfold «the_items_with_the_lowest_numbers_are_kept:ensures/2»
      simp only [made, ok_bind, sample_returns, lowest_items all, Erlang.erlang.«=:=/2_self»]
      """

    law the_total_is_exact(size, draws),
      requires: size?(size) and draws?(draws) and length(draws) <= @max,
      ensures: Reservoir.total(from_draws(size, draws)) === length(draws),
      proof: ~LEAN"""
      open ReservoirProof in
      obtain ⟨front, short⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨validSize, validDraws⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, rfl, some, most⟩ := size_valid validSize
      obtain ⟨ds, rfl, all⟩ := draws_valid validDraws
      obtain ⟨made, _⟩ := from_draws_returns some most all
      have exact : cap ds.length = ds.length := by
        simp only [draws_length, ok_bind, Erlang.erlang.«=</2_integers»] at short
        have : (ds.length : Int) ≤ 72057594037927935 := by
          apply Classical.byContradiction; intro long; simp [long] at short
        unfold cap; omega
      unfold «the_total_is_exact:ensures/2»
      simp only [made, exact, ok_bind, total_returns, draws_length, Erlang.erlang.«=:=/2_self»]
      """

    law sharding_is_exact(size, left, right),
      requires: size?(size) and draws?(left) and draws?(right),
      ensures:
        Reservoir.merge(from_draws(size, left), from_draws(size, right)) ===
          from_draws(size, left ++ right),
      proof: ~LEAN"""
      open ReservoirProof in
      obtain ⟨n, ds, es, rfl, rfl, rfl, some, most, allD, allE⟩ := inputs requires
      obtain ⟨madeD, goodD⟩ := from_draws_returns some most allD
      obtain ⟨madeE, goodE⟩ := from_draws_returns some most allE
      obtain ⟨both, _⟩ := from_draws_returns some most (allD.append allE)
      obtain ⟨merged, _⟩ := merge_returns goodD goodE
      rw [lowest_join_left n (Ranked.gather allD) ((Ranked.gather allE).lowest n),
        lowest_join_right n (Ranked.gather allD) (Ranked.gather allE), cap_cap, cap_cap',
        ← gather_append allD allE, ← List.length_append] at merged
      unfold «sharding_is_exact:ensures/3»
      simp only [madeD, madeE, ok_bind, merged, draws_append, both, Erlang.erlang.«=:=/2_self»]
      """

    law order_is_irrelevant(size, left, right),
      requires: size?(size) and draws?(left) and draws?(right),
      ensures: from_draws(size, left ++ right) === from_draws(size, right ++ left),
      proof: ~LEAN"""
      open ReservoirProof in
      obtain ⟨n, ds, es, rfl, rfl, rfl, some, most, allD, allE⟩ := inputs requires
      obtain ⟨one, _⟩ := from_draws_returns some most (allD.append allE)
      obtain ⟨other, _⟩ := from_draws_returns some most (allE.append allD)
      rw [gather_append allE allD, join_comm (Ranked.gather allE) (Ranked.gather allD),
        ← gather_append allD allE, List.length_append, Nat.add_comm, ← List.length_append] at other
      unfold «order_is_irrelevant:ensures/3»
      simp only [draws_append, ok_bind, one, other, Erlang.erlang.«=:=/2_self»]
      """

    law merge_commutes(size, total_a, count_a, a, total_b, count_b, b),
      requires: sketch?(size, total_a, count_a, a) and sketch?(size, total_b, count_b, b),
      ensures:
        Reservoir.merge(sketch(size, total_a, count_a, a), sketch(size, total_b, count_b, b)) ===
          Reservoir.merge(sketch(size, total_b, count_b, b), sketch(size, total_a, count_a, a)),
      proof: ~LEAN"""
      open ReservoirProof in
      obtain ⟨n, t, u, es, fs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, goodE, goodF⟩ :=
        two_sketches requires
      obtain ⟨one, _⟩ := merge_returns goodE goodF
      obtain ⟨other, _⟩ := merge_returns goodF goodE
      rw [join_comm goodF.ranked goodE.ranked, Nat.add_comm] at other
      unfold «merge_commutes:ensures/7»
      simp only [sketch_eq, ok_bind, one, other, Erlang.erlang.«=:=/2_self»]
      """

    law merge_associates(
          size,
          total_a,
          count_a,
          a,
          total_b,
          count_b,
          b,
          total_c,
          count_c,
          c
        ),
        requires:
          sketch?(size, total_a, count_a, a) and sketch?(size, total_b, count_b, b) and
            sketch?(size, total_c, count_c, c),
        ensures:
          Reservoir.merge(
            Reservoir.merge(
              sketch(size, total_a, count_a, a),
              sketch(size, total_b, count_b, b)
            ),
            sketch(size, total_c, count_c, c)
          ) ===
            Reservoir.merge(
              sketch(size, total_a, count_a, a),
              Reservoir.merge(
                sketch(size, total_b, count_b, b),
                sketch(size, total_c, count_c, c)
              )
            ),
        proof: ~LEAN"""
        open ReservoirProof in
        obtain ⟨front, validC⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
        obtain ⟨n, t, u, es, fs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, goodE, goodF⟩ :=
          two_sketches front
        obtain ⟨m, v, gs, same, rfl, rfl, rfl, goodG⟩ := sketch_valid validC
        injection same with same
        obtain rfl : n = m := by omega
        obtain ⟨first, good⟩ := merge_returns goodE goodF
        obtain ⟨left, _⟩ := merge_returns good goodG
        obtain ⟨second, good'⟩ := merge_returns goodF goodG
        obtain ⟨right, _⟩ := merge_returns goodE good'
        rw [cap_cap, lowest_join_left n (goodE.ranked.join goodF.ranked) goodG.ranked,
          join_assoc goodE.ranked goodF.ranked goodG.ranked, Nat.add_assoc] at left
        rw [cap_cap', lowest_join_right n goodE.ranked (goodF.ranked.join goodG.ranked)] at right
        unfold «merge_associates:ensures/10»
        simp only [sketch_eq, ok_bind, first, left, second, right, Erlang.erlang.«=:=/2_self»]
        """

    law merging_again_keeps_the_sample(size, total_a, count_a, a, total_b, count_b, b),
      requires: sketch?(size, total_a, count_a, a) and sketch?(size, total_b, count_b, b),
      ensures:
        Reservoir.sample(
          Reservoir.merge(
            Reservoir.merge(
              sketch(size, total_a, count_a, a),
              sketch(size, total_b, count_b, b)
            ),
            sketch(size, total_b, count_b, b)
          )
        ) ===
          Reservoir.sample(
            Reservoir.merge(
              sketch(size, total_a, count_a, a),
              sketch(size, total_b, count_b, b)
            )
          ),
      proof: ~LEAN"""
      open ReservoirProof in
      obtain ⟨n, t, u, es, fs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, goodE, goodF⟩ :=
        two_sketches requires
      obtain ⟨once, good⟩ := merge_returns goodE goodF
      obtain ⟨twice, _⟩ := merge_returns good goodF
      rw [lowest_join_left n (goodE.ranked.join goodF.ranked) goodF.ranked,
        join_assoc goodE.ranked goodF.ranked goodF.ranked, join_self goodF.ranked] at twice
      unfold «merging_again_keeps_the_sample:ensures/7»
      simp only [sketch_eq, ok_bind, once, twice, sample_returns, Erlang.erlang.«=:=/2_self»]
      """

    law new_is_valid(size),
      requires: size?(size),
      ensures: Reservoir.valid?(Reservoir.new(size)),
      proof: ~LEAN"""
      open ReservoirProof in
      obtain ⟨n, rfl, some, most⟩ := size_valid requires
      obtain ⟨made, good⟩ := new_returns some most
      unfold «new_is_valid:ensures/1»
      simp only [made, ok_bind]
      exact valid_of_good good
      """

    law add_stays_valid(size, total, count, entries, item, random),
      requires: sketch?(size, total, count, entries) and item?(item) and random?(random),
      ensures:
        Reservoir.valid?(Reservoir.add_random(sketch(size, total, count, entries), item, random)),
      proof: ~LEAN"""
      open ReservoirProof in
      obtain ⟨front, validRandom⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨valid, validItem⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, t, es, rfl, rfl, rfl, rfl, good⟩ := sketch_valid valid
      obtain ⟨r, rfl, small⟩ := random_valid validRandom
      obtain ⟨added, good'⟩ := add_returns (d := (r, item)) good ⟨small, item_valid validItem⟩
      unfold «add_stays_valid:ensures/6»
      simp only [sketch_eq, ok_bind, added]
      exact valid_of_good good'
      """

    law merge_stays_valid(size, total_a, count_a, a, total_b, count_b, b),
      requires: sketch?(size, total_a, count_a, a) and sketch?(size, total_b, count_b, b),
      ensures:
        Reservoir.valid?(
          Reservoir.merge(sketch(size, total_a, count_a, a), sketch(size, total_b, count_b, b))
        ),
      proof: ~LEAN"""
      open ReservoirProof in
      obtain ⟨n, t, u, es, fs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, goodE, goodF⟩ :=
        two_sketches requires
      obtain ⟨merged, good⟩ := merge_returns goodE goodF
      unfold «merge_stays_valid:ensures/7»
      simp only [sketch_eq, ok_bind, merged]
      exact valid_of_good good
      """
  end
end
