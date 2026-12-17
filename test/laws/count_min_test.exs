defmodule Probably.CountMinLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import Probably.LawHelpers
  alias Probably.{Blocks, CountMin}

  # Past this a counter is full, so this is as high as estimates get.
  @max 72_057_594_037_927_935

  defp from_list(width, depth, items), do: CountMin.add_all(CountMin.sized(width, depth), items)

  defp size?(width, depth),
    do:
      is_integer(width) and width >= 1 and
        is_integer(depth) and depth >= 1 and depth <= 32 and
        div(width + 15, 16) * depth <= 33_554_432

  defp natural?(n), do: is_integer(n) and n >= 0

  defp sketch(width, depth, tree), do: %CountMin{width: width, depth: depth, tree: tree}
  defp sketch?(width, depth, tree), do: CountMin.valid?(sketch(width, depth, tree))

  defp occurrences([], _item), do: 0

  defp occurrences([other | items], item),
    do: if(other === item, do: 1 + occurrences(items, item), else: occurrences(items, item))

  # What a Count-Min sketch is: every item has a column in each row. An item's
  # estimate is the lowest, over all rows, of how many items that were added have
  # the same column there. This is `CountMin` without trees, blocks or counters.
  defp simple_estimate(width, depth, items, item) do
    width = div(width + 15, 16) * 16
    lowest(places(width, depth, item), all_places(width, depth, items), @max)
  end

  defp lowest([], _all, lowest), do: lowest

  defp lowest([place | places], all, lowest),
    do: lowest(places, all, min(times(all, place), lowest))

  defp times([], _place), do: 0

  defp times([places | all], place),
    do: if(has?(places, place), do: 1 + times(all, place), else: times(all, place))

  defp all_places(_width, _depth, []), do: []

  defp all_places(width, depth, [item | items]),
    do: [places(width, depth, item) | all_places(width, depth, items)]

  defp places(width, depth, item) do
    hash = Probably.Hash.hash(item)
    places_from(width, depth, rem(hash, 536_870_912), div(hash, 536_870_912))
  end

  defp places_from(_width, 0, _seed, _step), do: []

  defp places_from(width, rows, seed, step) do
    next = rem(seed * 331_804_573 + step, 536_870_912)
    [{rows - 1, div(seed * width, 536_870_912)} | places_from(width, rows - 1, next, step)]
  end

  laws "CountMin" do
    postlude [
      "blocks/lemmas",
      "blocks/changes",
      "hashes/lemmas",
      "items/lemmas",
      "pairs/lemmas",
      "count_min/lemmas",
      "count_min/postlude"
    ]

    # Reached only when two sizes differ, which the laws rule out.
    cutoff(&ArgumentError.exception/1)

    termination_suffix &Blocks.empty/2, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.fetch_node/3, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.store_node/4, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.merge_node/4, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.merge_nodes/4, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.valid_node?/3, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.valid_nodes?/3, ~LEAN"partial_fixpoint"
    termination_suffix &CountMin.raise_rows/7, ~LEAN"partial_fixpoint"
    termination_suffix &CountMin.lowest/7, ~LEAN"partial_fixpoint"
    termination_suffix &__MODULE__.places_from/4, ~LEAN"partial_fixpoint"

    law never_undercounts(width, depth, items, item),
      requires: size?(width, depth) and proper_list?(items),
      ensures:
        CountMin.estimate(from_list(width, depth, items), item) >=
          min(occurrences(items, item), @max),
      proof: ~LEAN"""
      obtain ⟨m, a, d, items, rfl, rfl, rfl, some, across, size⟩ := inputs requires
      obtain ⟨n, counted, below⟩ := occurrences_returns a d canonical_item items canonical_items
      have enough := least_occurrences size below
      have lower : min (n : Int) 72057594037927935 =
          ((min n 72057594037927935 : Nat) : Int) := by omega
      unfold «never_undercounts:ensures/4»
      simp only [BlocksProof.ok_bind, from_list_returns size some across, counted,
        CountMinProof.estimate_returns size, Erlang.erlang.«min/2_integers», lower,
        Erlang.erlang.«>=/2_integers», Int.ofNat_le, enough, ite_true]
      """

    law never_exceeds_the_total(width, depth, items, item),
      requires: size?(width, depth) and proper_list?(items),
      ensures: CountMin.estimate(from_list(width, depth, items), item) <= length(items),
      proof: ~LEAN"""
      obtain ⟨m, a, d, items, rfl, rfl, rfl, some, across, size⟩ := inputs requires
      unfold «never_exceeds_the_total:ensures/4»
      simp only [BlocksProof.ok_bind, from_list_returns size some across,
        CountMinProof.estimate_returns size, Erlang.erlang.«length/1_list»,
        Erlang.erlang.«=</2_integers», Int.ofNat_le, CountMinProof.least_total size, ite_true]
      """

    law estimates_are_the_lowest_count(width, depth, items, item),
      requires: size?(width, depth) and proper_list?(items),
      ensures:
        CountMin.estimate(from_list(width, depth, items), item) ===
          simple_estimate(width, depth, items, item),
      proof: ~LEAN"""
      obtain ⟨m, a, d, items, rfl, rfl, rfl, some, across, size⟩ := inputs requires
      unfold «estimates_are_the_lowest_count:ensures/4»
      simp only [BlocksProof.ok_bind, from_list_returns size some across,
        CountMinProof.estimate_returns size, simple_returns size across,
        Erlang.erlang.«=:=/2_self»]
      """

    law adding_raises_the_estimate_exactly(width, depth, tree, item, amount),
      requires: sketch?(width, depth, tree) and natural?(amount),
      ensures:
        CountMin.estimate(CountMin.add(sketch(width, depth, tree), item, amount), item) ===
          min(CountMin.estimate(sketch(width, depth, tree), item) + amount, @max),
      proof: ~LEAN"""
      obtain ⟨a, d, m, w, rfl, rfl, rfl, rfl, size, good⟩ := sketch_and_amount requires
      have lower : ∀ x : Nat, min ((x : Int) + m) 72057594037927935 =
          ((min (x + m) 72057594037927935 : Nat) : Int) := by intro x; omega
      unfold «adding_raises_the_estimate_exactly:ensures/5»
      simp only [sketch_eq, BlocksProof.ok_bind, CountMinProof.add_returns size good,
        CountMinProof.estimate_returns size, CountMinProof.least_added size,
        Erlang.erlang.«+/2_integers», Erlang.erlang.«min/2_integers», lower,
        Erlang.erlang.«=:=/2_self»]
      """

    law adding_others_never_lowers(width, depth, tree, other, amount, item),
      requires: sketch?(width, depth, tree) and natural?(amount),
      ensures:
        CountMin.estimate(CountMin.add(sketch(width, depth, tree), other, amount), item) >=
          CountMin.estimate(sketch(width, depth, tree), item),
      proof: ~LEAN"""
      obtain ⟨a, d, m, w, rfl, rfl, rfl, rfl, size, good⟩ := sketch_and_amount requires
      unfold «adding_others_never_lowers:ensures/6»
      simp only [sketch_eq, BlocksProof.ok_bind, CountMinProof.add_returns size good,
        CountMinProof.estimate_returns size, Erlang.erlang.«>=/2_integers», Int.ofNat_le,
        CountMinProof.least_grows good, ite_true]
      """

    law merging_never_undercounts(width, depth, a, b, item),
      requires: sketch?(width, depth, a) and sketch?(width, depth, b),
      ensures:
        CountMin.estimate(
          CountMin.merge(sketch(width, depth, a), sketch(width, depth, b)),
          item
        ) >=
          min(
            CountMin.estimate(sketch(width, depth, a), item) +
              CountMin.estimate(sketch(width, depth, b), item),
            @max
          ),
      proof: ~LEAN"""
      obtain ⟨a, d, w, v, rfl, rfl, rfl, rfl, size, _, _⟩ := two_sketches requires
      have enough := CountMinProof.least_merged a d w v item
      have lower : ∀ x y : Nat, min ((x : Int) + y) 72057594037927935 =
          ((min (x + y) 72057594037927935 : Nat) : Int) := by intro x y; omega
      unfold «merging_never_undercounts:ensures/5»
      simp only [sketch_eq, BlocksProof.ok_bind, CountMinProof.merge_returns size,
        CountMinProof.estimate_returns size, Erlang.erlang.«+/2_integers»,
        Erlang.erlang.«min/2_integers», lower, Erlang.erlang.«>=/2_integers», Int.ofNat_le,
        enough, ite_true]
      """

    law sharding_is_exact(width, depth, xs, ys),
      requires: size?(width, depth) and proper_list?(xs) and proper_list?(ys),
      ensures:
        CountMin.merge(from_list(width, depth, xs), from_list(width, depth, ys)) ===
          from_list(width, depth, xs ++ ys),
      proof: ~LEAN"""
      obtain ⟨front, validYs⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨m, a, d, left, rfl, rfl, rfl, some, across, size⟩ := inputs front
      obtain ⟨right, rfl⟩ := ItemsProof.proper_list validYs
      unfold «sharding_is_exact:ensures/4»
      simp only [BlocksProof.ok_bind, from_list_returns size some across,
        CountMinProof.merge_returns size, Erlang.erlang.«++/2_lists»,
        CountMinProof.listCounts_append, Erlang.erlang.«=:=/2_self»]
      """

    law order_is_irrelevant(width, depth, xs, ys),
      requires: size?(width, depth) and proper_list?(xs) and proper_list?(ys),
      ensures: from_list(width, depth, xs ++ ys) === from_list(width, depth, ys ++ xs),
      proof: ~LEAN"""
      obtain ⟨front, validYs⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨m, a, d, left, rfl, rfl, rfl, some, across, size⟩ := inputs front
      obtain ⟨right, rfl⟩ := ItemsProof.proper_list validYs
      unfold «order_is_irrelevant:ensures/4»
      simp only [BlocksProof.ok_bind, from_list_returns size some across,
        Erlang.erlang.«++/2_lists», CountMinProof.listCounts_append]
      rw [CountMinProof.sum_comm]
      exact Erlang.erlang.«=:=/2_self» _
      """

    law amounts_add_up(width, depth, tree, item, one, other),
      requires: sketch?(width, depth, tree) and natural?(one) and natural?(other),
      ensures:
        CountMin.add(CountMin.add(sketch(width, depth, tree), item, one), item, other) ===
          CountMin.add(sketch(width, depth, tree), item, one + other),
      proof: ~LEAN"""
      obtain ⟨front, validOther⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨a, d, m, w, rfl, rfl, rfl, rfl, size, good⟩ := sketch_and_amount front
      obtain ⟨n, rfl⟩ := natural validOther
      have total : (m : Int) + n = ((m + n : Nat) : Int) := by omega
      unfold «amounts_add_up:ensures/6»
      simp only [sketch_eq, BlocksProof.ok_bind, Erlang.erlang.«+/2_integers», total,
        CountMinProof.add_returns size good,
        CountMinProof.add_returns size (CountMinProof.sum_good _ _), counts_twice,
        Erlang.erlang.«=:=/2_self»]
      """

    law merge_commutes(width, depth, a, b),
      requires: sketch?(width, depth, a) and sketch?(width, depth, b),
      ensures:
        CountMin.merge(sketch(width, depth, a), sketch(width, depth, b)) ===
          CountMin.merge(sketch(width, depth, b), sketch(width, depth, a)),
      proof: ~LEAN"""
      obtain ⟨n, d, w, v, rfl, rfl, rfl, rfl, size, _, _⟩ := two_sketches requires
      unfold «merge_commutes:ensures/4»
      simp only [sketch_eq, BlocksProof.ok_bind, CountMinProof.merge_returns size]
      rw [CountMinProof.sum_comm]
      exact Erlang.erlang.«=:=/2_self» _
      """

    law merge_associates(width, depth, a, b, c),
      requires:
        sketch?(width, depth, a) and sketch?(width, depth, b) and sketch?(width, depth, c),
      ensures:
        CountMin.merge(
          CountMin.merge(sketch(width, depth, a), sketch(width, depth, b)),
          sketch(width, depth, c)
        ) ===
          CountMin.merge(
            sketch(width, depth, a),
            CountMin.merge(sketch(width, depth, b), sketch(width, depth, c))
          ),
      proof: ~LEAN"""
      obtain ⟨front, validC⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨n, d, w, v, rfl, rfl, rfl, rfl, size, _, _⟩ := two_sketches front
      obtain ⟨u, rfl, _⟩ := another validC
      unfold «merge_associates:ensures/5»
      simp only [sketch_eq, BlocksProof.ok_bind, CountMinProof.merge_returns size,
        CountMinProof.sum_assoc, Erlang.erlang.«=:=/2_self»]
      """

    law merging_an_empty_sketch_changes_nothing(width, depth, a),
      requires: sketch?(width, depth, a),
      ensures:
        CountMin.merge(sketch(width, depth, a), CountMin.sized(width, depth)) ===
          sketch(width, depth, a),
      proof: ~LEAN"""
      obtain ⟨n, d, w, rfl, rfl, rfl, size, good⟩ := sketch_valid requires
      have wide := size.wide
      unfold «merging_an_empty_sketch_changes_nothing:ensures/3»
      simp only [sketch_eq, BlocksProof.ok_bind,
        CountMinProof.sized_returns size (width := n * 16) (by omega) (by omega),
        CountMinProof.merge_returns size, CountMinProof.sum_none good,
        Erlang.erlang.«=:=/2_self»]
      """

    law new_is_valid(width, depth),
      requires: size?(width, depth),
      ensures: CountMin.valid?(CountMin.sized(width, depth)),
      proof: ~LEAN"""
      obtain ⟨m, a, d, rfl, rfl, some, across, size⟩ := size_valid requires
      unfold «new_is_valid:ensures/2»
      simp only [BlocksProof.ok_bind, CountMinProof.sized_returns size some across]
      exact CountMinProof.valid_of_good size BlocksProof.noBits_good
      """

    law add_stays_valid(width, depth, tree, item, amount),
      requires: sketch?(width, depth, tree) and natural?(amount),
      ensures: CountMin.valid?(CountMin.add(sketch(width, depth, tree), item, amount)),
      proof: ~LEAN"""
      obtain ⟨a, d, m, w, rfl, rfl, rfl, rfl, size, good⟩ := sketch_and_amount requires
      unfold «add_stays_valid:ensures/5»
      simp only [sketch_eq, BlocksProof.ok_bind, CountMinProof.add_returns size good]
      exact CountMinProof.valid_of_good size (CountMinProof.sum_good _ _)
      """

    law merge_stays_valid(width, depth, a, b),
      requires: sketch?(width, depth, a) and sketch?(width, depth, b),
      ensures: CountMin.valid?(CountMin.merge(sketch(width, depth, a), sketch(width, depth, b))),
      proof: ~LEAN"""
      obtain ⟨n, d, w, v, rfl, rfl, rfl, rfl, size, _, _⟩ := two_sketches requires
      unfold «merge_stays_valid:ensures/4»
      simp only [sketch_eq, BlocksProof.ok_bind, CountMinProof.merge_returns size]
      exact CountMinProof.valid_of_good size (CountMinProof.sum_good _ _)
      """
  end
end
