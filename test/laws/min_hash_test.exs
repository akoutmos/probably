defmodule Probably.MinHashLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import Probably.LawHelpers
  alias Probably.{Blocks, MinHash}

  defp from_list(slots, items), do: MinHash.add_all(MinHash.new(slots), items)

  defp slots?(slots), do: is_integer(slots) and slots >= 1 and slots <= 65_536

  defp sketch(slots, tree), do: %MinHash{slots: slots, tree: tree}
  defp sketch?(slots, tree), do: MinHash.valid?(sketch(slots, tree))

  defp same_items?(xs, ys), do: subset?(xs, ys) and subset?(ys, xs)

  defp fraction?(similarity), do: similarity >= 0.0 and similarity <= 1.0

  # What a MinHash sketch is: every item belongs to one slot, which holds the
  # highest value of its items, or zero without any. The similarity is the number
  # of slots that are the same, divided by the number that are not empty in both,
  # or 1.0 if there are none.
  # This is `MinHash` without trees or blocks.
  defp simple_similarity(slots, xs, ys) do
    slots = round_up(slots)

    case compare(slots, slots, xs, ys) do
      {same, same} -> 1.0
      {same, used} -> same / used
    end
  end

  defp round_up(slots), do: div(slots + 15, 16) * 16

  # For the first `left` slots.
  defp compare(0, _slots, _xs, _ys), do: {0, 0}

  defp compare(left, slots, xs, ys) do
    {same, used} = compare(left - 1, slots, xs, ys)
    x = highest(slots, left - 1, xs)
    y = highest(slots, left - 1, ys)

    cond do
      x == 0 and y == 0 -> {same, used}
      x == y -> {same + 1, used + 1}
      true -> {same, used + 1}
    end
  end

  defp highest(_slots, _slot, []), do: 0

  defp highest(slots, slot, [item | items]) do
    hash = Probably.Hash.hash(item)
    others = highest(slots, slot, items)
    if rem(hash, slots) == slot, do: max(others, div(hash, slots) + 1), else: others
  end

  defp value(%MinHash{slots: slots, tree: tree}, slot),
    do: elem(Blocks.fetch(tree, div(slots, 16), div(slot, 16)), rem(slot, 16))

  defp slot?(slots, slot), do: is_integer(slot) and slot >= 0 and slot < round_up(slots)

  laws "MinHash" do
    postlude [
      "blocks/lemmas",
      "blocks/changes",
      "hashes/lemmas",
      "items/lemmas",
      "subsets/lemmas",
      "min_hash/lemmas",
      "min_hash/postlude"
    ]

    # Reached only when the numbers of slots differ, which the laws rule out.
    cutoff(&ArgumentError.exception/1)

    termination_suffix &Blocks.empty/2, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.fetch_node/3, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.store_node/4, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.merge_node/4, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.merge_nodes/4, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.compare_node/4, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.compare_nodes/4, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.valid_node?/3, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.valid_nodes?/3, ~LEAN"partial_fixpoint"
    termination_suffix &__MODULE__.compare/4, ~LEAN"partial_fixpoint"

    law slots_hold_the_highest_value(slots, items, slot),
      requires: slots?(slots) and proper_list?(items) and slot?(slots, slot),
      ensures: value(from_list(slots, items), slot) === highest(round_up(slots), slot, items),
      proof: ~LEAN"""
      obtain ⟨front, validSlot⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨validSlots, validItems⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨m, a, rfl, some, most, rounded, size⟩ := slots_valid validSlots
      obtain ⟨items, rfl⟩ := ItemsProof.proper_list validItems
      obtain ⟨s, rfl, within⟩ := slot_valid rounded validSlot
      unfold «slots_hold_the_highest_value:ensures/3»
      simp only [from_list_returns some most rounded size, BlocksProof.ok_bind,
        value_returns size within, round_up_returns rounded, highest_returns size.some, marks_at,
        Erlang.erlang.«=:=/2_self»]
      """

    law similarity_is_the_share_of_equal_slots(slots, xs, ys),
      requires: slots?(slots) and proper_list?(xs) and proper_list?(ys),
      ensures:
        MinHash.similarity(from_list(slots, xs), from_list(slots, ys)) ===
          simple_similarity(slots, xs, ys),
      proof: ~LEAN"""
      obtain ⟨m, a, left, right, rfl, rfl, rfl, some, most, rounded, size⟩ := inputs requires
      obtain ⟨q, is, _⟩ := MinHashProof.share
        (MinHashProof.count_part (MinHashProof.listMarks a left) (MinHashProof.listMarks a right) a)
        (MinHashProof.count_small _ _ size)
      unfold «similarity_is_the_share_of_equal_slots:ensures/3»
      simp only [from_list_returns some most rounded size, BlocksProof.ok_bind,
        MinHashProof.similarity_returns size _ _ is, simple_returns size rounded _ _ is,
        Erlang.erlang.«=:=/2_self»]
      """

    law same_items_make_the_same_sketch(slots, xs, ys),
      requires: slots?(slots) and proper_list?(xs) and proper_list?(ys) and same_items?(xs, ys),
      ensures: from_list(slots, xs) === from_list(slots, ys),
      proof: ~LEAN"""
      obtain ⟨front, same⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨m, a, left, right, rfl, rfl, rfl, some, most, rounded, size⟩ := inputs front
      unfold «same_items_make_the_same_sketch:ensures/3»
      simp only [from_list_returns some most rounded size, BlocksProof.ok_bind,
        same_marks a canonical_xs canonical_ys same, Erlang.erlang.«=:=/2_self»]
      """

    law a_sketch_is_fully_similar_to_itself(slots, tree),
      requires: sketch?(slots, tree),
      ensures: MinHash.similarity(sketch(slots, tree), sketch(slots, tree)) === 1.0,
      proof: ~LEAN"""
      obtain ⟨n, w, rfl, rfl, size, good⟩ := sketch_valid requires
      have is : MinHashProof.Share (MinHashProof.count MinHashProof.same w w 0 n)
          (MinHashProof.count MinHashProof.used w w 0 n) MinHashProof.one := by
        have equal : MinHashProof.count MinHashProof.same w w 0 n =
            MinHashProof.count MinHashProof.used w w 0 n := by
          simp only [MinHashProof.count, MinHashProof.same_self]
        simp [MinHashProof.Share, equal]
      unfold «a_sketch_is_fully_similar_to_itself:ensures/2»
      simp only [sketch_eq, BlocksProof.ok_bind, MinHashProof.similarity_returns size _ _ is]
      exact Erlang.erlang.«=:=/2_self» _
      """

    law similarity_goes_both_ways(slots, a, b),
      requires: sketch?(slots, a) and sketch?(slots, b),
      ensures:
        MinHash.similarity(sketch(slots, a), sketch(slots, b)) ===
          MinHash.similarity(sketch(slots, b), sketch(slots, a)),
      proof: ~LEAN"""
      obtain ⟨n, w, v, rfl, rfl, rfl, size, goodW, goodV⟩ := two_sketches requires
      obtain ⟨q, is, _⟩ := MinHashProof.share (MinHashProof.count_part w v n)
        (MinHashProof.count_small w v size)
      have back : MinHashProof.Share (MinHashProof.count MinHashProof.same v w 0 n)
          (MinHashProof.count MinHashProof.used v w 0 n) q := by
        rw [MinHashProof.count_comm MinHashProof.same_comm,
          MinHashProof.count_comm MinHashProof.used_comm]
        exact is
      unfold «similarity_goes_both_ways:ensures/3»
      simp only [sketch_eq, BlocksProof.ok_bind, MinHashProof.similarity_returns size _ _ is,
        MinHashProof.similarity_returns size _ _ back, Erlang.erlang.«=:=/2_self»]
      """

    law similarity_is_between_zero_and_one(slots, a, b),
      requires: sketch?(slots, a) and sketch?(slots, b),
      ensures: fraction?(MinHash.similarity(sketch(slots, a), sketch(slots, b))),
      proof: ~LEAN"""
      obtain ⟨n, w, v, rfl, rfl, rfl, size, goodW, goodV⟩ := two_sketches requires
      obtain ⟨q, is, low, high⟩ := MinHashProof.share (MinHashProof.count_part w v n)
        (MinHashProof.count_small w v size)
      rw [← MinHashProof.zero_is] at low
      rw [← MinHashProof.one_is] at high
      unfold «similarity_is_between_zero_and_one:ensures/3»
      simp only [sketch_eq, BlocksProof.ok_bind, MinHashProof.similarity_returns size _ _ is]
      unfold «fraction?/1»
      rw [Erlang.erlang.«>=/2_eq», MinHashProof.fraction_le low, MinHashProof.fraction_le high]
      rfl
      """

    law sharding_is_exact(slots, xs, ys),
      requires: slots?(slots) and proper_list?(xs) and proper_list?(ys),
      ensures:
        MinHash.merge(from_list(slots, xs), from_list(slots, ys)) === from_list(slots, xs ++ ys),
      proof: ~LEAN"""
      obtain ⟨m, a, left, right, rfl, rfl, rfl, some, most, rounded, size⟩ := inputs requires
      unfold «sharding_is_exact:ensures/3»
      simp only [from_list_returns some most rounded size, BlocksProof.ok_bind,
        MinHashProof.merge_returns size, Erlang.erlang.«++/2_lists»,
        MinHashProof.listMarks_append, Erlang.erlang.«=:=/2_self»]
      """

    law order_is_irrelevant(slots, xs, ys),
      requires: slots?(slots) and proper_list?(xs) and proper_list?(ys),
      ensures: from_list(slots, xs ++ ys) === from_list(slots, ys ++ xs),
      proof: ~LEAN"""
      obtain ⟨m, a, left, right, rfl, rfl, rfl, some, most, rounded, size⟩ := inputs requires
      unfold «order_is_irrelevant:ensures/3»
      simp only [from_list_returns some most rounded size, BlocksProof.ok_bind,
        Erlang.erlang.«++/2_lists», MinHashProof.listMarks_append]
      rw [MinHashProof.join_comm]
      exact Erlang.erlang.«=:=/2_self» _
      """

    law adding_twice_changes_nothing(slots, tree, item),
      requires: sketch?(slots, tree),
      ensures:
        MinHash.add(MinHash.add(sketch(slots, tree), item), item) ===
          MinHash.add(sketch(slots, tree), item),
      proof: ~LEAN"""
      obtain ⟨n, w, rfl, rfl, size, good⟩ := sketch_valid requires
      unfold «adding_twice_changes_nothing:ensures/3»
      simp only [sketch_eq, BlocksProof.ok_bind, MinHashProof.add_returns size,
        MinHashProof.join_assoc, MinHashProof.join_self, Erlang.erlang.«=:=/2_self»]
      """

    law merge_commutes(slots, a, b),
      requires: sketch?(slots, a) and sketch?(slots, b),
      ensures:
        MinHash.merge(sketch(slots, a), sketch(slots, b)) ===
          MinHash.merge(sketch(slots, b), sketch(slots, a)),
      proof: ~LEAN"""
      obtain ⟨n, w, v, rfl, rfl, rfl, size, goodW, goodV⟩ := two_sketches requires
      unfold «merge_commutes:ensures/3»
      simp only [sketch_eq, BlocksProof.ok_bind, MinHashProof.merge_returns size]
      rw [MinHashProof.join_comm]
      exact Erlang.erlang.«=:=/2_self» _
      """

    law merge_associates(slots, a, b, c),
      requires: sketch?(slots, a) and sketch?(slots, b) and sketch?(slots, c),
      ensures:
        MinHash.merge(MinHash.merge(sketch(slots, a), sketch(slots, b)), sketch(slots, c)) ===
          MinHash.merge(sketch(slots, a), MinHash.merge(sketch(slots, b), sketch(slots, c))),
      proof: ~LEAN"""
      obtain ⟨front, validC⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨n, w, v, rfl, rfl, rfl, size, _, _⟩ := two_sketches front
      obtain ⟨u, rfl, _⟩ := another validC
      unfold «merge_associates:ensures/4»
      simp only [sketch_eq, BlocksProof.ok_bind, MinHashProof.merge_returns size,
        MinHashProof.join_assoc, Erlang.erlang.«=:=/2_self»]
      """

    law merge_is_idempotent(slots, a),
      requires: sketch?(slots, a),
      ensures: MinHash.merge(sketch(slots, a), sketch(slots, a)) === sketch(slots, a),
      proof: ~LEAN"""
      obtain ⟨n, w, rfl, rfl, size, good⟩ := sketch_valid requires
      unfold «merge_is_idempotent:ensures/2»
      simp only [sketch_eq, BlocksProof.ok_bind, MinHashProof.merge_returns size,
        MinHashProof.join_self, Erlang.erlang.«=:=/2_self»]
      """

    law new_is_valid(slots),
      requires: slots?(slots),
      ensures: MinHash.valid?(MinHash.new(slots)),
      proof: ~LEAN"""
      obtain ⟨m, a, rfl, some, most, rounded, size⟩ := slots_valid requires
      unfold «new_is_valid:ensures/1»
      simp only [MinHashProof.new_returns some most rounded, BlocksProof.ok_bind]
      exact MinHashProof.valid_of_good size BlocksProof.noBits_good
      """

    law add_stays_valid(slots, tree, item),
      requires: sketch?(slots, tree),
      ensures: MinHash.valid?(MinHash.add(sketch(slots, tree), item)),
      proof: ~LEAN"""
      obtain ⟨n, w, rfl, rfl, size, good⟩ := sketch_valid requires
      unfold «add_stays_valid:ensures/3»
      simp only [sketch_eq, BlocksProof.ok_bind, MinHashProof.add_returns size]
      exact MinHashProof.valid_of_good size
        (MinHashProof.join_good good (MinHashProof.item_good size item))
      """

    law merge_stays_valid(slots, a, b),
      requires: sketch?(slots, a) and sketch?(slots, b),
      ensures: MinHash.valid?(MinHash.merge(sketch(slots, a), sketch(slots, b))),
      proof: ~LEAN"""
      obtain ⟨n, w, v, rfl, rfl, rfl, size, goodW, goodV⟩ := two_sketches requires
      unfold «merge_stays_valid:ensures/3»
      simp only [sketch_eq, BlocksProof.ok_bind, MinHashProof.merge_returns size]
      exact MinHashProof.valid_of_good size (MinHashProof.join_good goodW goodV)
      """
  end
end
