defmodule Probably.BloomLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Probably.Bloom

  defp from_list(blocks, hashes, items), do: Bloom.add_all(Bloom.sized(blocks, hashes), items)

  defp size?(blocks, hashes),
    do:
      is_integer(blocks) and blocks >= 1 and blocks <= 33_554_432 and
        is_integer(hashes) and hashes >= 1 and hashes <= 32

  defp proper_list?([_ | tail]), do: proper_list?(tail)
  defp proper_list?([]), do: true
  defp proper_list?(_), do: false

  defp filter(blocks, hashes, tree), do: %Bloom{blocks: blocks, hashes: hashes, tree: tree}
  defp filter?(blocks, hashes, tree), do: Bloom.valid?(filter(blocks, hashes, tree))

  # What a Bloom filter is: every item has some bits, and an item is a member when
  # each of its bits is one of an item that was added. This is `Bloom` without
  # trees, words or masks, only numbers of blocks and of bits within them.
  defp bits(blocks, hashes, item) do
    hash = Probably.Hash.hash(item)
    bits_from(rem(hash, blocks), div(hash, 536_870_912), hashes)
  end

  defp bits_from(_block, _seed, 0), do: []

  defp bits_from(block, seed, left) do
    next = rem(seed * 331_804_573 + 1, 536_870_912)
    [{block, div(seed * 896, 536_870_912)} | bits_from(block, next, left - 1)]
  end

  defp all_bits(_blocks, _hashes, []), do: []

  defp all_bits(blocks, hashes, [item | items]),
    do: bits(blocks, hashes, item) ++ all_bits(blocks, hashes, items)

  defp subset?([], _list), do: true
  defp subset?([bit | bits], list), do: has?(list, bit) and subset?(bits, list)

  defp has?([], _bit), do: false
  defp has?([bit | _], bit), do: true
  defp has?([_ | bits], bit), do: has?(bits, bit)

  laws "Bloom" do
    postlude ["bloom/lemmas", "bloom/postlude"]

    # Reached only when two sizes differ, which the laws rule out.
    cutoff(&ArgumentError.exception/1)

    termination_suffix &Bloom.empty/2, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.merge_node/3, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.merge_nodes/3, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.valid_node?/3, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.valid_nodes?/3, ~LEAN"partial_fixpoint"
    termination_suffix &__MODULE__.bits_from/3, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.fetch/3, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.store/4, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.all_set?/3, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.set_all/3, ~LEAN"partial_fixpoint"

    law no_false_negatives(blocks, hashes, before, item, later),
      requires: size?(blocks, hashes) and proper_list?(before) and proper_list?(later),
      ensures: Bloom.member?(from_list(blocks, hashes, before ++ [item | later]), item),
      proof: ~LEAN"""
      open BloomProof in
      obtain ⟨n, k, left, right, rfl, rfl, rfl, rfl, size⟩ := inputs requires
      have made := from_list_returns size (left ++ item :: right)
      have has : orBits (listBits n k (left ++ item :: right)) (itemBits n k item) =
          listBits n k (left ++ item :: right) := by
        rw [listBits_append, listBits]
        exact absorb _ _ _
      have member := member_of_bits size has
      unfold «no_false_negatives:ensures/5»
      simp only [append_cons, BloomProof.ok_bind, made, member]
      """

    law members_have_their_bits_set(blocks, hashes, items, item),
      requires: size?(blocks, hashes) and proper_list?(items),
      ensures:
        Bloom.member?(from_list(blocks, hashes, items), item) ===
          subset?(bits(blocks, hashes, item), all_bits(blocks, hashes, items)),
      proof: ~LEAN"""
      obtain ⟨validSize, proper⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨n, k, rfl, rfl, size⟩ := size_valid validSize
      obtain ⟨items, rfl⟩ := proper_list proper
      unfold «members_have_their_bits_set:ensures/4»
      simp only [BloomProof.ok_bind, from_list_returns size, member_agrees size,
        bits_returns size.some, all_bits_returns size.some, subset_returns,
        Erlang.erlang.«=:=/2_self»]
      """

    law adding_keeps_members(blocks, hashes, tree, item, other),
      requires:
        filter?(blocks, hashes, tree) and Bloom.member?(filter(blocks, hashes, tree), item),
      ensures: Bloom.member?(Bloom.add(filter(blocks, hashes, tree), other), item),
      proof: ~LEAN"""
      obtain ⟨valid, member⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨n, k, w, rfl, rfl, rfl, size, good⟩ := filter_valid valid
      have has := bits_of_member size member
      unfold «adding_keeps_members:ensures/5»
      simp only [filter_eq, BloomProof.ok_bind, BloomProof.add_returns size]
      exact member_of_bits size (BloomProof.keep has _)
      """

    law merging_keeps_members(blocks, hashes, a, b, item),
      requires:
        filter?(blocks, hashes, a) and filter?(blocks, hashes, b) and
          Bloom.member?(filter(blocks, hashes, a), item),
      ensures:
        Bloom.member?(Bloom.merge(filter(blocks, hashes, a), filter(blocks, hashes, b)), item),
      proof: ~LEAN"""
      obtain ⟨valid, member⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨n, k, w, v, rfl, rfl, rfl, rfl, size, _, _⟩ := two_filters valid
      have has := bits_of_member size member
      unfold «merging_keeps_members:ensures/5»
      simp only [filter_eq, BloomProof.ok_bind, BloomProof.merge_returns size]
      exact member_of_bits size (BloomProof.keep has _)
      """

    law sharding_is_exact(blocks, hashes, xs, ys),
      requires: size?(blocks, hashes) and proper_list?(xs) and proper_list?(ys),
      ensures:
        Bloom.merge(from_list(blocks, hashes, xs), from_list(blocks, hashes, ys)) ===
          from_list(blocks, hashes, xs ++ ys),
      proof: ~LEAN"""
      obtain ⟨n, k, left, right, rfl, rfl, rfl, rfl, size⟩ := inputs requires
      unfold «sharding_is_exact:ensures/4»
      simp only [BloomProof.ok_bind, from_list_returns size, BloomProof.merge_returns size,
        Erlang.erlang.«++/2_lists», BloomProof.listBits_append, Erlang.erlang.«=:=/2_self»]
      """

    law order_is_irrelevant(blocks, hashes, xs, ys),
      requires: size?(blocks, hashes) and proper_list?(xs) and proper_list?(ys),
      ensures: from_list(blocks, hashes, xs ++ ys) === from_list(blocks, hashes, ys ++ xs),
      proof: ~LEAN"""
      obtain ⟨n, k, left, right, rfl, rfl, rfl, rfl, size⟩ := inputs requires
      unfold «order_is_irrelevant:ensures/4»
      simp only [BloomProof.ok_bind, from_list_returns size, Erlang.erlang.«++/2_lists»,
        BloomProof.listBits_append]
      rw [BloomProof.orBits_comm]
      exact Erlang.erlang.«=:=/2_self» _
      """

    law adding_twice_changes_nothing(blocks, hashes, tree, item),
      requires: filter?(blocks, hashes, tree),
      ensures:
        Bloom.add(Bloom.add(filter(blocks, hashes, tree), item), item) ===
          Bloom.add(filter(blocks, hashes, tree), item),
      proof: ~LEAN"""
      obtain ⟨n, k, w, rfl, rfl, rfl, size, good⟩ := filter_valid requires
      unfold «adding_twice_changes_nothing:ensures/4»
      simp only [filter_eq, BloomProof.ok_bind, BloomProof.add_returns size,
        BloomProof.orBits_assoc, BloomProof.orBits_self, Erlang.erlang.«=:=/2_self»]
      """

    law merge_commutes(blocks, hashes, a, b),
      requires: filter?(blocks, hashes, a) and filter?(blocks, hashes, b),
      ensures:
        Bloom.merge(filter(blocks, hashes, a), filter(blocks, hashes, b)) ===
          Bloom.merge(filter(blocks, hashes, b), filter(blocks, hashes, a)),
      proof: ~LEAN"""
      obtain ⟨n, k, w, v, rfl, rfl, rfl, rfl, size, _, _⟩ := two_filters requires
      unfold «merge_commutes:ensures/4»
      simp only [filter_eq, BloomProof.ok_bind, BloomProof.merge_returns size]
      rw [BloomProof.orBits_comm]
      exact Erlang.erlang.«=:=/2_self» _
      """

    law merge_associates(blocks, hashes, a, b, c),
      requires:
        filter?(blocks, hashes, a) and filter?(blocks, hashes, b) and filter?(blocks, hashes, c),
      ensures:
        Bloom.merge(
          Bloom.merge(filter(blocks, hashes, a), filter(blocks, hashes, b)),
          filter(blocks, hashes, c)
        ) ===
          Bloom.merge(
            filter(blocks, hashes, a),
            Bloom.merge(filter(blocks, hashes, b), filter(blocks, hashes, c))
          ),
      proof: ~LEAN"""
      obtain ⟨front, validC⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨n, k, w, v, rfl, rfl, rfl, rfl, size, _, _⟩ := two_filters front
      obtain ⟨u, rfl, _⟩ := another validC
      unfold «merge_associates:ensures/5»
      simp only [filter_eq, BloomProof.ok_bind, BloomProof.merge_returns size,
        BloomProof.orBits_assoc, Erlang.erlang.«=:=/2_self»]
      """

    law merge_is_idempotent(blocks, hashes, a),
      requires: filter?(blocks, hashes, a),
      ensures:
        Bloom.merge(filter(blocks, hashes, a), filter(blocks, hashes, a)) ===
          filter(blocks, hashes, a),
      proof: ~LEAN"""
      obtain ⟨n, k, w, rfl, rfl, rfl, size, good⟩ := filter_valid requires
      unfold «merge_is_idempotent:ensures/3»
      simp only [filter_eq, BloomProof.ok_bind, BloomProof.merge_returns size,
        BloomProof.orBits_self, Erlang.erlang.«=:=/2_self»]
      """

    law new_is_valid(blocks, hashes),
      requires: size?(blocks, hashes),
      ensures: Bloom.valid?(Bloom.sized(blocks, hashes)),
      proof: ~LEAN"""
      obtain ⟨n, k, rfl, rfl, size⟩ := size_valid requires
      unfold «new_is_valid:ensures/2»
      simp only [BloomProof.ok_bind, BloomProof.sized_returns size]
      exact BloomProof.valid_of_good size BloomProof.noBits_good
      """

    law add_stays_valid(blocks, hashes, tree, item),
      requires: filter?(blocks, hashes, tree),
      ensures: Bloom.valid?(Bloom.add(filter(blocks, hashes, tree), item)),
      proof: ~LEAN"""
      obtain ⟨n, k, w, rfl, rfl, rfl, size, good⟩ := filter_valid requires
      unfold «add_stays_valid:ensures/4»
      simp only [filter_eq, BloomProof.ok_bind, BloomProof.add_returns size]
      exact BloomProof.valid_of_good size (BloomProof.or_good good (BloomProof.hashBits_good _ _ _))
      """

    law merge_stays_valid(blocks, hashes, a, b),
      requires: filter?(blocks, hashes, a) and filter?(blocks, hashes, b),
      ensures: Bloom.valid?(Bloom.merge(filter(blocks, hashes, a), filter(blocks, hashes, b))),
      proof: ~LEAN"""
      obtain ⟨n, k, w, v, rfl, rfl, rfl, rfl, size, goodW, goodV⟩ := two_filters requires
      unfold «merge_stays_valid:ensures/4»
      simp only [filter_eq, BloomProof.ok_bind, BloomProof.merge_returns size]
      exact BloomProof.valid_of_good size (BloomProof.or_good goodW goodV)
      """
  end
end
