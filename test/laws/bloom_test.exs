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

  laws "Bloom" do
    postlude "bloom/postlude"

    termination_suffix &Bloom.empty/2, ~LEAN"partial_fixpoint"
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
  end
end
