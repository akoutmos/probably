defmodule Probably.HLLLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import Probably.LawHelpers
  alias Probably.HLL

  defp sketch(p, registers), do: %HLL{precision: p, registers: registers}
  defp sketch?(p, registers), do: HLL.valid?(sketch(p, registers))
  defp from_list(p, items), do: HLL.add_all(HLL.new(p), items)

  defp precision?(p), do: is_integer(p) and p >= 4 and p <= 16

  # What a HyperLogLog sketch is: the low bits of a hash pick a register, which
  # holds the highest rank of the items that picked it. The rank is one more than
  # the number of zeros before the first one in the other bits. This is `HLL`
  # without binaries or masks.
  defp highest_rank(_p, _register, []), do: 0

  defp highest_rank(p, register, [item | items]) do
    hash = Probably.Hash.hash(item)
    registers = power(p)
    others = highest_rank(p, register, items)

    if rem(hash, registers) == register,
      do: max(others, zeros(div(hash, registers), 58 - p) + 1),
      else: others
  end

  defp power(0), do: 1
  defp power(p), do: 2 * power(p - 1)

  defp zeros(_bits, 0), do: 0

  defp zeros(bits, left),
    do: if(rem(bits, 2) == 1, do: 0, else: 1 + zeros(div(bits, 2), left - 1))

  defp register(%HLL{registers: registers}, index), do: :binary.at(registers, index)

  defp register?(p, index), do: is_integer(index) and index >= 0 and index < power(p)

  laws "HyperLogLog" do
    postlude ["hashes/lemmas", "items/lemmas", "hll/lemmas", "hll/postlude"]

    # Reached only when two precisions differ, which the laws rule out.
    cutoff(&ArgumentError.exception/1)
    termination_suffix &HLL.rank/3, ~LEAN"partial_fixpoint"
    termination_suffix &__MODULE__.power/1, ~LEAN"partial_fixpoint"
    termination_suffix &__MODULE__.zeros/2, ~LEAN"partial_fixpoint"

    law registers_hold_the_highest_rank(p, items, index),
      requires: precision?(p) and proper_list?(items) and register?(p, index),
      ensures: register(from_list(p, items), index) === highest_rank(p, index, items),
      proof: ~LEAN"""
      open HLLProof in
      obtain ⟨front, validIndex⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨validP, validItems⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, rfl, low, high⟩ := precision validP
      obtain ⟨items, rfl⟩ := ItemsProof.proper_list validItems
      obtain ⟨i, rfl, within⟩ := register_valid validIndex
      obtain ⟨out, inside, added, holds⟩ :=
        add_all_register low high within items _ (zeros_good n low high).length
      have empty : ((List.replicate (2 ^ n) (0 : UInt8)).getD i 0).toNat = 0 := by
        simp [List.getD_eq_getElem?_getD, within]
      rw [empty, Nat.zero_max] at holds
      simp [«registers_hold_the_highest_rank:ensures/3», «from_list/2», new_returns n low high,
        added, register_returns inside, holds, highest_rank_returns high]
      """

    law sharding_is_exact(p, xs, ys),
      requires: precision?(p) and proper_list?(xs) and proper_list?(ys),
      ensures: HLL.merge(from_list(p, xs), from_list(p, ys)) === from_list(p, xs ++ ys),
      proof: ~LEAN"""
      open HLLProof in
      obtain ⟨n, left, right, rfl, rfl, rfl, low, high⟩ := inputs requires
      obtain ⟨a, b, goodA, goodB, fromA, fromB, both, _⟩ := from_lists n low high left right
      have merged := merge_returns n a b (by rw [goodA.length, goodB.length])
      simp [«sharding_is_exact:ensures/3», fromA, fromB, both, merged]
      """

    law order_is_irrelevant(p, xs, ys),
      requires: precision?(p) and proper_list?(xs) and proper_list?(ys),
      ensures: from_list(p, xs ++ ys) === from_list(p, ys ++ xs),
      proof: ~LEAN"""
      open HLLProof in
      obtain ⟨n, left, right, rfl, rfl, rfl, low, high⟩ := inputs requires
      obtain ⟨a, b, _, _, _, _, both, swapped⟩ := from_lists n low high left right
      simp [«order_is_irrelevant:ensures/3», both, swapped]
      """

    law adding_twice_changes_nothing(p, registers, item),
      requires: sketch?(p, registers),
      ensures:
        HLL.add(HLL.add(sketch(p, registers), item), item) ===
          HLL.add(sketch(p, registers), item),
      proof: ~LEAN"""
      open HLLProof in
      obtain ⟨n, bytes, rfl, rfl, good⟩ := sketch_valid requires
      obtain ⟨i, k, _, rank, adds⟩ := add_returns n good.low good.high item
      have once := adds bytes good.length
      have twice := adds _ (join_good good (unit_good (i := i) good.low good.high rank)).length
      rw [join_assoc, join_self] at twice
      simp [«adding_twice_changes_nothing:ensures/3», sketch_eq, once, twice]
      """

    law merge_commutes(p, a, b),
      requires: sketch?(p, a) and sketch?(p, b),
      ensures: HLL.merge(sketch(p, a), sketch(p, b)) === HLL.merge(sketch(p, b), sketch(p, a)),
      proof: ~LEAN"""
      open HLLProof in
      obtain ⟨validA, validB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨n, a, rfl, rfl, goodA⟩ := sketch_valid validA
      obtain ⟨n', b, same, rfl, goodB⟩ := sketch_valid validB
      obtain rfl := same_precision same
      have ab := merge_returns n a b (by rw [goodA.length, goodB.length])
      have ba := merge_returns n b a (by rw [goodA.length, goodB.length])
      simp [«merge_commutes:ensures/3», sketch_eq, ab, ba, join_comm b a]
      """

    law merge_associates(p, a, b, c),
      requires: sketch?(p, a) and sketch?(p, b) and sketch?(p, c),
      ensures:
        HLL.merge(HLL.merge(sketch(p, a), sketch(p, b)), sketch(p, c)) ===
          HLL.merge(sketch(p, a), HLL.merge(sketch(p, b), sketch(p, c))),
      proof: ~LEAN"""
      open HLLProof in
      obtain ⟨front, validC⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨validA, validB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨n, a, rfl, rfl, goodA⟩ := sketch_valid validA
      obtain ⟨n', b, same, rfl, goodB⟩ := sketch_valid validB
      obtain rfl := same_precision same
      obtain ⟨n'', c, same, rfl, goodC⟩ := sketch_valid validC
      obtain rfl := same_precision same
      have ab := merge_returns n a b (by rw [goodA.length, goodB.length])
      have bc := merge_returns n b c (by rw [goodB.length, goodC.length])
      have ab_c := merge_returns n (join a b) c (by rw [(join_good goodA goodB).length, goodC.length])
      have a_bc := merge_returns n a (join b c) (by rw [(join_good goodB goodC).length, goodA.length])
      simp [«merge_associates:ensures/4», sketch_eq, ab, bc, ab_c, a_bc, join_assoc]
      """

    law merge_is_idempotent(p, a),
      requires: sketch?(p, a),
      ensures: HLL.merge(sketch(p, a), sketch(p, a)) === sketch(p, a),
      proof: ~LEAN"""
      open HLLProof in
      obtain ⟨n, bytes, rfl, rfl, good⟩ := sketch_valid requires
      have merged := merge_returns n bytes bytes rfl
      simp [«merge_is_idempotent:ensures/2», sketch_eq, merged, join_self]
      """

    law new_is_valid(p),
      requires: precision?(p),
      ensures: HLL.valid?(HLL.new(p)),
      proof: ~LEAN"""
      open HLLProof in
      obtain ⟨n, rfl, low, high⟩ := precision requires
      simp [«new_is_valid:ensures/1», new_returns n low high, valid_of_good (zeros_good n low high)]
      """

    law add_stays_valid(p, registers, item),
      requires: sketch?(p, registers),
      ensures: HLL.valid?(HLL.add(sketch(p, registers), item)),
      proof: ~LEAN"""
      open HLLProof in
      obtain ⟨n, bytes, rfl, rfl, good⟩ := sketch_valid requires
      obtain ⟨i, k, _, rank, adds⟩ := add_returns n good.low good.high item
      have added := adds bytes good.length
      have valid := valid_of_good (join_good good (unit_good (i := i) good.low good.high rank))
      simp [«add_stays_valid:ensures/3», sketch_eq, added, valid]
      """

    law merge_stays_valid(p, a, b),
      requires: sketch?(p, a) and sketch?(p, b),
      ensures: HLL.valid?(HLL.merge(sketch(p, a), sketch(p, b))),
      proof: ~LEAN"""
      open HLLProof in
      obtain ⟨validA, validB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨n, a, rfl, rfl, goodA⟩ := sketch_valid validA
      obtain ⟨n', b, same, rfl, goodB⟩ := sketch_valid validB
      obtain rfl := same_precision same
      have merged := merge_returns n a b (by rw [goodA.length, goodB.length])
      simp [«merge_stays_valid:ensures/3», sketch_eq, merged, valid_of_good (join_good goodA goodB)]
      """
  end
end
