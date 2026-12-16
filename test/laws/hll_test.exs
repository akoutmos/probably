defmodule Probably.HLLLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Probably.{Codec, HLL}

  defp sketch(p, registers), do: %HLL{precision: p, registers: registers}
  defp sketch?(p, registers), do: HLL.valid?(sketch(p, registers))
  defp from_list(p, items), do: HLL.add_all(HLL.new(p), items)

  defp precision?(p), do: is_integer(p) and p >= 4 and p <= 16

  defp proper_list?([_ | tail]), do: proper_list?(tail)
  defp proper_list?([]), do: true
  defp proper_list?(_), do: false

  defp decodes_safely?(term) do
    case Codec.decode(term) do
      {:ok, hll} -> HLL.valid?(hll)
      {:error, reason} -> is_atom(reason)
    end
  end

  defp loads_what_it_dumped?(hll) do
    {:ok, column} = Probably.Ecto.dump(hll, nil, nil)
    Probably.Ecto.load(column, nil, nil) === {:ok, hll}
  end

  defp loads_safely?(column) do
    case Probably.Ecto.load(column, nil, nil) do
      {:ok, nil} -> column === nil
      {:ok, hll} -> HLL.valid?(hll)
      :error -> true
    end
  end

  laws "HyperLogLog" do
    postlude "hll/postlude"

    # Reached only when two precisions differ, which the laws rule out.
    cutoff(&ArgumentError.exception/1)
    termination_suffix &HLL.rank/3, ~LEAN"partial_fixpoint"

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

    law encoding_round_trips(p, registers),
      requires: sketch?(p, registers),
      ensures: Codec.decode(Codec.encode(sketch(p, registers))) === {:ok, sketch(p, registers)},
      proof: ~LEAN"""
      open HLLProof in
      obtain ⟨n, bytes, rfl, rfl, good⟩ := sketch_valid requires
      obtain ⟨sum, summed, bound⟩ := checksum_returns n bytes
      simp [«encoding_round_trips:ensures/2», sketch_eq, encode_returns summed,
        decode_fields good bound summed]
      """

    law decoding_never_raises(term),
      ensures: decodes_safely?(term),
      proof: ~LEAN"""
      open HLLProof in
      rcases decode_safe term with ⟨reason, failed⟩ | ⟨n, bytes, good, decoded⟩
      · simp [«decoding_never_raises:ensures/1», «decodes_safely?/1», failed]
      · simp [«decoding_never_raises:ensures/1», «decodes_safely?/1», decoded, valid_of_good good]
      """

    law ecto_column_round_trips(p, registers),
      requires: sketch?(p, registers),
      ensures: loads_what_it_dumped?(sketch(p, registers)),
      proof: ~LEAN"""
      open HLLProof in
      obtain ⟨n, bytes, rfl, rfl, good⟩ := sketch_valid requires
      obtain ⟨sum, summed, bound⟩ := checksum_returns n bytes
      simp [«ecto_column_round_trips:ensures/2», «loads_what_it_dumped?/1», sketch_eq,
        dump_returns summed, load_fields good bound summed]
      """

    law ecto_load_never_raises(column),
      ensures: loads_safely?(column),
      proof: ~LEAN"""
      open HLLProof in
      rcases load_safe column (loader := .atom "nil") (params := .atom "nil") with ⟨rfl, loaded⟩ | loaded | ⟨n, bytes, good, loaded⟩
      · simp [«ecto_load_never_raises:ensures/1», «loads_safely?/1», loaded]
      · simp [«ecto_load_never_raises:ensures/1», «loads_safely?/1», loaded]
      · simp [«ecto_load_never_raises:ensures/1», «loads_safely?/1», loaded, valid_of_good good]
      """
  end
end
