defmodule Probably.BinaryFuseLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import Probably.LawHelpers
  alias Probably.BinaryFuse

  defp bits?(bits), do: bits === 8 or bits === 16

  defp filter(bits, seed, segment_bits, segments, fingerprints, rest) do
    %BinaryFuse{
      bits: bits,
      seed: seed,
      segment_bits: segment_bits,
      segments: segments,
      fingerprints: fingerprints,
      rest: rest
    }
  end

  defp filter?(bits, seed, segment_bits, segments, fingerprints, rest),
    do: BinaryFuse.valid?(filter(bits, seed, segment_bits, segments, fingerprints, rest))

  # What a binary fuse filter is: a hash picks a segment and a cell in it, and one in
  # each of the next two. The bytes of those cells, combined with exclusive or, must be
  # the first bits of the hash. This is `BinaryFuse` without shifts or masks.
  defp textbook?(bits, seed, segment_bits, segments, fingerprints, rest, item) do
    hash = Probably.Hash.hash(item)
    one = :erlang.phash2({seed, hash}, 4_294_967_296)
    other = :erlang.phash2({hash, seed}, 4_294_967_296)
    size = power(segment_bits)
    segment = div(one * segments, 4_294_967_296)

    first = cell(fingerprints, bits, segment * size + rem(one, size))
    second = cell(fingerprints, bits, (segment + 1) * size + rem(other, size))
    third = cell(fingerprints, bits, (segment + 2) * size + rem(div(other, 65_536), size))

    Bitwise.bxor(first, Bitwise.bxor(second, third)) === div(hash, power(58 - bits)) or
      has?(rest, hash)
  end

  defp cell(fingerprints, 8, place), do: :binary.at(fingerprints, place)

  defp cell(fingerprints, 16, place),
    do: :binary.at(fingerprints, 2 * place) * 256 + :binary.at(fingerprints, 2 * place + 1)

  defp power(0), do: 1
  defp power(n), do: 2 * power(n - 1)

  laws "BinaryFuse" do
    postlude [
      "hashes/lemmas",
      "bytes/lemmas",
      "items/lemmas",
      "subsets/lemmas",
      "sorted/lemmas",
      "entries/lemmas",
      "binary_fuse/lemmas",
      "binary_fuse/postlude"
    ]

    # Reached only for what is not a list, which the laws rule out.
    cutoff(&Enum.to_list/1)
    termination_suffix &BinaryFuse.attempt/6, ~LEAN"partial_fixpoint"
    termination_suffix &BinaryFuse.peel/5, ~LEAN"partial_fixpoint"
    termination_suffix &BinaryFuse.fill/5, ~LEAN"partial_fixpoint"
    termination_suffix &__MODULE__.power/1, ~LEAN"partial_fixpoint"

    law no_false_negatives(bits, before, item, later),
      requires: bits?(bits) and proper_list?(before) and proper_list?(later),
      ensures: BinaryFuse.member?(BinaryFuse.new(before ++ [item | later], bits), item),
      proof: ~LEAN"""
      open FuseProof in
      obtain ⟨front, validLater⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨validBits, validBefore⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨b, rfl, either⟩ := bits_valid validBits
      obtain ⟨left, rfl⟩ := ItemsProof.proper_list validBefore
      obtain ⟨right, rfl⟩ := ItemsProof.proper_list validLater
      obtain ⟨f, made, member⟩ := new_member either
        (show item ∈ left ++ item :: right from List.mem_append_right _ List.mem_cons_self)
      unfold «no_false_negatives:ensures/4»
      simp only [ItemsProof.append_cons, ok_bind, made, member]
      """

    law same_items_make_the_same_filter(bits, xs, ys),
      requires:
        bits?(bits) and proper_list?(xs) and proper_list?(ys) and subset?(xs, ys) and
          subset?(ys, xs),
      ensures: BinaryFuse.new(xs, bits) === BinaryFuse.new(ys, bits),
      proof: ~LEAN"""
      open FuseProof in
      obtain ⟨front, right⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨front, left⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨front, validYs⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨validBits, validXs⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨b, rfl, either⟩ := bits_valid validBits
      obtain ⟨as, rfl⟩ := ItemsProof.proper_list validXs
      obtain ⟨bs, rfl⟩ := ItemsProof.proper_list validYs
      have same := new_same either (ItemsProof.subset_member canonical_ys as canonical_xs left)
        (ItemsProof.subset_member canonical_xs bs canonical_ys right)
      obtain ⟨_, _, _, _, _, _, _, _, _, made⟩ := new_returns either bs
      unfold «same_items_make_the_same_filter:ensures/3»
      simp only [same, made, ok_bind, Erlang.erlang.«=:=/2_self»]
      """

    law members_match_their_fingerprint(
          bits,
          seed,
          segment_bits,
          segments,
          fingerprints,
          rest,
          item
        ),
        requires: filter?(bits, seed, segment_bits, segments, fingerprints, rest),
        ensures:
          BinaryFuse.member?(
            filter(bits, seed, segment_bits, segments, fingerprints, rest),
            item
          ) === textbook?(bits, seed, segment_bits, segments, fingerprints, rest, item),
        proof: ~LEAN"""
        open FuseProof in
        obtain ⟨b, s, w, g, t, r, rfl, rfl, rfl, rfl, rfl, rfl, good⟩ := good_of_valid requires
        unfold «members_match_their_fingerprint:ensures/7»
        rw [show «filter/6» _ _ _ _ _ _ = .ok (filter b s w g t r) from rfl]
        simp only [ok_bind, member_returns good (hash_is item), textbook_returns good item,
          Erlang.erlang.«=:=/2_self»]
        """

    law new_is_valid(bits, items),
      requires: bits?(bits) and proper_list?(items),
      ensures: BinaryFuse.valid?(BinaryFuse.new(items, bits)),
      proof: ~LEAN"""
      open FuseProof in
      obtain ⟨validBits, validItems⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨b, rfl, either⟩ := bits_valid validBits
      obtain ⟨xs, rfl⟩ := ItemsProof.proper_list validItems
      obtain ⟨_, _, _, _, _, good, _, _, _, made⟩ := new_returns either xs
      unfold «new_is_valid:ensures/2»
      simp only [made, ok_bind, valid_of_good good]
      """
  end
end
