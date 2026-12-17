defmodule Probably.CodecLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Probably.{Bloom, Codec, HLL}

  defp hll(p, registers), do: %HLL{precision: p, registers: registers}
  defp bloom(blocks, hashes, tree), do: %Bloom{blocks: blocks, hashes: hashes, tree: tree}

  defp valid?(%HLL{} = hll), do: HLL.valid?(hll)
  defp valid?(%Bloom{} = bloom), do: Bloom.valid?(bloom)
  defp valid?(_), do: false

  defp decodes_safely?(term) do
    case Codec.decode(term) do
      {:ok, sketch} -> valid?(sketch)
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

  laws "Codec" do
    postlude ["hll/lemmas", "bloom/lemmas", "codec/postlude"]

    termination_suffix &Bloom.valid_node?/3, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.valid_nodes?/3, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.write_node/3, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.write_nodes/3, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.read_node/3, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.read_nodes/3, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.read_blocks/2, ~LEAN"partial_fixpoint"
    termination_suffix &Bloom.read_words/2, ~LEAN"partial_fixpoint"

    law hll_round_trips(p, registers),
      requires: HLL.valid?(hll(p, registers)),
      ensures: Codec.decode(Codec.encode(hll(p, registers))) === {:ok, hll(p, registers)},
      proof: ~LEAN"""
      unfold «hll_round_trips:requires/2» at requires
      simp only [hll_eq, BloomProof.ok_bind] at requires
      obtain ⟨n, bytes, rfl, rfl, good⟩ := HLLProof.good_of_valid requires
      obtain ⟨sum, summed, bound⟩ := CodecProof.checksum_returns n (HLLProof.bin bytes)
      simp [«hll_round_trips:ensures/2», hll_eq, HLLProof.encode_returns summed,
        HLLProof.decode_fields good bound summed]
      """

    law bloom_round_trips(blocks, hashes, tree),
      requires: Bloom.valid?(bloom(blocks, hashes, tree)),
      ensures:
        Codec.decode(Codec.encode(bloom(blocks, hashes, tree))) ===
          {:ok, bloom(blocks, hashes, tree)},
      proof: ~LEAN"""
      unfold «bloom_round_trips:requires/3» at requires
      simp only [bloom_eq, BloomProof.ok_bind] at requires
      obtain ⟨n, k, w, rfl, rfl, rfl, size, good⟩ := BloomProof.good_of_valid requires
      obtain ⟨sum, summed, bound⟩ := CodecProof.checksum_returns k
        (Lynx.Term.Bitstring.ofBits (BloomProof.blockBits w 0 n))
      simp [«bloom_round_trips:ensures/3», bloom_eq, BloomProof.encode_returns size summed,
        BloomProof.decode_fields size good bound summed]
      """

    law decoding_never_raises(term),
      ensures: decodes_safely?(term),
      proof: ~LEAN"""
      rcases CodecProof.decode_safe term with
        ⟨reason, failed⟩ | ⟨n, bytes, good, decoded⟩ | ⟨n, k, w, size, good, decoded⟩
      · simp [«decoding_never_raises:ensures/1», «decodes_safely?/1», failed]
      · simp [«decoding_never_raises:ensures/1», «decodes_safely?/1», decoded, valid_hll good]
      · simp [«decoding_never_raises:ensures/1», «decodes_safely?/1», decoded,
          valid_bloom size good]
      """

    law ecto_column_round_trips(p, registers),
      requires: HLL.valid?(hll(p, registers)),
      ensures: loads_what_it_dumped?(hll(p, registers)),
      proof: ~LEAN"""
      unfold «ecto_column_round_trips:requires/2» at requires
      simp only [hll_eq, BloomProof.ok_bind] at requires
      obtain ⟨n, bytes, rfl, rfl, good⟩ := HLLProof.good_of_valid requires
      obtain ⟨sum, summed, bound⟩ := CodecProof.checksum_returns n (HLLProof.bin bytes)
      simp [«ecto_column_round_trips:ensures/2», «loads_what_it_dumped?/1», hll_eq,
        HLLProof.dump_returns summed, HLLProof.load_fields good bound summed]
      """

    law ecto_load_never_raises(column),
      ensures: loads_safely?(column),
      proof: ~LEAN"""
      rcases HLLProof.load_safe column (loader := .atom "nil") (params := .atom "nil") with
        ⟨rfl, loaded⟩ | loaded | ⟨n, bytes, good, loaded⟩
      · simp [«ecto_load_never_raises:ensures/1», «loads_safely?/1», loaded]
      · simp [«ecto_load_never_raises:ensures/1», «loads_safely?/1», loaded]
      · simp [«ecto_load_never_raises:ensures/1», «loads_safely?/1», loaded,
          HLLProof.valid_of_good good]
      """
  end
end
