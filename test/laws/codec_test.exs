defmodule Probably.CodecLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Probably.{
    BinaryFuse,
    Blocks,
    Bloom,
    Codec,
    CountMin,
    HLL,
    IBLT,
    KLL,
    MinHash,
    MisraGries,
    Reservoir
  }

  defp hll(p, registers), do: %HLL{precision: p, registers: registers}
  defp bloom(blocks, hashes, tree), do: %Bloom{blocks: blocks, hashes: hashes, tree: tree}

  defp count_min(width, depth, tree), do: %CountMin{width: width, depth: depth, tree: tree}

  defp min_hash(slots, tree), do: %MinHash{slots: slots, tree: tree}

  defp misra_gries(size, counts, total, error),
    do: %MisraGries{size: size, counts: counts, total: total, error: error}

  defp reservoir(size, total, count, entries),
    do: %Reservoir{size: size, total: total, count: count, entries: entries}

  defp kll(size, total, lowest, highest, over, under, room, levels) do
    %KLL{
      size: size,
      total: total,
      lowest: lowest,
      highest: highest,
      over: over,
      under: under,
      room: room,
      levels: levels
    }
  end

  defp iblt(width, cells), do: %IBLT{width: width, cells: cells}

  defp binary_fuse(bits, seed, segment_bits, segments, fingerprints, rest) do
    %BinaryFuse{
      bits: bits,
      seed: seed,
      segment_bits: segment_bits,
      segments: segments,
      fingerprints: fingerprints,
      rest: rest
    }
  end

  defp valid?(%HLL{} = hll), do: HLL.valid?(hll)
  defp valid?(%Bloom{} = bloom), do: Bloom.valid?(bloom)
  defp valid?(%CountMin{} = sketch), do: CountMin.valid?(sketch)
  defp valid?(%MinHash{} = sketch), do: MinHash.valid?(sketch)
  defp valid?(%MisraGries{} = sketch), do: MisraGries.valid?(sketch)
  defp valid?(%Reservoir{} = sketch), do: Reservoir.valid?(sketch)
  defp valid?(%KLL{} = sketch), do: KLL.valid?(sketch)
  defp valid?(%IBLT{} = table), do: IBLT.valid?(table)
  defp valid?(%BinaryFuse{} = filter), do: BinaryFuse.valid?(filter)
  defp valid?(_), do: false

  defp decodes_safely?(term) do
    case Codec.decode(term) do
      {:ok, sketch} -> valid?(sketch)
      {:error, reason} -> is_atom(reason)
    end
  end

  # Loading and dumping ignore the options of the field.
  defp dump(HLL, sketch), do: HLL.Ecto.dump(sketch, nil, nil)
  defp dump(Bloom, sketch), do: Bloom.Ecto.dump(sketch, nil, nil)
  defp dump(CountMin, sketch), do: CountMin.Ecto.dump(sketch, nil, nil)
  defp dump(MinHash, sketch), do: MinHash.Ecto.dump(sketch, nil, nil)
  defp dump(MisraGries, sketch), do: MisraGries.Ecto.dump(sketch, nil, nil)
  defp dump(Reservoir, sketch), do: Reservoir.Ecto.dump(sketch, nil, nil)
  defp dump(KLL, sketch), do: KLL.Ecto.dump(sketch, nil, nil)
  defp dump(IBLT, table), do: IBLT.Ecto.dump(table, nil, nil)
  defp dump(BinaryFuse, filter), do: BinaryFuse.Ecto.dump(filter, nil, nil)

  defp load(HLL, column), do: HLL.Ecto.load(column, nil, nil)
  defp load(Bloom, column), do: Bloom.Ecto.load(column, nil, nil)
  defp load(CountMin, column), do: CountMin.Ecto.load(column, nil, nil)
  defp load(MinHash, column), do: MinHash.Ecto.load(column, nil, nil)
  defp load(MisraGries, column), do: MisraGries.Ecto.load(column, nil, nil)
  defp load(Reservoir, column), do: Reservoir.Ecto.load(column, nil, nil)
  defp load(KLL, column), do: KLL.Ecto.load(column, nil, nil)
  defp load(IBLT, column), do: IBLT.Ecto.load(column, nil, nil)
  defp load(BinaryFuse, column), do: BinaryFuse.Ecto.load(column, nil, nil)

  defp loads_what_it_dumped?(kind, sketch) do
    {:ok, column} = dump(kind, sketch)
    load(kind, column) === {:ok, sketch}
  end

  defp loads_safely?(kind, column) do
    case load(kind, column) do
      {:ok, nil} -> column === nil
      {:ok, %^kind{} = sketch} -> valid?(sketch)
      :error -> true
    end
  end

  laws "Codec" do
    postlude [
      "blocks/lemmas",
      "blocks/bytes",
      "hll/lemmas",
      "bloom/lemmas",
      "count_min/lemmas",
      "min_hash/lemmas",
      "entries/lemmas",
      "kept/lemmas",
      "misra_gries/lemmas",
      "reservoir/lemmas",
      "kll/lemmas",
      "iblt/lemmas",
      "bytes/lemmas",
      "binary_fuse/lemmas",
      "codec/postlude"
    ]

    termination_suffix &Blocks.valid_node?/3, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.valid_nodes?/3, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.write_node/3, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.write_nodes/3, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.read_node/3, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.read_nodes/3, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.read_blocks/2, ~LEAN"partial_fixpoint"
    termination_suffix &Blocks.read_words/2, ~LEAN"partial_fixpoint"
    termination_suffix &KLL.read/1, ~LEAN"partial_fixpoint"
    termination_suffix &IBLT.bytes/1, ~LEAN"partial_fixpoint"

    law hll_round_trips(p, registers),
      requires: HLL.valid?(hll(p, registers)),
      ensures: Codec.decode(Codec.encode(hll(p, registers))) === {:ok, hll(p, registers)},
      proof: ~LEAN"""
      unfold «hll_round_trips:requires/2» at requires
      simp only [hll_eq, BlocksProof.ok_bind] at requires
      obtain ⟨n, bytes, rfl, rfl, good⟩ := HLLProof.good_of_valid requires
      obtain ⟨sum, summed, bound⟩ := CodecProof.checksum_returns (HLLProof.tag n) (HLLProof.bin bytes)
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
      simp only [bloom_eq, BlocksProof.ok_bind] at requires
      obtain ⟨n, k, w, rfl, rfl, rfl, size, good⟩ := BloomProof.good_of_valid requires
      obtain ⟨sum, summed, bound⟩ := CodecProof.checksum_returns (BloomProof.tag k)
        (Lynx.Term.Bitstring.ofBits (BlocksProof.blockBits w 0 n))
      simp [«bloom_round_trips:ensures/3», bloom_eq, BloomProof.encode_returns size summed,
        BloomProof.decode_fields size good bound summed]
      """

    law count_min_round_trips(width, depth, tree),
      requires: CountMin.valid?(count_min(width, depth, tree)),
      ensures:
        Codec.decode(Codec.encode(count_min(width, depth, tree))) ===
          {:ok, count_min(width, depth, tree)},
      proof: ~LEAN"""
      unfold «count_min_round_trips:requires/3» at requires
      simp only [count_min_eq, BlocksProof.ok_bind] at requires
      obtain ⟨a, d, w, rfl, rfl, rfl, size, good⟩ := CountMinProof.good_of_valid requires
      obtain ⟨sum, summed, bound⟩ := CodecProof.checksum_returns (CountMinProof.tag d)
        (Lynx.Term.Bitstring.ofBits (BlocksProof.blockBits w 0 (a * d)))
      simp [-Int.natCast_mul, «count_min_round_trips:ensures/3», count_min_eq,
        CountMinProof.encode_returns size summed,
        CountMinProof.decode_fields size good bound summed]
      """

    law min_hash_round_trips(slots, tree),
      requires: MinHash.valid?(min_hash(slots, tree)),
      ensures: Codec.decode(Codec.encode(min_hash(slots, tree))) === {:ok, min_hash(slots, tree)},
      proof: ~LEAN"""
      unfold «min_hash_round_trips:requires/2» at requires
      simp only [min_hash_eq, BlocksProof.ok_bind] at requires
      obtain ⟨a, w, rfl, rfl, size, good⟩ := MinHashProof.good_of_valid requires
      obtain ⟨sum, summed, bound⟩ := CodecProof.checksum_returns MinHashProof.tag
        (Lynx.Term.Bitstring.ofBits (BlocksProof.blockBits w 0 a))
      simp [-Int.natCast_mul, «min_hash_round_trips:ensures/2», min_hash_eq,
        MinHashProof.encode_returns size summed,
        MinHashProof.decode_fields size good bound summed]
      """

    law misra_gries_round_trips(size, counts, total, error),
      requires: MisraGries.valid?(misra_gries(size, counts, total, error)),
      ensures:
        Codec.decode(Codec.encode(misra_gries(size, counts, total, error))) ===
          {:ok, misra_gries(size, counts, total, error)},
      proof: ~LEAN"""
      unfold «misra_gries_round_trips:requires/4» at requires
      simp only [misra_gries_eq, BlocksProof.ok_bind] at requires
      obtain ⟨n, es, t, e, rfl, rfl, rfl, rfl, good⟩ :=
        MisraGriesProof.good_of_valid canonical_counts requires
      obtain ⟨encoded, fs, perm, encodes, decodes, _⟩ := MisraGriesProof.round_trip good
      unfold «misra_gries_round_trips:ensures/4»
      simp only [misra_gries_eq, BlocksProof.ok_bind, encodes, decodes]
      exact found_equal good.distinct perm
      """

    law reservoir_round_trips(size, total, count, entries),
      requires: Reservoir.valid?(reservoir(size, total, count, entries)),
      ensures:
        Codec.decode(Codec.encode(reservoir(size, total, count, entries))) ===
          {:ok, reservoir(size, total, count, entries)},
      proof: ~LEAN"""
      unfold «reservoir_round_trips:requires/4» at requires
      simp only [reservoir_eq, BlocksProof.ok_bind] at requires
      obtain ⟨n, t, es, rfl, rfl, rfl, rfl, good⟩ := ReservoirProof.good_of_valid requires
      obtain ⟨encoded, encodes, decodes, _⟩ := ReservoirProof.round_trip good
      unfold «reservoir_round_trips:ensures/4»
      simp only [reservoir_eq, BlocksProof.ok_bind, encodes, decodes, Erlang.erlang.«=:=/2_self»]
      """

    law kll_round_trips(size, total, lowest, highest, over, under, room, levels),
      requires: KLL.valid?(kll(size, total, lowest, highest, over, under, room, levels)),
      ensures:
        Codec.decode(Codec.encode(kll(size, total, lowest, highest, over, under, room, levels))) ===
          {:ok, kll(size, total, lowest, highest, over, under, room, levels)},
      proof: ~LEAN"""
      unfold «kll_round_trips:requires/8» at requires
      simp only [kll_eq, BlocksProof.ok_bind] at requires
      obtain ⟨n, t, o, u, ls, rfl, rfl, rfl, rfl, rfl, rfl, good⟩ := KLLProof.good_of_valid requires
      obtain ⟨encoded, encodes, decodes, _⟩ := KLLProof.round_trip good
      unfold «kll_round_trips:ensures/8»
      simp only [kll_eq, BlocksProof.ok_bind, encodes, decodes, Erlang.erlang.«=:=/2_self»]
      """

    law iblt_round_trips(width, cells),
      requires: IBLT.valid?(iblt(width, cells)),
      ensures: Codec.decode(Codec.encode(iblt(width, cells))) === {:ok, iblt(width, cells)},
      proof: ~LEAN"""
      unfold «iblt_round_trips:requires/2» at requires
      simp only [iblt_eq, BlocksProof.ok_bind] at requires
      obtain ⟨w, es, content, rfl, rfl, good⟩ := IBLTProof.good_of_valid canonical_cells requires
      obtain ⟨encoded, fs, good', encodes, decodes, _⟩ := IBLTProof.round_trip good
      unfold «iblt_round_trips:ensures/2»
      simp only [iblt_eq, BlocksProof.ok_bind, encodes, decodes]
      exact same_found good' good
      """

    law binary_fuse_round_trips(bits, seed, segment_bits, segments, fingerprints, rest),
      requires:
        BinaryFuse.valid?(binary_fuse(bits, seed, segment_bits, segments, fingerprints, rest)),
      ensures:
        Codec.decode(
          Codec.encode(binary_fuse(bits, seed, segment_bits, segments, fingerprints, rest))
        ) === {:ok, binary_fuse(bits, seed, segment_bits, segments, fingerprints, rest)},
      proof: ~LEAN"""
      unfold «binary_fuse_round_trips:requires/6» at requires
      simp only [binary_fuse_eq, BlocksProof.ok_bind] at requires
      obtain ⟨b, s, w, g, t, r, rfl, rfl, rfl, rfl, rfl, rfl, good⟩ :=
        FuseProof.good_of_valid requires
      obtain ⟨encoded, encodes, decodes, _⟩ := FuseProof.round_trip good
      unfold «binary_fuse_round_trips:ensures/6»
      simp only [binary_fuse_eq, BlocksProof.ok_bind, encodes, decodes, Erlang.erlang.«=:=/2_self»]
      """

    law decoding_never_raises(term),
      ensures: decodes_safely?(term),
      proof: ~LEAN"""
      unfold «decoding_never_raises:ensures/1» «decodes_safely?/1»
      rcases CodecProof.decode_safe term with ⟨reason, failed⟩ | ⟨_, sketch, is, decoded⟩
      · simp [failed]
      · simp [decoded, valid_sketch is]
      """

    law ecto_hll_round_trips(p, registers),
      requires: HLL.valid?(hll(p, registers)),
      ensures: loads_what_it_dumped?(HLL, hll(p, registers)),
      proof: ~LEAN"""
      unfold «ecto_hll_round_trips:requires/2» at requires
      simp only [hll_eq, BlocksProof.ok_bind] at requires
      obtain ⟨n, bytes, rfl, rfl, good⟩ := HLLProof.good_of_valid requires
      obtain ⟨sum, summed, bound⟩ := CodecProof.checksum_returns (HLLProof.tag n) (HLLProof.bin bytes)
      simp [«ecto_hll_round_trips:ensures/2», «loads_what_it_dumped?/2», hll_eq,
        dump_hll_eq, load_hll_eq, EctoProof.dump_hll (HLLProof.encode_returns summed),
        EctoProof.load_hll (CodecProof.bits_some _) (HLLProof.decode_fields good bound summed)]
      """

    law ecto_bloom_round_trips(blocks, hashes, tree),
      requires: Bloom.valid?(bloom(blocks, hashes, tree)),
      ensures: loads_what_it_dumped?(Bloom, bloom(blocks, hashes, tree)),
      proof: ~LEAN"""
      unfold «ecto_bloom_round_trips:requires/3» at requires
      simp only [bloom_eq, BlocksProof.ok_bind] at requires
      obtain ⟨n, k, w, rfl, rfl, rfl, size, good⟩ := BloomProof.good_of_valid requires
      obtain ⟨sum, summed, bound⟩ := CodecProof.checksum_returns (BloomProof.tag k)
        (Lynx.Term.Bitstring.ofBits (BlocksProof.blockBits w 0 n))
      simp [«ecto_bloom_round_trips:ensures/3», «loads_what_it_dumped?/2», bloom_eq,
        dump_bloom_eq, load_bloom_eq, EctoProof.dump_bloom (BloomProof.encode_returns size summed),
        EctoProof.load_bloom (CodecProof.bits_some _)
          (BloomProof.decode_fields size good bound summed)]
      """

    law ecto_count_min_round_trips(width, depth, tree),
      requires: CountMin.valid?(count_min(width, depth, tree)),
      ensures: loads_what_it_dumped?(CountMin, count_min(width, depth, tree)),
      proof: ~LEAN"""
      unfold «ecto_count_min_round_trips:requires/3» at requires
      simp only [count_min_eq, BlocksProof.ok_bind] at requires
      obtain ⟨a, d, w, rfl, rfl, rfl, size, good⟩ := CountMinProof.good_of_valid requires
      obtain ⟨sum, summed, bound⟩ := CodecProof.checksum_returns (CountMinProof.tag d)
        (Lynx.Term.Bitstring.ofBits (BlocksProof.blockBits w 0 (a * d)))
      simp [-Int.natCast_mul, «ecto_count_min_round_trips:ensures/3», «loads_what_it_dumped?/2», count_min_eq,
        dump_count_min_eq, load_count_min_eq,
        EctoProof.dump_count_min (CountMinProof.encode_returns size summed),
        EctoProof.load_count_min (CodecProof.bits_some _)
          (CountMinProof.decode_fields size good bound summed)]
      """

    law ecto_min_hash_round_trips(slots, tree),
      requires: MinHash.valid?(min_hash(slots, tree)),
      ensures: loads_what_it_dumped?(MinHash, min_hash(slots, tree)),
      proof: ~LEAN"""
      unfold «ecto_min_hash_round_trips:requires/2» at requires
      simp only [min_hash_eq, BlocksProof.ok_bind] at requires
      obtain ⟨a, w, rfl, rfl, size, good⟩ := MinHashProof.good_of_valid requires
      obtain ⟨sum, summed, bound⟩ := CodecProof.checksum_returns MinHashProof.tag
        (Lynx.Term.Bitstring.ofBits (BlocksProof.blockBits w 0 a))
      simp [-Int.natCast_mul, «ecto_min_hash_round_trips:ensures/2», «loads_what_it_dumped?/2»,
        min_hash_eq, dump_min_hash_eq, load_min_hash_eq,
        EctoProof.dump_min_hash (MinHashProof.encode_returns size summed),
        EctoProof.load_min_hash (CodecProof.bits_some _)
          (MinHashProof.decode_fields size good bound summed)]
      """

    law ecto_misra_gries_round_trips(size, counts, total, error),
      requires: MisraGries.valid?(misra_gries(size, counts, total, error)),
      ensures: loads_what_it_dumped?(MisraGries, misra_gries(size, counts, total, error)),
      proof: ~LEAN"""
      unfold «ecto_misra_gries_round_trips:requires/4» at requires
      simp only [misra_gries_eq, BlocksProof.ok_bind] at requires
      obtain ⟨n, es, t, e, rfl, rfl, rfl, rfl, good⟩ :=
        MisraGriesProof.good_of_valid canonical_counts requires
      obtain ⟨encoded, fs, perm, encodes, decodes, some⟩ := MisraGriesProof.round_trip good
      unfold «ecto_misra_gries_round_trips:ensures/4» «loads_what_it_dumped?/2»
      simp only [misra_gries_eq, BlocksProof.ok_bind, dump_misra_gries_eq,
        load_misra_gries_eq, EctoProof.dump_misra_gries encodes,
        EctoProof.load_misra_gries some decodes]
      exact found_equal good.distinct perm
      """

    law ecto_reservoir_round_trips(size, total, count, entries),
      requires: Reservoir.valid?(reservoir(size, total, count, entries)),
      ensures: loads_what_it_dumped?(Reservoir, reservoir(size, total, count, entries)),
      proof: ~LEAN"""
      unfold «ecto_reservoir_round_trips:requires/4» at requires
      simp only [reservoir_eq, BlocksProof.ok_bind] at requires
      obtain ⟨n, t, es, rfl, rfl, rfl, rfl, good⟩ := ReservoirProof.good_of_valid requires
      obtain ⟨encoded, encodes, decodes, some⟩ := ReservoirProof.round_trip good
      unfold «ecto_reservoir_round_trips:ensures/4» «loads_what_it_dumped?/2»
      simp only [reservoir_eq, BlocksProof.ok_bind, dump_reservoir_eq, load_reservoir_eq,
        EctoProof.dump_reservoir encodes, EctoProof.load_reservoir some decodes,
        Erlang.erlang.«=:=/2_self»]
      """

    law ecto_kll_round_trips(size, total, lowest, highest, over, under, room, levels),
      requires: KLL.valid?(kll(size, total, lowest, highest, over, under, room, levels)),
      ensures:
        loads_what_it_dumped?(
          KLL,
          kll(size, total, lowest, highest, over, under, room, levels)
        ),
      proof: ~LEAN"""
      unfold «ecto_kll_round_trips:requires/8» at requires
      simp only [kll_eq, BlocksProof.ok_bind] at requires
      obtain ⟨n, t, o, u, ls, rfl, rfl, rfl, rfl, rfl, rfl, good⟩ := KLLProof.good_of_valid requires
      obtain ⟨encoded, encodes, decodes, some⟩ := KLLProof.round_trip good
      unfold «ecto_kll_round_trips:ensures/8» «loads_what_it_dumped?/2»
      simp only [kll_eq, BlocksProof.ok_bind, dump_kll_eq, load_kll_eq,
        EctoProof.dump_kll encodes, EctoProof.load_kll some decodes, Erlang.erlang.«=:=/2_self»]
      """

    law ecto_iblt_round_trips(width, cells),
      requires: IBLT.valid?(iblt(width, cells)),
      ensures: loads_what_it_dumped?(IBLT, iblt(width, cells)),
      proof: ~LEAN"""
      unfold «ecto_iblt_round_trips:requires/2» at requires
      simp only [iblt_eq, BlocksProof.ok_bind] at requires
      obtain ⟨w, es, content, rfl, rfl, good⟩ := IBLTProof.good_of_valid canonical_cells requires
      obtain ⟨encoded, fs, good', encodes, decodes, some⟩ := IBLTProof.round_trip good
      unfold «ecto_iblt_round_trips:ensures/2» «loads_what_it_dumped?/2»
      simp only [iblt_eq, BlocksProof.ok_bind, dump_iblt_eq, load_iblt_eq,
        EctoProof.dump_iblt encodes, EctoProof.load_iblt some decodes]
      exact same_found good' good
      """

    # Whatever the column holds, and whichever sketch it is meant for.
    law ecto_binary_fuse_round_trips(bits, seed, segment_bits, segments, fingerprints, rest),
      requires:
        BinaryFuse.valid?(binary_fuse(bits, seed, segment_bits, segments, fingerprints, rest)),
      ensures:
        loads_what_it_dumped?(
          BinaryFuse,
          binary_fuse(bits, seed, segment_bits, segments, fingerprints, rest)
        ),
      proof: ~LEAN"""
      unfold «ecto_binary_fuse_round_trips:requires/6» at requires
      simp only [binary_fuse_eq, BlocksProof.ok_bind] at requires
      obtain ⟨b, s, w, g, t, r, rfl, rfl, rfl, rfl, rfl, rfl, good⟩ :=
        FuseProof.good_of_valid requires
      obtain ⟨encoded, encodes, decodes, some⟩ := FuseProof.round_trip good
      unfold «ecto_binary_fuse_round_trips:ensures/6» «loads_what_it_dumped?/2»
      simp only [binary_fuse_eq, BlocksProof.ok_bind, dump_binary_fuse_eq, load_binary_fuse_eq,
        EctoProof.dump_binary_fuse encodes, EctoProof.load_binary_fuse some decodes]
      exact Erlang.erlang.«=:=/2_self» _
      """

    law ecto_load_never_raises(column),
      ensures:
        loads_safely?(HLL, column) and loads_safely?(Bloom, column) and
          loads_safely?(CountMin, column) and loads_safely?(MinHash, column) and
          loads_safely?(MisraGries, column) and loads_safely?(Reservoir, column) and
          loads_safely?(KLL, column) and loads_safely?(IBLT, column) and
          loads_safely?(BinaryFuse, column),
      proof: ~LEAN"""
      simp [«ecto_load_never_raises:ensures/1», loads_safely_hll, loads_safely_bloom,
        loads_safely_count_min, loads_safely_min_hash, loads_safely_misra_gries,
        loads_safely_reservoir, loads_safely_kll,
        loads_safely_iblt, loads_safely_binary_fuse]
      """
  end
end
