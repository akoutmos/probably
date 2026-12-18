defmodule Probably.BinaryFuseTest do
  use ExUnit.Case, async: true
  doctest Probably.BinaryFuse

  import Bitwise
  alias Probably.{BinaryFuse, Codec, Hash}

  # These hold for every input by proof. Here they also run on the real machine.
  test "never misses an item, for any size" do
    for bits <- [8, 16], count <- Enum.concat(0..130, [300, 1_000, 5_000, 100_000]) do
      items = Enum.map(1..count//1, &{bits, count, &1})
      filter = BinaryFuse.new(items, bits)
      assert BinaryFuse.valid?(filter)
      assert Enum.all?(items, &BinaryFuse.member?(filter, &1))
      # Only for when all seeds fail, which has never been seen.
      assert filter.rest == []
    end
  end

  # A few percent of small sets do not work out at first.
  test "starts over with another seed when it gets stuck" do
    seeds = for n <- 1..1_000, do: BinaryFuse.new(Enum.map(1..50, &{n, &1})).seed
    assert Enum.count(seeds, &(&1 > 0)) in 20..80
    assert 1 in seeds and Enum.max(seeds) <= 4
  end

  test "only the items matter, not their order or number" do
    filter = BinaryFuse.new(1..1_000)
    assert BinaryFuse.new(1_000..1//-1) == filter
    assert BinaryFuse.new(Enum.shuffle(1..1_000)) == filter
    assert BinaryFuse.new(Enum.concat(1..1_000, 300..700)) == filter
    assert BinaryFuse.new(1..1_001) != filter
  end

  test "takes any enumerable, and any terms" do
    items = ["text", :atom, 1, 1.0, {1, [2]}, %{a: 1}, nil]
    filter = BinaryFuse.new(MapSet.new(items))
    assert filter == BinaryFuse.new(items)
    assert Enum.all?(items, &BinaryFuse.member?(filter, &1))
    assert BinaryFuse.new(Stream.map(1..10, & &1)) == BinaryFuse.new(Enum.to_list(1..10))
  end

  test "wrongly says yes as often as the fingerprints allow" do
    # About 3,906 and 15 expected, each with a margin of five standard deviations.
    for {bits, low, high} <- [{8, 3_594, 4_218}, {16, 0, 35}] do
      filter = BinaryFuse.new(1..10_000, bits)
      wrong = Enum.count(10_001..1_010_000, &BinaryFuse.member?(filter, &1))
      assert wrong in low..high
    end
  end

  test "an empty filter has next to nothing" do
    filter = BinaryFuse.new([], 16)
    assert Enum.count(1..10_000, &BinaryFuse.member?(filter, &1)) <= 5
    assert byte_size(filter.fingerprints) == 24
  end

  test "takes the space that the docs say" do
    for {count, most} <- [{100, 15.5}, {1_000, 12.5}, {10_000, 11.5}, {100_000, 10}] do
      per_item = 8 * byte_size(BinaryFuse.new(1..count).fingerprints) / count
      assert per_item <= most
      assert 8 * byte_size(BinaryFuse.new(1..count, 16).fingerprints) / count == 2 * per_item
    end
  end

  # Just after segments get twice as long there are fewest of them, and with the sizes
  # of the paper 1 attempt in 25 worked at 11,504 items, so some sets kept thousands
  # of hashes in the list.
  test "the first attempts work, also just after segments get longer" do
    for count <- [3_362, 11_193, 11_504, 37_273], set <- 1..4 do
      filter = BinaryFuse.new(for i <- 1..count, do: "id-#{set}-#{i}")
      assert filter.rest == []
      assert filter.seed <= 4, "seed #{filter.seed} for #{count} items"
    end
  end

  # No set of items is known that ends up here, so this makes one.
  test "items that the table misses are in the list" do
    filter = BinaryFuse.new(1..100)
    hashes = 1..100 |> Enum.map(&Hash.hash/1) |> Enum.sort()
    table = :binary.copy(<<0>>, byte_size(filter.fingerprints))
    missing = for hash <- hashes, hash >>> 50 != 0, do: hash
    filter = %{filter | fingerprints: table, rest: missing}

    assert length(missing) > 90
    assert BinaryFuse.valid?(filter)
    assert Enum.all?(1..100, &BinaryFuse.member?(filter, &1))
    assert {:ok, ^filter} = Codec.decode(Codec.encode(filter))
  end

  test "rejects other sizes of fingerprints" do
    for bits <- [0, 7, 8.0, 32, nil] do
      assert_raise FunctionClauseError, fn -> BinaryFuse.new([1], bits) end
    end
  end

  test "valid? tells well-formed filters from others" do
    filter = BinaryFuse.new(1..100)
    assert BinaryFuse.valid?(filter)
    assert BinaryFuse.valid?(%{filter | rest: [0, 5, (1 <<< 58) - 1]})
    # The last of the 32 seeds that are tried.
    assert BinaryFuse.valid?(%{filter | seed: 31})

    for change <- [
          %{bits: 16},
          %{bits: 8.0},
          %{bits: nil},
          %{seed: -1},
          %{seed: 32},
          %{seed: 1.0},
          %{segment_bits: 1},
          %{segment_bits: 17},
          %{segment_bits: "5"},
          %{segments: 0},
          %{segments: 65_537},
          %{segments: filter.segments + 1},
          %{segments: nil},
          %{fingerprints: filter.fingerprints <> <<0>>},
          %{fingerprints: <<>>},
          %{fingerprints: <<filter.fingerprints::binary, 1::1>>},
          %{fingerprints: nil},
          %{rest: [1, 1]},
          %{rest: [2, 1]},
          %{rest: [-1]},
          %{rest: [1 <<< 58]},
          %{rest: [1.0]},
          %{rest: [1 | 2]},
          %{rest: nil}
        ] do
      refute BinaryFuse.valid?(Map.merge(filter, change)), inspect(change)
    end

    for other <- [nil, %{}, Map.from_struct(filter), "text", Probably.HLL.new()] do
      refute BinaryFuse.valid?(other)
    end
  end

  test "round trips" do
    for bits <- [8, 16], count <- [0, 1, 2, 10, 1_000, 50_000] do
      filter = BinaryFuse.new(1..count//1, bits)
      assert Codec.decode(Codec.encode(filter)) == {:ok, filter}
    end
  end

  # If this fails, filters that are already stored become unreadable, or lose their
  # items. Do not change the expected values.
  test "the binary format never changes" do
    assert Base.encode16(Codec.encode(BinaryFuse.new(["ann", "bob"]))) ==
             "5052424C01090100" <>
               "547F428B" <>
               "08" <> "00" <> "02" <> "00000002" <> "00006600000000000000C20000000000"

    filter = %{BinaryFuse.new(["ann", "bob"], 16) | rest: [5, 1 <<< 57]}

    assert <<"PRBL", 1, 9, 1, 0, _::32, content::binary>> = Codec.encode(filter)

    assert Base.encode16(content) ==
             "10" <>
               "00" <>
               "02" <>
               "00000002" <>
               "0000000066D60000000000000000000000000000C2A500000000000000000000" <>
               "0000000000000005" <> "0200000000000000"
  end

  test "any single flipped bit is noticed" do
    encoded = Codec.encode(%{BinaryFuse.new(1..5) | rest: [7]})

    for i <- 0..(byte_size(encoded) - 1), bit <- 0..7 do
      corrupted = bxor(:binary.at(encoded, i), 1 <<< bit)
      rest = binary_part(encoded, i + 1, byte_size(encoded) - i - 1)
      assert {:error, _} = Codec.decode(binary_part(encoded, 0, i) <> <<corrupted>> <> rest)
    end
  end

  test "content that is no filter is refused, even with the right checksum" do
    filter = BinaryFuse.new(1..5)
    <<_::binary-size(12), content::binary>> = Codec.encode(filter)
    <<bits, seed, segment_bits, segments::32, table::binary>> = content
    assert Codec.decode(encoded(content)) == {:ok, filter}
    last_seed = <<bits, 31, segment_bits, segments::32, table::binary>>
    assert Codec.decode(encoded(last_seed)) == {:ok, %{filter | seed: 31}}

    for wrong <- [
          <<>>,
          <<bits, seed, segment_bits>>,
          <<9, seed, segment_bits, segments::32, table::binary>>,
          <<16, seed, segment_bits, segments::32, table::binary>>,
          <<bits, 32, segment_bits, segments::32, table::binary>>,
          <<bits, seed, 1, segments::32, table::binary>>,
          <<bits, seed, 17, segments::32, table::binary>>,
          <<bits, seed, 255, segments::32, table::binary>>,
          <<bits, seed, segment_bits, 0::32, table::binary>>,
          <<bits, seed, segment_bits, segments + 1::32, table::binary>>,
          <<bits, seed, segment_bits, 4_294_967_295::32, table::binary>>,
          content <> <<0>>,
          content <> <<2::64, 1::64>>,
          content <> <<1::64, 1::64>>,
          content <> <<1 <<< 58::64>>
        ] do
      assert Codec.decode(encoded(wrong)) == {:error, :corrupt}
    end
  end

  defp encoded(content) do
    sum = :erlang.phash2({{9, 0}, content}, 4_294_967_296)
    <<"PRBL", 1, 9, 1, 0, sum::32, content::binary>>
  end

  test "inspect is short" do
    assert inspect(BinaryFuse.new(1..1_000)) == "#Probably.BinaryFuse<bits: 8, bytes: 1536>"
  end
end
