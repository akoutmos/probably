defmodule Probably.BloomTest do
  use ExUnit.Case, async: true
  doctest Probably.Bloom

  alias Probably.{Bloom, Codec, Hash}

  # One more or one less block than fills the tree's levels, and a few between.
  @sizes [1, 2, 31, 32, 33, 1023, 1024, 1025, 1057, 32_768, 32_769, 33_793]

  # The error rate is a statement about random hashes, so it is measured rather
  # than proven, for several kinds of items. The bounds allow for four standard
  # deviations of chance, and for one filter being filled more unevenly than
  # filters are on average.
  test "the error rate is the one asked for" do
    kinds = [& &1, &"user-#{&1}", &{:user, &1}]

    for {items, rate} <- [{500, 0.01}, {20_000, 0.1}, {20_000, 0.01}, {20_000, 0.001}],
        kind <- kinds do
      filter = Enum.into(Stream.map(1..items, kind), Bloom.new(items, rate))
      probes = 200_000
      wrong = Enum.count((items + 1)..(items + probes), &Bloom.member?(filter, kind.(&1)))

      allowed = rate * 1.1 + 4 * :math.sqrt(rate / probes)
      allowed = if items < 1_000, do: allowed * 1.5, else: allowed

      assert wrong / probes < allowed, "#{wrong / probes} for #{items} items at #{rate}"
    end
  end

  # The error rate of the size `new/2` picks, worked out another way: for each bit
  # an item sets, how many bits of a block are set, as a distribution. A query's
  # bits are then all set with the chance (set / 896) ** hashes. This only adds
  # chances, while `new/2` also subtracts them, which can lose precision.
  test "the size is the smallest with the error rate asked for" do
    items = 1_000_000

    for rate <- [0.5, 0.1, 0.01, 0.001, 0.0001, 0.000001] do
      %Bloom{blocks: blocks, hashes: hashes} = Bloom.new(items, rate)
      assert expected_rate(items / blocks, hashes) <= rate * 1.000001
      assert expected_rate(items / (blocks - 1), hashes) > rate
    end
  end

  # With a Poisson number of items in a block, as they fall into blocks at random.
  defp expected_rate(load, hashes) do
    most = ceil(load + 14 * :math.sqrt(load) + 14)
    set = [1.0 | List.duplicate(0.0, 896)]

    {rate, _set, _chance} =
      Enum.reduce(0..most, {0.0, set, :math.exp(-load)}, fn items, {rate, set, chance} ->
        wrong =
          set
          |> Enum.with_index()
          |> Enum.reduce(0.0, fn {p, bits}, sum -> sum + p * (bits / 896) ** hashes end)

        set = Enum.reduce(1..hashes, set, fn _bit, set -> set_one(set) end)
        {rate + chance * wrong, set, chance * load / (items + 1)}
      end)

    rate
  end

  defp set_one(set) do
    Enum.zip_with([set, [0.0 | set], 0..896], fn [same, one_more, bits] ->
      same * bits / 896 + one_more * (896 - bits + 1) / 896
    end)
  end

  test "blocking costs few extra bits" do
    for {rate, most} <- [{0.1, 1.01}, {0.01, 1.03}, {0.001, 1.06}, {0.0001, 1.1}] do
      bits = Bloom.new(1_000_000, rate).blocks * 896
      best = -1_000_000 * :math.log(rate) / :math.log(2) ** 2
      assert bits / best < most
    end
  end

  test "filters of every depth find their items and merge" do
    for blocks <- @sizes do
      {left, right} = Enum.split(Enum.to_list(1..300), 100)
      all = Bloom.add_all(Bloom.sized(blocks, 5), left ++ right)
      assert Enum.all?(1..300, &Bloom.member?(all, &1))
      assert Bloom.valid?(all)

      empty = Bloom.sized(blocks, 5)
      assert Bloom.merge(Bloom.add_all(empty, left), Bloom.add_all(empty, right)) === all
      assert Codec.decode(Codec.encode(all)) === {:ok, all}
    end
  end

  test "an empty filter has no members" do
    refute Enum.any?(1..1_000, &Bloom.member?(Bloom.new(10), &1))
  end

  test "add_hash and member_hash? take hashes in 0..2**58 - 1, as add makes them" do
    filter = Bloom.new(100)

    for item <- [0, "a", {:user, 1}] do
      hash = Hash.hash(item)
      assert Bloom.add_hash(filter, hash) === Bloom.add(filter, item)
      assert Bloom.member_hash?(Bloom.add(filter, item), hash)
      refute Bloom.member_hash?(filter, hash)
    end

    for hash <- [0, 2 ** 58 - 1] do
      assert Bloom.member_hash?(Bloom.add_hash(filter, hash), hash)
    end

    for function <- [&Bloom.add_hash/2, &Bloom.member_hash?/2], hash <- [-1, 2 ** 58, 1.0] do
      assert_raise FunctionClauseError, fn -> function.(filter, hash) end
    end
  end

  test "sizes are checked" do
    assert_raise FunctionClauseError, fn -> Bloom.new(0) end

    # Error rates from 0.000001 to 0.5, as documented.
    for rate <- [0.0, 0.99e-6, 0.5000001, 0.9, nil] do
      assert_raise FunctionClauseError, fn -> Bloom.new(10, Enum.at([rate], 0)) end
    end

    assert %Bloom{} = Bloom.new(10, 1.0e-6)
    assert %Bloom{} = Bloom.new(10, 0.5)
    assert_raise FunctionClauseError, fn -> Bloom.sized(0, 1) end
    assert_raise FunctionClauseError, fn -> Bloom.sized(1, 33) end
    assert_raise ArgumentError, ~r/is too large/, fn -> Bloom.new(10 ** 12) end

    for hash <- [-1, 2 ** 58, 1.0], function <- [&Bloom.add_hash/2, &Bloom.member_hash?/2] do
      assert_raise FunctionClauseError, fn -> function.(Bloom.sized(1, 3), Enum.at([hash], 0)) end
    end
  end

  test "a filter can be as large as the tree allows, and no larger" do
    too_large? = fn items ->
      try do
        Bloom.new(items)
        false
      rescue
        ArgumentError -> true
      end
    end

    # The most items there is room for, found by halving.
    {most, _} =
      Enum.reduce_while(1..64, {1, 10 ** 12}, fn
        _, {low, high} when high - low <= 1 ->
          {:halt, {low, high}}

        _, {low, high} ->
          middle = div(low + high, 2)
          {:cont, if(too_large?.(middle), do: {low, middle}, else: {middle, high})}
      end)

    assert Bloom.new(most).blocks == 2 ** 25

    message = "a Bloom filter for #{most + 1} items at an error rate of 0.01 is too large"
    assert_raise ArgumentError, message, fn -> Bloom.new(most + 1) end
  end

  # Where an item's bits are in the encoded filter, also when the tree has several
  # levels: in its block, which is the hash modulo the number of blocks, and as they
  # would be in a filter of one block.
  test "items are in their block, whatever the depth of the tree" do
    for blocks <- [33, 1_057, 32_769], hash <- [0, 123_456_789_012_345, 2 ** 58 - 1] do
      <<_header::binary-size(12), block::binary>> =
        Codec.encode(Bloom.add_hash(Bloom.sized(1, 5), hash))

      <<_header::binary-size(12), words::binary>> =
        Codec.encode(Bloom.add_hash(Bloom.sized(blocks, 5), hash))

      at = rem(hash, blocks)
      zeros = &:binary.copy(<<0>>, 112 * &1)
      assert words == zeros.(at) <> block <> zeros.(blocks - at - 1)
    end
  end

  test "merging different sizes raises" do
    assert_raise ArgumentError, ~r/different sizes/, fn ->
      Bloom.merge(Bloom.sized(4, 3), Bloom.sized(5, 3))
    end

    assert_raise ArgumentError, ~r/different sizes/, fn ->
      Bloom.merge(Bloom.sized(4, 3), Bloom.sized(4, 4))
    end
  end

  test "malformed filters are not valid" do
    filter = Bloom.add_all(Bloom.sized(40, 5), Enum.to_list(1..50))
    [node, last] = Tuple.to_list(filter.tree)
    block = elem(node, 0)

    trees = [
      nil,
      {},
      {node},
      {last, node},
      {node, last, last},
      {put_elem(node, 0, nil), last},
      {put_elem(node, 0, {}), last},
      {put_elem(node, 0, put_elem(block, 0, -1)), last},
      {put_elem(node, 0, put_elem(block, 0, 1.0)), last},
      {put_elem(node, 0, put_elem(block, 0, 2 ** 56)), last}
    ]

    for tree <- trees, do: refute(Bloom.valid?(%{filter | tree: tree}))
    refute Bloom.valid?(%{filter | blocks: 41})
    refute Bloom.valid?(%{filter | hashes: 0})
    refute Bloom.valid?(nil)
  end

  test "inspect stays short" do
    assert inspect(Bloom.sized(2, 7)) == "#Probably.Bloom<bits: 1792, hashes: 7>"
  end

  # Columns hold filters of the size `new/2` gave when they were made, and filters
  # of another size do not merge with them. If this test fails, no stored filter
  # can be added to any more.
  test "the sizes never change" do
    for {items, rate, blocks, hashes} <- [
          {1, 0.01, 1, 7},
          {1_000, 0.01, 11, 7},
          {100_000, 0.1, 539, 3},
          {1_000_000, 0.5, 1611, 1},
          {1_000_000, 0.01, 10_921, 7},
          {1_000_000, 0.001, 16_808, 10},
          {1_000_000, 0.0001, 23_234, 12},
          {1_000_000, 0.000001, 38_489, 17}
        ] do
      assert %Bloom{blocks: ^blocks, hashes: ^hashes} = Bloom.new(items, rate)
    end
  end

  # The same goes for other machines: a filter made on a server must merge with one
  # made on a laptop. The largest counts show the sizes to 8 digits, so a machine
  # that rounds differently fails here.
  test "the sizes are the same on every machine" do
    items = [1, 1_000, 123_456, 10_000_000, 765_432_109]

    for {rate, hashes, sizes} <- [
          {0.5, 1, [1, 2, 199, 16_102, 1_232_462]},
          {0.1, 3, [1, 6, 665, 53_840, 4_121_021]},
          {0.05, 4, [1, 8, 867, 70_178, 5_371_639]},
          {0.01, 7, [1, 11, 1349, 109_207, 8_358_986]},
          {0.001, 10, [1, 17, 2075, 168_075, 12_864_983]},
          {0.0001, 12, [1, 24, 2869, 232_339, 17_783_905]},
          {0.00001, 15, [1, 31, 3753, 303_949, 23_265_206]},
          {0.000001, 17, [1, 39, 4752, 384_890, 29_460_653]}
        ],
        {items, blocks} <- Enum.zip(items, sizes) do
      assert %Bloom{blocks: ^blocks, hashes: ^hashes} = Bloom.new(items, rate)
    end
  end

  # Stored filters depend on these exact values. If this test fails, existing
  # databases can no longer be read: add a new number for the sketch instead.
  test "the binary format never changes" do
    assert Base.encode16(Codec.encode(Bloom.add_all(Bloom.sized(1, 3), ["a", "b", "c"]))) ==
             "5052424C01020103FCE80BBC00000000000000000000000000000800000000040000" <>
               "00000000000000000400000000080000010000000000000000010000000000000000" <>
               "00000000002000000000000000000000000000000800000000000000000000000000" <>
               "00000000000000000000000000000080000000000000"
  end

  test "any single flipped bit is noticed" do
    encoded = Codec.encode(Bloom.add_all(Bloom.sized(2, 5), Enum.to_list(1..100)))

    for i <- 0..(byte_size(encoded) - 1), bit <- 0..7 do
      corrupted = Bitwise.bxor(:binary.at(encoded, i), Bitwise.bsl(1, bit))
      rest = binary_part(encoded, i + 1, byte_size(encoded) - i - 1)
      assert {:error, _} = Codec.decode(binary_part(encoded, 0, i) <> <<corrupted>> <> rest)
    end
  end

  test "missing or extra content is noticed" do
    encoded = Codec.encode(Bloom.sized(3, 5))
    assert Codec.decode(encoded <> <<0>>) == {:error, :corrupt}
    assert Codec.decode(binary_part(encoded, 0, 12 + 2 * 112)) == {:error, :corrupt}
    assert Codec.decode(binary_part(encoded, 0, 12)) == {:error, :corrupt}
  end

  # With a checksum that fits, so that it is the content that must be refused, and
  # decoding must not raise.
  test "content that is not a valid filter is refused" do
    decode = fn hashes, words ->
      sum = :erlang.phash2({{2, hashes}, words}, 4_294_967_296)
      Codec.decode(<<"PRBL", 1, 2, 1, hashes, sum::32, words::binary>>)
    end

    block = :binary.copy(<<0>>, 112)
    assert decode.(3, block) == {:ok, Bloom.sized(1, 3)}
    assert decode.(32, block <> block) == {:ok, Bloom.sized(2, 32)}

    for {hashes, words} <- [
          # a number of bits per item there is not
          {0, block},
          {33, block},
          # no blocks, and blocks that are not whole
          {3, ""},
          {3, binary_part(block, 0, 111)},
          {3, block <> <<0>>}
        ] do
      assert decode.(hashes, words) == {:error, :corrupt}
    end
  end
end
