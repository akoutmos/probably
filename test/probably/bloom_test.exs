defmodule Probably.BloomTest do
  use ExUnit.Case, async: true
  doctest Probably.Bloom

  alias Probably.{Bloom, Codec, Hash}

  # One more or one less block than fills the tree's levels, and a few between.
  @sizes [1, 2, 31, 32, 33, 1023, 1024, 1025, 1057, 32_768, 32_769, 33_793]

  # The error rate is a statement about random hashes, so it is measured rather
  # than proven, for several kinds of items. The bounds allow for four standard
  # deviations of chance and for filters being filled a bit unevenly.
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
    assert_raise FunctionClauseError, fn -> Bloom.new(10, 0.0) end
    assert_raise FunctionClauseError, fn -> Bloom.new(10, 0.9) end
    assert_raise FunctionClauseError, fn -> Bloom.sized(0, 1) end
    assert_raise FunctionClauseError, fn -> Bloom.sized(1, 33) end
    assert_raise ArgumentError, ~r/is too large/, fn -> Bloom.new(10 ** 12) end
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
          {1_000_000, 0.01, 10_905, 7},
          {1_000_000, 0.001, 16_769, 10},
          {1_000_000, 0.0001, 23_167, 12},
          {1_000_000, 0.000001, 38_314, 17}
        ] do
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

  test "any single corrupted byte is noticed" do
    encoded = Codec.encode(Bloom.add_all(Bloom.sized(2, 5), Enum.to_list(1..100)))

    for i <- 0..(byte_size(encoded) - 1) do
      corrupted = Bitwise.bxor(:binary.at(encoded, i), 1)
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
end
