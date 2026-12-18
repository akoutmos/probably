defmodule Probably.MinHashTest do
  use ExUnit.Case, async: true
  doctest Probably.MinHash

  alias Probably.{Codec, Hash, MinHash}

  # Two sets of `n` items each that have `common` items in both.
  defp pair(slots, n, common, kind) do
    empty = MinHash.new(slots)

    {Enum.into(Stream.map(1..n, kind), empty),
     Enum.into(Stream.map((n - common + 1)..(2 * n - common), kind), empty)}
  end

  # How close the similarity is depends on random hashes, so it is measured rather
  # than proven: the typical error over many pairs, and that they are not off in
  # the same direction.
  test "the similarity is as close as promised" do
    slots = 256
    most = 0.5 / :math.sqrt(slots)

    for {n, common} <- [{10, 5}, {200, 100}, {200, 20}, {3_000, 2_000}] do
      expected = common / (2 * n - common)

      errors =
        for round <- 1..150 do
          {a, b} = pair(slots, n, common, &{round, &1})
          MinHash.similarity(a, b) - expected
        end

      typical = :math.sqrt(Enum.sum(Enum.map(errors, &(&1 * &1))) / length(errors))
      average = Enum.sum(errors) / length(errors)
      assert typical < most * 1.2, "typically off by #{typical} for #{common} of #{n}"
      assert abs(average) < 4 * most / :math.sqrt(length(errors)), "off by #{average} on average"
    end
  end

  test "it does not depend on the kind of item" do
    for kind <- [& &1, &"user-#{&1}", &{:user, &1}] do
      {a, b} = pair(4_096, 20_000, 10_000, kind)
      assert_in_delta MinHash.similarity(a, b), 1 / 3, 0.04
    end
  end

  test "sets with nothing in common are not similar" do
    {a, b} = pair(1_024, 5_000, 0, & &1)
    assert MinHash.similarity(a, b) == 0.0
    assert MinHash.similarity(a, MinHash.new()) == 0.0
  end

  test "equal sets are fully similar, empty ones included" do
    a = MinHash.add_all(MinHash.new(), Enum.to_list(1..5_000))
    b = MinHash.add_all(MinHash.new(), Enum.to_list(5_000..1//-1) ++ [1, 2, 3])
    assert a === b
    assert MinHash.similarity(a, b) === 1.0
    assert MinHash.similarity(MinHash.new(), MinHash.new()) === 1.0
  end

  test "sketches of every depth of the tree compare and merge" do
    # One or a few more or less blocks than fill the tree's levels.
    for blocks <- [1, 2, 31, 32, 33, 1_023, 1_024, 1_025, 4_096] do
      empty = MinHash.new(16 * blocks)
      left = Enum.into(1..300, empty)
      right = Enum.into(201..500, empty)
      assert MinHash.valid?(left)
      assert MinHash.merge(left, right) === Enum.into(1..500, empty)
      assert Codec.decode(Codec.encode(left)) === {:ok, left}

      slots = for sketch <- [left, right], do: slots(sketch)
      pairs = slots |> Enum.zip() |> Enum.reject(&(&1 == {0, 0}))
      same = Enum.count(pairs, fn {x, y} -> x == y end)
      assert MinHash.similarity(left, right) === same / length(pairs)
    end
  end

  defp slots(sketch) do
    <<_header::binary-size(12), words::binary>> = Codec.encode(sketch)
    for <<word::56 <- words>>, do: word
  end

  test "add_hash takes hashes in 0..2**58 - 1, as add makes them" do
    sketch = MinHash.new(16)

    for item <- [0, "a", {:user, 1}] do
      assert MinHash.add_hash(sketch, Hash.hash(item)) === MinHash.add(sketch, item)
    end

    # The remainder picks the slot, which keeps the highest quotient, plus one.
    assert slots(MinHash.add_hash(sketch, 0)) == [1 | List.duplicate(0, 15)]
    higher = MinHash.add_hash(MinHash.add_hash(sketch, 16 * 5 + 3), 16 * 2 + 3)
    assert slots(higher) == List.duplicate(0, 3) ++ [6 | List.duplicate(0, 12)]

    # With the fewest slots, the largest hash leaves 2 ** 54, which a word still holds.
    top = MinHash.add_hash(sketch, 2 ** 58 - 1)
    assert slots(top) == List.duplicate(0, 15) ++ [2 ** 54]
    assert MinHash.valid?(top)
    assert Codec.decode(Codec.encode(top)) == {:ok, top}

    for hash <- [-1, 2 ** 58, 1.0] do
      assert_raise FunctionClauseError, fn -> MinHash.add_hash(sketch, Enum.at([hash], 0)) end
    end
  end

  test "sizes are checked" do
    for slots <- [0, -1, 65_537, 1.0] do
      assert_raise FunctionClauseError, fn -> MinHash.new(Enum.at([slots], 0)) end
    end

    assert MinHash.new(17) == MinHash.new(32)
    assert MinHash.new(65_536).slots == 65_536

    for hash <- [-1, 2 ** 58, 1.0] do
      assert_raise FunctionClauseError, fn ->
        MinHash.add_hash(MinHash.new(16), Enum.at([hash], 0))
      end
    end
  end

  # Where an item is in the encoded sketch, also when the tree has several levels: the
  # hash modulo the number of slots picks the slot, and the rest of it plus one is the
  # value there.
  test "items are in their slot, whatever the depth of the tree" do
    for blocks <- [33, 1_025, 4_096], hash <- [0, 123_456_789_012_345, 2 ** 58 - 1] do
      slots = 16 * blocks

      expected =
        for slot <- 0..(slots - 1),
            do: if(slot == rem(hash, slots), do: div(hash, slots) + 1, else: 0)

      assert slots(MinHash.add_hash(MinHash.new(slots), hash)) == expected
    end
  end

  test "comparing or merging different sizes raises" do
    for function <- [&MinHash.merge/2, &MinHash.similarity/2] do
      assert_raise ArgumentError, ~r/different numbers of slots/, fn ->
        function.(MinHash.new(16), MinHash.new(32))
      end
    end
  end

  test "malformed sketches are not valid" do
    sketch = MinHash.add(MinHash.new(32), 1)
    [first, second] = Tuple.to_list(sketch.tree)

    for tree <- [nil, {}, {first}, {first, put_elem(second, 0, -1)}, {first, {}}] do
      refute MinHash.valid?(%{sketch | tree: tree})
    end

    for slots <- [0, 16, 31, 33, 48, 32.0], do: refute(MinHash.valid?(%{sketch | slots: slots}))
    refute MinHash.valid?(nil)

    # One block more than the most slots there can be, in a tree that is right for it.
    tree = Probably.Blocks.new(4_097)
    assert Probably.Blocks.valid?(tree, 4_097)
    refute MinHash.valid?(%MinHash{slots: 65_552, tree: tree})
  end

  test "inspect stays short" do
    assert inspect(MinHash.new()) == "#Probably.MinHash<slots: 1024>"
  end

  # Stored sketches depend on these exact values. If this test fails, existing
  # databases can no longer be read: add a new number for the sketch instead.
  test "the binary format never changes" do
    assert Base.encode16(Codec.encode(MinHash.add_all(MinHash.new(16), ["a", "b", "c"]))) ==
             "5052424C010401000B7BDF6500000000000000000000000000000000000000000000" <>
               "00000000000000000000000000000000000000000000000000000000000000000000" <>
               "000000000000000000000000000008C8249841DEB90000000000000017AE4EA3ED51" <>
               "0C0000000000000028438FFD5ECBE900000000000000"
  end

  test "any single corrupted byte is noticed" do
    encoded = Codec.encode(MinHash.add_all(MinHash.new(32), Enum.to_list(1..100)))

    for i <- 0..(byte_size(encoded) - 1), bit <- 0..7 do
      corrupted = Bitwise.bxor(:binary.at(encoded, i), Bitwise.bsl(1, bit))
      rest = binary_part(encoded, i + 1, byte_size(encoded) - i - 1)
      assert {:error, _} = Codec.decode(binary_part(encoded, 0, i) <> <<corrupted>> <> rest)
    end
  end

  test "missing or extra content is noticed" do
    encoded = Codec.encode(MinHash.new(32))
    assert Codec.decode(encoded <> <<0>>) == {:error, :corrupt}
    assert Codec.decode(binary_part(encoded, 0, 12 + 112)) == {:error, :corrupt}
    assert Codec.decode(binary_part(encoded, 0, 12)) == {:error, :corrupt}

    # With a checksum that fits, so that it is the content that must be refused.
    decode = fn words ->
      sum = :erlang.phash2({{4, 0}, words}, 4_294_967_296)
      Codec.decode(<<"PRBL", 1, 4, 1, 0, sum::32, words::binary>>)
    end

    block = :binary.copy(<<0>>, 112)
    assert decode.(block) == {:ok, MinHash.new(16)}

    for words <- ["", binary_part(block, 0, 111), block <> <<0>>, :binary.copy(block, 4_097)] do
      assert decode.(words) == {:error, :corrupt}
    end
  end
end
