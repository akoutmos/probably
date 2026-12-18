defmodule Probably.CountMinTest do
  use ExUnit.Case, async: true
  doctest Probably.CountMin

  alias Probably.{Codec, CountMin, Hash}

  @max 2 ** 56 - 1

  # Items as they often are in practice: a few make up most of the total.
  defp skewed(items), do: for(n <- 1..items, do: {"item-#{n}", div(100_000, n) + 1})

  defp add_amounts(sketch, amounts),
    do: Enum.reduce(amounts, sketch, fn {item, n}, sketch -> CountMin.add(sketch, item, n) end)

  # How far off estimates are is a statement about random hashes, so it is
  # measured rather than proven.
  test "errors stay within what was asked for" do
    for {error, confidence} <- [{0.01, 0.9}, {0.001, 0.99}, {0.0005, 0.999}] do
      amounts = skewed(50_000)
      total = amounts |> Enum.map(&elem(&1, 1)) |> Enum.sum()
      sketch = add_amounts(CountMin.new(error, confidence), amounts)

      off = for {item, n} <- amounts, do: CountMin.estimate(sketch, item) - n
      assert Enum.all?(off, &(&1 >= 0))

      too_high = Enum.count(off, &(&1 > error * total)) / length(off)
      assert too_high <= 1 - confidence, "#{too_high} at #{error} and #{confidence}"
    end
  end

  # The confidence relies on rows being independent. An estimate is off when all
  # rows collide, which for one other item and 4 rows of 16 has a chance of one in
  # 65,536. Picking counters by double hashing makes it one in 256.
  test "rows collide independently" do
    for kind <- [& &1, &"user-#{&1}", &{:user, &1}] do
      sketch = CountMin.add(CountMin.sized(16, 4), kind.(0))
      wrong = Enum.count(1..500_000, &(CountMin.estimate(sketch, kind.(&1)) > 0))
      assert wrong < 30, "#{wrong} collisions, where about 8 are expected"
    end
  end

  test "sketches of every depth of the tree count and merge" do
    # One or a few more or less rows of blocks than fill the tree's levels.
    for {width, depth} <- [{1, 1}, {16 * 31, 1}, {16 * 33, 1}, {16 * 205, 5}, {16 * 8_193, 4}] do
      empty = CountMin.sized(width, depth)
      {left, right} = Enum.split(Enum.to_list(1..300), 100)
      all = CountMin.add_all(empty, left ++ right)
      assert CountMin.valid?(all)
      assert Enum.all?(1..300, &(CountMin.estimate(all, &1) >= 1))
      assert CountMin.merge(Enum.into(left, empty), Enum.into(right, empty)) === all
      assert Codec.decode(Codec.encode(all)) === {:ok, all}
    end
  end

  test "amounts are counted, and zero changes nothing" do
    sketch = CountMin.new() |> CountMin.add("a", 5) |> CountMin.add("a", 2)
    assert CountMin.estimate(sketch, "a") == 7
    assert CountMin.add(sketch, "b", 0) == sketch
    assert_raise FunctionClauseError, fn -> CountMin.add(sketch, "a", -1) end
  end

  test "add_hash and estimate_hash take hashes in 0..2**58 - 1, as add makes them" do
    sketch = CountMin.new()

    for item <- [0, "a", {:user, 1}] do
      hash = Hash.hash(item)
      assert CountMin.add_hash(sketch, hash) === CountMin.add(sketch, item)
      assert CountMin.add_hash(sketch, hash, 3) === CountMin.add(sketch, item, 3)
      assert CountMin.estimate_hash(CountMin.add(sketch, item, 3), hash) == 3
    end

    for hash <- [0, 2 ** 58 - 1] do
      assert CountMin.estimate_hash(CountMin.add_hash(sketch, hash), hash) == 1
    end

    for function <- [&CountMin.add_hash/2, &CountMin.estimate_hash/2],
        hash <- [-1, 2 ** 58, 1.0] do
      assert_raise FunctionClauseError, fn -> function.(sketch, hash) end
    end
  end

  test "merging again counts again" do
    sketch = CountMin.add(CountMin.new(), "a", 3)
    assert CountMin.estimate(CountMin.merge(sketch, sketch), "a") == 6
  end

  test "counters stop when they are full" do
    full = CountMin.add(CountMin.new(), "a", 2 ** 70)
    assert CountMin.estimate(full, "a") == @max
    assert CountMin.add(full, "a") == full
    assert CountMin.estimate(CountMin.merge(full, full), "a") == @max
    assert CountMin.valid?(full)
    assert Codec.decode(Codec.encode(full)) == {:ok, full}
  end

  test "sizes are checked" do
    # Errors from 0.000001 to 0.5, and confidences from 0.5 to 0.999999, as documented.
    for error <- [0.0, 0.99e-6, 0.5000001, 0.6, nil] do
      assert_raise FunctionClauseError, fn -> CountMin.new(Enum.at([error], 0)) end
    end

    for confidence <- [0.49, 0.9999991, 1, nil] do
      assert_raise FunctionClauseError, fn -> CountMin.new(0.01, Enum.at([confidence], 0)) end
    end

    assert %CountMin{} = CountMin.new(0.5, 0.5)
    assert %CountMin{} = CountMin.new(0.01, 0.999999)

    for hash <- [-1, 2 ** 58, 1.0] do
      sketch = CountMin.sized(16, 2)
      assert_raise FunctionClauseError, fn -> CountMin.add_hash(sketch, Enum.at([hash], 0)) end

      assert_raise FunctionClauseError, fn ->
        CountMin.estimate_hash(sketch, Enum.at([hash], 0))
      end
    end

    assert_raise FunctionClauseError, fn -> CountMin.sized(0, 1) end
    assert_raise FunctionClauseError, fn -> CountMin.sized(16, 0) end
    assert_raise FunctionClauseError, fn -> CountMin.sized(16, 33) end
    assert_raise FunctionClauseError, fn -> CountMin.sized(2 ** 29, 2) end
    assert CountMin.sized(17, 3) == CountMin.sized(32, 3)
  end

  test "merging different sizes raises" do
    for other <- [CountMin.sized(32, 2), CountMin.sized(16, 3)] do
      assert_raise ArgumentError, ~r/different sizes/, fn ->
        CountMin.merge(CountMin.sized(16, 2), other)
      end
    end
  end

  test "malformed sketches are not valid" do
    sketch = CountMin.add(CountMin.sized(16, 2), 1)
    [first, second] = Tuple.to_list(sketch.tree)

    for tree <- [nil, {}, {first}, {first, put_elem(second, 0, -1)}, {first, {}}] do
      refute CountMin.valid?(%{sketch | tree: tree})
    end

    for width <- [0, -16, 17, 32, 16.0], do: refute(CountMin.valid?(%{sketch | width: width}))
    for depth <- [0, 1, 3, 33], do: refute(CountMin.valid?(%{sketch | depth: depth}))
    refute CountMin.valid?(nil)
  end

  test "inspect stays short" do
    assert inspect(CountMin.new()) == "#Probably.CountMin<width: 2720, depth: 5>"
  end

  # Columns hold sketches of the size `new/2` gave when they were made, and
  # sketches of another size do not merge with them. If this test fails, no stored
  # sketch can be added to any more.
  test "the sizes never change" do
    for {error, confidence, width, depth} <- [
          {0.5, 0.5, 16, 1},
          {0.1, 0.9, 32, 3},
          {0.01, 0.99, 272, 5},
          {0.001, 0.99, 2_720, 5},
          {0.001, 0.999, 2_720, 7},
          {0.0001, 0.9999, 27_184, 10},
          {0.000001, 0.999999, 2_718_288, 14}
        ] do
      assert %CountMin{width: ^width, depth: ^depth} = CountMin.new(error, confidence)
    end
  end

  # Stored sketches depend on these exact values. If this test fails, existing
  # databases can no longer be read: add a new number for the sketch instead.
  test "the binary format never changes" do
    sketch =
      CountMin.sized(16, 2) |> CountMin.add_all(["a", "b", "a"]) |> CountMin.add("c", 1_000)

    assert Base.encode16(Codec.encode(sketch)) ==
             "5052424C010301023DAA446B00000000000000000000000000000000000000000000" <>
               "00000000000000000000000002000000000000000000000000000000000000000000" <>
               "00000000000000000000000000000000000000000000000000000000000000000003" <>
               "E8000000000000000000000000000000000000000001000000000000000000000000" <>
               "000000000000000000000000000003E8000000000000000000000000000000000000" <>
               "00000000000000000000000000000000000000000000000000000000000000000000" <>
               "0000000100000000000000000000000000000000000000000200000000000000"
  end

  test "any single flipped bit is noticed" do
    encoded = Codec.encode(CountMin.add_all(CountMin.sized(16, 3), Enum.to_list(1..100)))

    for i <- 0..(byte_size(encoded) - 1), bit <- 0..7 do
      corrupted = Bitwise.bxor(:binary.at(encoded, i), Bitwise.bsl(1, bit))
      rest = binary_part(encoded, i + 1, byte_size(encoded) - i - 1)
      assert {:error, _} = Codec.decode(binary_part(encoded, 0, i) <> <<corrupted>> <> rest)
    end
  end

  test "missing or extra content is noticed" do
    encoded = Codec.encode(CountMin.sized(16, 3))
    assert Codec.decode(encoded <> <<0>>) == {:error, :corrupt}
    assert Codec.decode(binary_part(encoded, 0, 12 + 2 * 112)) == {:error, :corrupt}
    assert Codec.decode(binary_part(encoded, 0, 12)) == {:error, :corrupt}
  end

  # With a checksum that fits, so that it is the content that must be refused, and
  # decoding must not raise.
  test "content that is not a valid sketch is refused" do
    decode = fn depth, words ->
      sum = :erlang.phash2({{3, depth}, words}, 4_294_967_296)
      Codec.decode(<<"PRBL", 1, 3, 1, depth, sum::32, words::binary>>)
    end

    block = :binary.copy(<<0>>, 112)
    assert decode.(1, block) == {:ok, CountMin.sized(16, 1)}
    assert decode.(2, block <> block <> block <> block) == {:ok, CountMin.sized(32, 2)}

    for {depth, words} <- [
          # depths there are not
          {0, block},
          {33, :binary.copy(block, 33)},
          # no blocks, blocks that are not whole, and rows that are not
          {1, ""},
          {1, block <> <<0>>},
          {2, block},
          {2, block <> block <> block}
        ] do
      assert decode.(depth, words) == {:error, :corrupt}
    end
  end
end
