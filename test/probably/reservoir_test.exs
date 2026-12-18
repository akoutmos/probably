defmodule Probably.ReservoirTest do
  use ExUnit.Case, async: true
  doctest Probably.Reservoir

  alias Probably.{Codec, Reservoir}

  # Items with numbers that are the same every time.
  defp drawn(items), do: Enum.map(items, &{&1, Probably.Hash.hash({:draw, &1})})

  defp from(size, drawn) do
    Enum.reduce(drawn, Reservoir.new(size), fn {item, random}, sketch ->
      Reservoir.add_random(sketch, item, random)
    end)
  end

  # How far a number of successes is from what is expected, in standard deviations.
  defp deviation(count, trials, chance),
    do: abs(count - trials * chance) / :math.sqrt(trials * chance * (1 - chance))

  # These hold for every input by proof. Here they also run on the real machine.
  test "the items with the lowest numbers are kept, in any order and any shards" do
    drawn = drawn(1..5_000)
    lowest = drawn |> Enum.sort_by(&elem(&1, 1)) |> Enum.map(&elem(&1, 0))

    for size <- [1, 7, 100, 4_999, 5_000, 5_001] do
      sketch = from(size, drawn)
      assert Reservoir.valid?(sketch)
      assert Reservoir.sample(sketch) == Enum.take(lowest, size)
      assert Reservoir.total(sketch) == 5_000
      assert from(size, Enum.reverse(drawn)) == sketch

      shards = drawn |> Enum.chunk_every(700) |> Enum.map(&from(size, &1))
      assert Enum.reduce(shards, &Reservoir.merge/2) == sketch
      assert List.foldr(shards, Reservoir.new(size), &Reservoir.merge/2) == sketch
    end
  end

  test "every item is as likely to be in the sample, wherever it was" do
    :rand.seed(:exsss, {1, 2, 3})
    runs = 4_000

    counts =
      for _ <- 1..runs, reduce: %{} do
        counts ->
          sample = Reservoir.sample(Reservoir.add_all(Reservoir.new(10), Enum.to_list(1..50)))
          assert length(sample) == 10
          Enum.reduce(sample, counts, &Map.update(&2, &1, 1, fn n -> n + 1 end))
      end

    for item <- 1..50, do: assert(deviation(counts[item], runs, 10 / 50) < 4.5)
  end

  # With fewer numbers there would be ties, which go to the lower item.
  test "items draw their numbers from all of 0..2**58 - 1" do
    :rand.seed(:exsss, {1, 2, 3})
    %{entries: entries} = Reservoir.add_all(Reservoir.new(10_000), Enum.to_list(1..10_000))
    randoms = Enum.map(entries, &elem(&1, 0))
    assert length(Enum.uniq(randoms)) == 10_000

    tenths = Enum.frequencies_by(randoms, &div(10 * &1, 2 ** 58))
    assert Map.keys(tenths) == Enum.to_list(0..9)
    for {_tenth, count} <- tenths, do: assert(deviation(count, 10_000, 0.1) < 4)
  end

  test "and stays so after merging a large one with a small one" do
    :rand.seed(:exsss, {4, 5, 6})
    runs = 1_000

    from_small =
      for _ <- 1..runs, reduce: 0 do
        sum ->
          large = Reservoir.add_all(Reservoir.new(20), Enum.to_list(1..450))
          small = Reservoir.add_all(Reservoir.new(20), Enum.to_list(451..500))
          sum + Enum.count(Reservoir.sample(Reservoir.merge(large, small)), &(&1 > 450))
      end

    assert deviation(from_small, runs * 20, 50 / 500) < 4.5
  end

  test "the sample is in random order" do
    :rand.seed(:exsss, {7, 8, 9})
    runs = 4_000

    first =
      for _ <- 1..runs, reduce: %{} do
        firsts ->
          [first | _] = Reservoir.sample(Enum.into(1..5, Reservoir.new(5)))
          Map.update(firsts, first, 1, &(&1 + 1))
      end

    for item <- 1..5, do: assert(deviation(first[item], runs, 1 / 5) < 4.5)
  end

  test "a seed repeats a sample" do
    sample = fn ->
      :rand.seed(:exsss, {1, 2, 3})
      Enum.into(1..1_000, Reservoir.new(10))
    end

    assert sample.() == sample.()
    refute sample.() == Enum.into(1..1_000, Reservoir.new(10))
  end

  test "merging again does not harm the sample" do
    left = from(10, drawn(1..100))
    right = from(10, drawn(101..200))
    merged = Reservoir.merge(left, right)
    again = Reservoir.merge(merged, right)
    assert Reservoir.sample(again) == Reservoir.sample(merged)
    assert Reservoir.total(merged) == 200
    assert Reservoir.total(again) == 300
  end

  test "an item can be in the sample more than once, but not with the same number" do
    sketch = from(5, [{"a", 1}, {"a", 2}, {"b", 2}, {"a", 1}])
    assert Reservoir.sample(sketch) == ["a", "a", "b"]
    assert Reservoir.total(sketch) == 4
    assert Reservoir.valid?(sketch)
  end

  test "totals stop at 2 ** 56 - 1" do
    full = %{Reservoir.new(2) | total: 2 ** 56 - 1}
    assert Reservoir.total(Reservoir.add(full, 1)) == 2 ** 56 - 1
    assert Reservoir.total(Reservoir.merge(full, full)) == 2 ** 56 - 1
  end

  test "items are integers of 64 bits and binaries, whatever is in them" do
    lowest = -(2 ** 63)
    items = [lowest, -1, 0, 2 ** 63 - 1, "", <<0, 255>>, "é", String.duplicate("x", 65_535)]
    sketch = Reservoir.add_all(Reservoir.new(), items)
    assert Enum.sort(Reservoir.sample(sketch)) == Enum.sort(items)
    assert Codec.decode(Codec.encode(sketch)) == {:ok, sketch}

    for item <- [lowest - 1, 2 ** 63, String.duplicate("x", 65_536), <<1::1>>, :a, 1.0, {1}, nil] do
      assert_raise ArgumentError, ~r/an integer of at most 64 bits/, fn ->
        Reservoir.add(sketch, item)
      end
    end
  end

  test "sizes and numbers are checked" do
    for size <- [0, -1, 10_001, 1.0] do
      assert_raise FunctionClauseError, fn -> Reservoir.new(Enum.at([size], 0)) end
    end

    for random <- [-1, 2 ** 58, 1.0, nil] do
      assert_raise FunctionClauseError, fn ->
        Reservoir.add_random(Reservoir.new(), 1, Enum.at([random], 0))
      end
    end

    assert_raise ArgumentError, ~r/different sizes/, fn ->
      Reservoir.merge(Reservoir.new(1), Reservoir.new(2))
    end
  end

  test "malformed sketches are not valid" do
    sketch = from(2, [{1, 10}, {"a", 20}])
    assert sketch.entries == [{20, "a"}, {10, 1}]
    assert Reservoir.valid?(sketch)

    for change <- [
          %{size: 0},
          %{size: 1},
          %{size: 2.0},
          %{size: 10_001},
          %{total: 1},
          %{total: 2 ** 56},
          %{total: 2.0},
          %{count: 1},
          %{count: 3},
          %{count: 2.0},
          %{entries: nil},
          %{entries: [{20, "a"}]},
          %{entries: [{10, 1}, {20, "a"}]},
          %{entries: [{20, "a"}, {20, "a"}]},
          %{entries: [{20, "a"}, {10, :a}]},
          %{entries: [{20, "a"}, {10, 1.0}]},
          %{entries: [{20, "a"}, {-1, 1}]},
          %{entries: [{2 ** 58, "a"}, {10, 1}]},
          %{entries: [{20, "a"} | {10, 1}]},
          %{entries: [{20, "a"}, 10]}
        ] do
      refute Reservoir.valid?(Map.merge(sketch, change)), inspect(change)
    end

    refute Reservoir.valid?(nil)
  end

  test "inspect stays short" do
    assert inspect(from(2, drawn(1..3))) == "#Probably.Reservoir<size: 2, total: 3>"
  end

  # Stored sketches depend on these exact values. If this test fails, existing
  # databases can no longer be read: add a new number for the sketch instead.
  test "the binary format never changes" do
    sketch = from(3, [{"b", 300}, {-1, 100}, {"a", 200}, {7, 400}])
    assert Reservoir.sample(sketch) == [-1, "a", "b"]

    assert Base.encode16(Codec.encode(sketch)) ==
             "5052424C01060000B56F97BD" <>
               "00030000000000000004" <>
               "01000162000000000000012C" <>
               "0100016100000000000000C8" <>
               "007FFFFFFFFFFFFFFF0000000000000064"
  end

  test "any single flipped bit is noticed" do
    encoded = Codec.encode(from(4, drawn(["ab", 1, -5, "", "x"])))

    for i <- 0..(byte_size(encoded) - 1), bit <- 0..7 do
      corrupted = Bitwise.bxor(:binary.at(encoded, i), Bitwise.bsl(1, bit))
      rest = binary_part(encoded, i + 1, byte_size(encoded) - i - 1)
      assert {:error, _} = Codec.decode(binary_part(encoded, 0, i) <> <<corrupted>> <> rest)
    end
  end

  # With a checksum that fits, so that it is the content that must be refused.
  test "content that is not a valid sketch is refused" do
    decode = fn content ->
      sum = :erlang.phash2({{6, 0}, content}, 4_294_967_296)
      Codec.decode(<<"PRBL", 1, 6, 0, 0, sum::32, content::binary>>)
    end

    header = <<2::16, 5::64>>
    entry = fn item, random -> <<0, item + 2 ** 63::64, random::64>> end
    assert {:ok, sketch} = decode.(header <> entry.(1, 20) <> entry.(2, 10))
    assert Reservoir.sample(sketch) == [2, 1]
    assert {:ok, _} = decode.(header)

    for content <- [
          "",
          <<2::16, 5::32>>,
          <<0::16, 5::64>>,
          <<2::16, 2 ** 56::64>>,
          # more items than the size, or than were added
          <<1::16, 5::64>> <> entry.(1, 20) <> entry.(2, 10),
          <<2::16, 1::64>> <> entry.(1, 20) <> entry.(2, 10),
          # not in order, the same twice, and a number that is too high
          header <> entry.(2, 10) <> entry.(1, 20),
          header <> entry.(1, 20) <> entry.(1, 20),
          header <> entry.(1, 2 ** 58),
          # a kind of item there is not, and items that end too soon
          header <> <<2, 0::64, 1::64>>,
          header <> binary_part(entry.(1, 20), 0, 16),
          header <> entry.(1, 20) <> <<0>>
        ] do
      assert decode.(content) == {:error, :corrupt}, inspect(content)
    end
  end
end
