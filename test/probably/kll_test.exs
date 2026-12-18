defmodule Probably.KLLTest do
  use ExUnit.Case, async: true
  doctest Probably.KLL

  alias Probably.{Codec, KLL}

  # Numbers that are skewed, like response times, and the same every time.
  defp skewed(count) do
    for n <- 1..count do
      part = :erlang.phash2({:skewed, n}, 1_000_000) / 1_000_000
      trunc(20 / (1.001 - part))
    end
  end

  # How far `at_most/2` is off, at 99 places: above zero when it is too high.
  defp errors(sketch, items) do
    sorted = List.to_tuple(Enum.sort(items))
    total = tuple_size(sorted)

    for percent <- 1..99 do
      value = elem(sorted, div(percent * total, 100))
      exact = Enum.count(items, &(&1 <= value))
      {KLL.at_most(sketch, value) - exact, exact, value}
    end
  end

  defp assert_right(sketch, items) do
    assert KLL.valid?(sketch)
    assert KLL.total(sketch) == length(items)
    assert KLL.quantiles(sketch, [0, 1]) == [Enum.min(items), Enum.max(items)]
    limit = KLL.error(sketch)
    assert limit == max(sketch.over, sketch.under)

    # Too high by at most `over`, and too low by at most `under`.
    for {off, _exact, _value} <- errors(sketch, items) do
      assert -sketch.under <= off and off <= sketch.over
    end

    # A quantile is an item that was added, with a rank that is close enough.
    for share <- [0.001, 0.1, 0.5, 0.9, 0.99, 0.999] do
      item = KLL.quantile(sketch, share)
      rank = max(ceil(share * length(items)), 1)
      assert item in items
      assert Enum.count(items, &(&1 <= item)) + limit >= rank
      assert Enum.count(items, &(&1 < item)) < rank + limit
    end
  end

  # These hold for every input by proof. Here they also run on the real machine.
  test "ranks are as close as promised, in any order of items" do
    items = skewed(20_000)

    for size <- [64, 100, 200], items <- [items, Enum.sort(items), Enum.sort(items, :desc)] do
      assert_right(KLL.add_all(KLL.new(size), items), items)
    end
  end

  test "and stay so after merging, in any shape" do
    items = skewed(20_000)
    shards = items |> Enum.chunk_every(700) |> Enum.map(&Enum.into(&1, KLL.new(64)))
    assert_right(Enum.reduce(shards, &KLL.merge/2), items)

    by_halves =
      Stream.iterate(shards, fn shards ->
        shards
        |> Enum.chunk_every(2)
        |> Enum.map(fn pair -> Enum.reduce(pair, &KLL.merge/2) end)
      end)
      |> Enum.find(&(length(&1) == 1))
      |> hd()

    assert_right(by_halves, items)
  end

  test "quantiles are exact while every item is there" do
    for {items, median, p90} <- [
          {[1], 1, 1},
          {[2, 1], 1, 2},
          {[3, 1, 2], 2, 3},
          {Enum.to_list(199..1//-1), 100, 180}
        ] do
      sketch = KLL.add_all(KLL.new(200), items)
      assert KLL.error(sketch) == 0
      assert KLL.quantiles(sketch, [0.5, 0.9]) == [median, p90]
      assert KLL.quantile(sketch, 0.5) == median
      for item <- items, do: assert(KLL.at_most(sketch, item) == item)
    end

    full = KLL.add(KLL.add_all(KLL.new(200), Enum.to_list(1..199)), 200)
    assert KLL.error(full) == 1
  end

  test "there is nothing to say about an empty sketch" do
    assert KLL.quantile(KLL.new(), 0.5) == nil
    assert KLL.quantiles(KLL.new(), [0, 1]) == [nil, nil]
    assert KLL.at_most(KLL.new(), 1) == 0
    assert KLL.error(KLL.new()) == 0
  end

  # The typical error is 0.27% for the default size, and follows 1 / size.
  test "the typical error is far below the limit" do
    for {size, typical} <- [{100, 0.0055}, {200, 0.003}, {400, 0.0016}] do
      runs = 20

      {squares, share} =
        1..runs
        |> Task.async_stream(
          fn run ->
            items = for n <- 1..50_000, do: :erlang.phash2({run, n})
            sketch = KLL.add_all(KLL.new(size), items)
            sorted = List.to_tuple(Enum.sort(items))

            squares =
              for percent <- 1..99 do
                rank = percent * 500
                ((KLL.at_most(sketch, elem(sorted, rank - 1)) - rank) / 50_000) ** 2
              end

            {Enum.sum(squares) / 99, KLL.error(sketch) / 50_000}
          end,
          timeout: :infinity
        )
        |> Enum.reduce({0, 0}, fn {:ok, {squares, share}}, {a, b} -> {a + squares, b + share} end)

      error = :math.sqrt(squares / runs)
      assert error < 1.25 * typical
      assert error < share / runs / 5
    end
  end

  # If the hash did not depend on the total, every lot of a stream that repeats would
  # be off in the same direction. That showed at a size of 8, when sizes started there:
  # the worst of 99 ranks was off by more than 30% in 32 of 45 such streams, and with
  # the total in none. From 64 on it makes no difference that could be measured, so
  # this only checks how close they stay: within 2.8% for lots of 32 to 384 items.
  test "a stream that repeats itself is no worse" do
    for {size, lot} <- [{64, 64}, {64, 74}, {64, 128}, {64, 346}, {200, 1_000}] do
      items = List.flatten(List.duplicate(Enum.to_list(1..lot), div(100_000, lot)))
      sketch = KLL.add_all(KLL.new(size), items)
      worst = errors(sketch, items) |> Enum.map(&abs(elem(&1, 0))) |> Enum.max()
      assert worst <= 0.03 * length(items), "off by #{worst} for lots of #{lot} at #{size}"
    end
  end

  test "a sketch stays small" do
    sketch = KLL.new()
    held = fn sketch -> Enum.sum(Enum.map(sketch.levels, &length/1)) end
    assert held.(KLL.add_all(sketch, Enum.to_list(1..300_000))) < 900

    # Merging compacts until everything fits.
    part = KLL.add_all(KLL.new(64), Enum.to_list(1..1_000))
    many = Enum.reduce(1..200, part, fn _, all -> KLL.merge(all, part) end)
    assert KLL.valid?(many)
    assert KLL.total(many) == 201_000
    assert held.(many) < 300
  end

  test "integers and floats can be mixed" do
    sketch = KLL.add_all(KLL.new(), [1, 2.5, 2, -0.5, 1.0e300, 3])
    assert KLL.quantiles(sketch, [0, 0.5, 1]) == [-0.5, 2, 1.0e300]
    assert KLL.at_most(sketch, 2.75) == 4
    assert Codec.decode(Codec.encode(sketch)) == {:ok, sketch}
  end

  test "the same items in the same order give the same sketch" do
    items = skewed(5_000)
    assert KLL.add_all(KLL.new(), items) === Enum.into(items, KLL.new())
  end

  test "merging again counts again" do
    sketch = KLL.add_all(KLL.new(), [1, 2, 3])
    assert KLL.total(KLL.merge(sketch, sketch)) == 6
    assert KLL.at_most(KLL.merge(sketch, sketch), 2) == 4
  end

  test "merging an empty sketch changes nothing" do
    sketch = KLL.add_all(KLL.new(64), skewed(500))
    assert KLL.merge(sketch, KLL.new(64)) === sketch
    assert KLL.merge(KLL.new(64), sketch) === sketch
  end

  test "totals stop at 2 ** 56 - 1" do
    full = Enum.reduce(1..55, KLL.add(KLL.new(64), 1), fn _, all -> KLL.merge(all, all) end)
    assert KLL.total(full) == 2 ** 55
    assert KLL.valid?(full)
    assert Codec.decode(Codec.encode(full)) == {:ok, full}
    assert_raise ArgumentError, ~r/counts up to 2 \*\* 56 - 1/, fn -> KLL.merge(full, full) end

    # 2 ** 56 - 1 is all of 1, 2, 4, ... 2 ** 55 together.
    doubled = Enum.scan(1..55, KLL.add(KLL.new(64), 1), fn _, all -> KLL.merge(all, all) end)
    most = Enum.reduce(doubled, KLL.add(KLL.new(64), 1), &KLL.merge/2)
    assert KLL.total(most) == 2 ** 56 - 1
    assert KLL.valid?(most)
    assert_raise ArgumentError, ~r/counts up to 2 \*\* 56 - 1/, fn -> KLL.add(most, 1) end
  end

  test "items are floats and integers of 64 bits" do
    items = [-(2 ** 63), -1, 0, 2 ** 63 - 1, -1.5, -0.0, 5.0e-324, 1.7_976_931_348_623_157e308]
    sketch = KLL.add_all(KLL.new(), items)
    assert KLL.quantiles(sketch, [0, 1]) == [-(2 ** 63), 1.7_976_931_348_623_157e308]
    assert Codec.decode(Codec.encode(sketch)) === {:ok, sketch}

    for item <- [-(2 ** 63) - 1, 2 ** 63, "1", :a, nil, {1}] do
      assert_raise ArgumentError, ~r/a float or an integer of at most 64 bits/, fn ->
        KLL.add(sketch, item)
      end
    end
  end

  test "arguments are checked" do
    for size <- [0, 8, 63, 65_536, 64.0] do
      assert_raise FunctionClauseError, fn -> KLL.new(Enum.at([size], 0)) end
    end

    for sketch <- [KLL.new(), KLL.add(KLL.new(), 1)], share <- [-0.1, 1.1, 2, nil, "0.5"] do
      assert_raise FunctionClauseError, fn -> KLL.quantile(sketch, share) end
      assert_raise FunctionClauseError, fn -> KLL.quantiles(sketch, [0.5, share]) end
    end

    for value <- [nil, "1"] do
      assert_raise FunctionClauseError, fn -> KLL.at_most(KLL.new(), Enum.at([value], 0)) end
    end

    assert_raise ArgumentError, ~r/different sizes/, fn -> KLL.merge(KLL.new(64), KLL.new(65)) end
  end

  test "malformed sketches are not valid" do
    sketch = KLL.add_all(KLL.new(64), Enum.to_list(1..65))
    assert %{levels: [[65], [_ | _]], total: 65, over: 0, under: 1, room: room} = sketch
    assert KLL.valid?(sketch)
    [_, upper] = sketch.levels

    for change <- [
          %{size: 63},
          %{size: 65},
          %{size: 64.0},
          %{total: 64},
          %{total: 65.0},
          %{lowest: nil},
          %{lowest: 3},
          %{lowest: "0"},
          %{highest: 64},
          %{highest: nil},
          %{over: -1},
          %{over: 5},
          %{over: 1.0},
          %{under: -1},
          %{under: 5},
          %{room: room + 1},
          %{room: room - 1},
          %{room: 0},
          %{levels: nil},
          %{levels: []},
          %{levels: [[65]]},
          %{levels: [[65], upper, []]},
          %{levels: [[65], [66 | tl(upper)]]},
          %{levels: [[65], [0 | tl(upper)]]},
          %{levels: [["65"], upper]},
          %{levels: [[65 | 65], upper]},
          %{levels: [[65], upper | 1]}
        ] do
      refute KLL.valid?(Map.merge(sketch, change)), inspect(change)
    end

    refute KLL.valid?(%{KLL.new() | lowest: 1, highest: 1})
    refute KLL.valid?(nil)
  end

  test "inspect stays short" do
    assert inspect(KLL.add_all(KLL.new(64), Enum.to_list(1..65))) ==
             "#Probably.KLL<size: 64, total: 65, error: 1>"
  end

  # Stored sketches depend on these exact values. If this test fails, existing
  # databases can no longer be read: add a new number for the sketch instead.
  # Adding only fills a level after 65 items, so this sketch of two levels is written
  # out. It is valid, or decoding would refuse it.
  test "the binary format never changes" do
    encoded =
      "5052424C01070000DA2BB71B" <>
        "0040000000000000000900000000000000000000000000000000" <>
        "00000002007FFFFFFFFFFFFFFF008000000000000008" <>
        "00000001008000000000000006" <>
        "0000000400800000000000000101400C000000000000" <>
        "008000000000000005008000000000000008"

    assert {:ok, sketch} = Codec.decode(Base.decode16!(encoded))
    assert %KLL{size: 64, total: 9, lowest: -1, highest: 8, over: 0, under: 0} = sketch
    assert sketch.levels == [[6], [1, 3.5, 5, 8]]
    assert Base.encode16(Codec.encode(sketch)) == encoded
  end

  test "any single flipped bit is noticed" do
    encoded = Codec.encode(KLL.add_all(KLL.new(64), Enum.map(1..12, &(&1 / 2))))

    for i <- 0..(byte_size(encoded) - 1), bit <- 0..7 do
      corrupted = Bitwise.bxor(:binary.at(encoded, i), Bitwise.bsl(1, bit))
      rest = binary_part(encoded, i + 1, byte_size(encoded) - i - 1)
      assert {:error, _} = Codec.decode(binary_part(encoded, 0, i) <> <<corrupted>> <> rest)
    end
  end

  # With a checksum that fits, so that it is the content that must be refused.
  test "content that is not a valid sketch is refused" do
    decode = fn content ->
      sum = :erlang.phash2({{7, 0}, content}, 4_294_967_296)
      Codec.decode(<<"PRBL", 1, 7, 0, 0, sum::32, content::binary>>)
    end

    header = fn total -> <<64::16, total::64, 0::64, 0::64>> end

    list = fn items ->
      for item <- items, into: <<length(items)::32>> do
        if is_float(item), do: <<1, item::float>>, else: <<0, item + 2 ** 63::64>>
      end
    end

    good = header.(2) <> list.([1, 2.5]) <> list.([2.5, 1])
    assert {:ok, %KLL{total: 2, lowest: 1, highest: 2.5}} = decode.(good)
    assert decode.(header.(0) <> list.([]) <> list.([])) == {:ok, KLL.new(64)}

    for content <- [
          "",
          <<64::16, 0::64>>,
          # a size below the smallest
          <<63::16, 0::64, 0::64, 0::64>> <> list.([]) <> list.([]),
          header.(0),
          header.(0) <> list.([]),
          # a total that does not fit, and bounds that are missing, wrong or too many
          header.(3) <> list.([1, 2.5]) <> list.([2.5, 1]),
          header.(2) <> list.([]) <> list.([2.5, 1]),
          header.(2) <> list.([1]) <> list.([2.5, 1]),
          header.(2) <> list.([1, 2]) <> list.([2.5, 1]),
          header.(2) <> list.([1, 2, 2.5]) <> list.([2.5, 1]),
          # an empty last level
          good <> list.([]),
          # more items than there is room for
          header.(64) <> list.([1, 64]) <> list.(Enum.to_list(1..64)),
          # more error than the levels allow
          <<64::16, 2::64, 1::64, 0::64>> <> list.([1, 2]) <> list.([1, 2]),
          # what is not a number, a kind of item there is not, and lists that end too soon,
          # before their first item or after it
          header.(1) <> list.([1, 1]) <> <<1::32, 1, 0x7FF0::16, 0::48>>,
          header.(1) <> list.([1, 1]) <> <<1::32, 2, 2 ** 63 + 1::64>>,
          header.(2) <> list.([1, 2.5]) <> <<3::32>>,
          header.(2) <> list.([1, 2.5]) <> <<2::32, 1, 2.5::float>>,
          good <> <<0>>
        ] do
      assert decode.(content) == {:error, :corrupt}, inspect(content)
    end
  end
end
