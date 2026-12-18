defmodule Probably.MisraGriesTest do
  use ExUnit.Case, async: true
  doctest Probably.MisraGries

  alias Probably.{Codec, MisraGries}

  # Items as they often are in practice: a few make up most of the total. They
  # come in an order that is mixed, but the same every time.
  defp skewed(distinct, scale) do
    for(
      n <- 1..distinct,
      i <- 1..max(div(scale, n), 1),
      do: {:erlang.phash2({n, i}), "item-#{n}"}
    )
    |> Enum.sort()
    |> Enum.map(&elem(&1, 1))
  end

  defp assert_right(sketch, items) do
    exact = Enum.frequencies(items)
    total = length(items)
    error = MisraGries.error(sketch)

    assert MisraGries.valid?(sketch)
    assert MisraGries.total(sketch) == total
    assert error * (sketch.size + 1) <= total

    for {item, count} <- exact do
      estimate = MisraGries.estimate(sketch, item)
      assert estimate <= count and count <= estimate + error

      # Every item above this share of the total is in there.
      if count * (sketch.size + 1) > total, do: assert(estimate > 0)
    end
  end

  # These hold for every input by proof. Here they also run on the real machine.
  test "counts are as right as promised" do
    for {distinct, scale} <- [{50, 100}, {5_000, 1_000}, {20_000, 1}], size <- [1, 10, 100] do
      items = skewed(distinct, scale)
      assert_right(MisraGries.add_all(MisraGries.new(size), items), items)
    end
  end

  test "and stay so after merging, in any shape" do
    items = skewed(5_000, 1_000)
    shards = items |> Enum.chunk_every(1_000) |> Enum.map(&Enum.into(&1, MisraGries.new(20)))
    one_by_one = Enum.reduce(shards, &MisraGries.merge/2)

    by_halves =
      Stream.iterate(shards, fn shards ->
        shards
        |> Enum.chunk_every(2)
        |> Enum.map(fn pair -> Enum.reduce(pair, &MisraGries.merge/2) end)
      end)
      |> Enum.find(&(length(&1) == 1))
      |> hd()

    assert_right(one_by_one, items)
    assert_right(by_halves, items)
  end

  test "counts are exact while there is room" do
    items = for n <- 1..20, _ <- 1..n, do: n
    sketch = MisraGries.add_all(MisraGries.new(10), items)
    assert MisraGries.error(sketch) == 0
    assert MisraGries.top(sketch, 3) == [{20, 20}, {19, 19}, {18, 18}]

    # One item more than twice the size, and the highest 10 remain.
    sketch = MisraGries.add(sketch, 21)
    assert MisraGries.error(sketch) == 10
    assert MisraGries.top(sketch, 3) == [{20, 10}, {19, 9}, {18, 8}]
    assert map_size(sketch.counts) == 10
  end

  test "top gives what there is, with equal counts in term order" do
    sketch = MisraGries.add_all(MisraGries.new(), ["b", 2, "a", 1, "c", "c"])
    assert MisraGries.top(sketch) == [{"c", 2}, {1, 1}, {2, 1}, {"a", 1}, {"b", 1}]
    assert MisraGries.top(sketch, 2) == [{"c", 2}, {1, 1}]
    assert MisraGries.top(sketch, 0) == []
    assert MisraGries.top(MisraGries.new()) == []

    # Ten by default.
    many = MisraGries.add_all(MisraGries.new(), Enum.to_list(1..12) ++ [12, 11])
    assert MisraGries.top(many) == [{11, 2}, {12, 2} | Enum.map(1..8, &{&1, 1})]
  end

  test "amounts are counted, and zero changes nothing" do
    sketch = MisraGries.new() |> MisraGries.add("a", 5) |> MisraGries.add("a", 2)
    assert MisraGries.estimate(sketch, "a") == 7
    assert MisraGries.total(sketch) == 7
    assert MisraGries.add(sketch, "b", 0) == sketch
    assert_raise FunctionClauseError, fn -> MisraGries.add(sketch, "a", -1) end
  end

  test "items are integers of 64 bits and binaries, whatever is in them" do
    lowest = -(2 ** 63)
    items = [lowest, -1, 0, 2 ** 63 - 1, "", <<0, 255>>, "é", String.duplicate("x", 65_535)]
    sketch = MisraGries.add_all(MisraGries.new(), items)
    for item <- items, do: assert(MisraGries.estimate(sketch, item) == 1)
    assert Codec.decode(Codec.encode(sketch)) == {:ok, sketch}

    for item <- [lowest - 1, 2 ** 63, String.duplicate("x", 65_536), <<1::1>>, :a, 1.0, {1}, nil],
        amount <- [0, 1] do
      assert_raise ArgumentError, ~r/an integer of at most 64 bits/, fn ->
        MisraGries.add(sketch, item, amount)
      end

      # Looking one up is harmless.
      assert MisraGries.estimate(sketch, item) == 0
    end
  end

  test "totals stop at 2 ** 56 - 1" do
    full = MisraGries.add(MisraGries.new(), "a", 2 ** 56 - 1)
    assert MisraGries.valid?(full)
    assert Codec.decode(Codec.encode(full)) == {:ok, full}
    one = MisraGries.add(MisraGries.new(), "b")

    for function <- [fn -> MisraGries.add(full, "b") end, fn -> MisraGries.merge(full, one) end] do
      assert_raise ArgumentError, ~r/counts up to 2 \*\* 56 - 1 in total/, function
    end
  end

  test "merging again counts again" do
    sketch = MisraGries.add(MisraGries.new(), "a", 3)
    assert MisraGries.estimate(MisraGries.merge(sketch, sketch), "a") == 6
  end

  test "sizes and limits are checked" do
    for size <- [0, -1, 65_536, 1.0] do
      assert_raise FunctionClauseError, fn -> MisraGries.new(Enum.at([size], 0)) end
    end

    for limit <- [-1, 1.0, nil] do
      assert_raise FunctionClauseError, fn ->
        MisraGries.top(MisraGries.new(), Enum.at([limit], 0))
      end
    end

    assert_raise ArgumentError, ~r/different sizes/, fn ->
      MisraGries.merge(MisraGries.new(1), MisraGries.new(2))
    end
  end

  test "malformed sketches are not valid" do
    sketch = MisraGries.add_all(MisraGries.new(2), [1, 2, 2, "a"])
    assert MisraGries.valid?(sketch)

    for change <- [
          %{size: 0},
          %{size: 1},
          %{size: 2.0},
          %{counts: nil},
          %{counts: [{1, 1}]},
          %{counts: %{1 => 0}},
          %{counts: %{1 => 1.0}},
          %{counts: %{:a => 1}},
          %{counts: %{1 => 5}},
          %{total: 3},
          %{total: 2 ** 56},
          %{total: 4.0},
          %{error: -1},
          %{error: 1}
        ] do
      refute MisraGries.valid?(Map.merge(sketch, change)), inspect(change)
    end

    refute MisraGries.valid?(nil)
  end

  test "inspect stays short" do
    sketch = MisraGries.add_all(MisraGries.new(1), [1, 1, 2, 3])
    assert inspect(sketch) == "#Probably.MisraGries<size: 1, total: 4, error: 1>"
  end

  # Stored sketches depend on these exact values. If this test fails, existing
  # databases can no longer be read: add a new number for the sketch instead.
  test "the binary format never changes" do
    sketch = MisraGries.add_all(MisraGries.new(2), ["b", "b", "b", -1, -1, "a", 7, 8, "a"])

    assert Base.encode16(Codec.encode(sketch)) ==
             "5052424C01050000D8BDCB31000200000000000000090000000000000001007FFFFF" <>
               "FFFFFFFFFF0000000000000001010001610000000000000001010001620000000000" <>
               "000002"
  end

  # As `Probably.Codec` documents them, also for more items than small maps keep in order.
  test "items are stored in order, with their counts" do
    items = Enum.map(1..40, &"item-#{&1}") ++ Enum.to_list(-20..20) ++ ["item-7", 3]
    sketch = MisraGries.add_all(MisraGries.new(50), items)
    assert map_size(sketch.counts) == 81

    entries =
      for {item, count} <- Enum.sort(Enum.frequencies(items)), into: "" do
        if is_integer(item),
          do: <<0, item + 2 ** 63::64, count::64>>,
          else: <<1, byte_size(item)::16, item::binary, count::64>>
      end

    assert <<_::binary-size(12), 50::16, 83::64, 0::64, ^entries::binary>> = Codec.encode(sketch)
  end

  test "equal sketches have equal bytes" do
    items = Enum.map(1..40, &"item-#{&1}")
    one = MisraGries.add_all(MisraGries.new(20), items)
    other = MisraGries.add_all(MisraGries.new(20), Enum.reverse(items))
    assert one == other
    assert Codec.encode(one) == Codec.encode(other)
  end

  test "any single flipped bit is noticed" do
    encoded = Codec.encode(MisraGries.add_all(MisraGries.new(3), ["ab", 1, -5, "ab", "", "x"]))

    for i <- 0..(byte_size(encoded) - 1), bit <- 0..7 do
      corrupted = Bitwise.bxor(:binary.at(encoded, i), Bitwise.bsl(1, bit))
      rest = binary_part(encoded, i + 1, byte_size(encoded) - i - 1)
      assert {:error, _} = Codec.decode(binary_part(encoded, 0, i) <> <<corrupted>> <> rest)
    end
  end

  # With a checksum that fits, so that it is the content that must be refused.
  test "content that is not a valid sketch is refused" do
    decode = fn content ->
      sum = :erlang.phash2({{5, 0}, content}, 4_294_967_296)
      Codec.decode(<<"PRBL", 1, 5, 0, 0, sum::32, content::binary>>)
    end

    header = <<2::16, 10::64, 0::64>>
    one = <<0, 2 ** 63 + 1::64, 1::64>>
    assert {:ok, %MisraGries{counts: %{1 => 1}}} = decode.(header <> one)

    for content <- [
          "",
          <<2::16, 10::64>>,
          <<0::16, 10::64, 0::64>>,
          <<2::16, 2 ** 56::64, 0::64>>,
          # more error than the total allows
          <<2::16, 10::64, 4::64>>,
          # a count of zero, and one above the total
          header <> <<0, 0::64, 0::64>>,
          header <> <<0, 0::64, 11::64>>,
          # more items than twice the size
          header <> for(n <- 1..5, into: "", do: <<0, n::64, 1::64>>),
          # a kind of item there is not, and items that end too soon
          header <> <<2, 0::64, 1::64>>,
          header <> binary_part(one, 0, 16),
          header <> <<1, 5::16, "abc", 1::64>>,
          header <> one <> <<0>>
        ] do
      assert decode.(content) == {:error, :corrupt}, inspect(content)
    end
  end
end
