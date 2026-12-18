defmodule Probably.IBLTTest do
  use ExUnit.Case, async: true
  doctest Probably.IBLT

  alias Probably.{Codec, IBLT}

  defp from(size, items), do: IBLT.add_all(IBLT.new(size), Enum.to_list(items))

  test "finds what differs between large sets" do
    ids = Enum.map(1..20_000, &"user-#{&1}")
    {gone, kept} = Enum.split(ids, 60)
    added = Enum.map(1..40, &"new-#{&1}")
    left = from(100, ids)
    right = from(100, Enum.shuffle(kept ++ added))

    assert IBLT.difference(left, right) == {:ok, {Enum.sort(gone), Enum.sort(added)}}
    assert IBLT.difference(right, left) == {:ok, {Enum.sort(added), Enum.sort(gone)}}
    assert IBLT.difference(left, from(100, Enum.reverse(ids))) == {:ok, {[], []}}
  end

  # These hold for every input by proof. Here they also run on the real machine.
  test "what is in both leaves no trace" do
    left = from(10, 1..1_000)
    right = from(10, 101..1_050)
    assert IBLT.subtract(left, right) == IBLT.subtract(from(10, 1..100), from(10, 1_001..1_050))
    assert IBLT.subtract(left, left) == IBLT.new(10)
  end

  test "the order of items and shards leaves none either" do
    table = from(10, 1..1_000)
    assert from(10, 1_000..1//-1) == table
    shards = 1..1_000 |> Enum.chunk_every(70) |> Enum.map(&Enum.into(&1, IBLT.new(10)))
    assert Enum.reduce(shards, &IBLT.merge/2) == table
    assert List.foldr(shards, IBLT.new(10), &IBLT.merge/2) == table
  end

  test "removing undoes adding, also the other way around" do
    table = from(10, 1..50)
    assert IBLT.remove(IBLT.add(table, "x"), "x") == table
    assert IBLT.add(IBLT.remove(table, "x"), "x") == table
    assert Enum.reduce(1..50, table, &IBLT.remove(&2, &1)) == IBLT.new(10)
    assert map_size(IBLT.new(10).cells) == 0

    # As one would take items out of a stored table.
    gone = Enum.reduce(1..49, IBLT.new(10), &IBLT.remove(&2, &1))
    assert IBLT.entries(IBLT.merge(table, gone)) == {:ok, [{50, 1}]}
  end

  test "there is an answer nearly always, up to the number it is made for" do
    failed =
      for differences <- [1, 10, 100, 300], run <- 1..1_000 do
        items = for n <- 1..differences, do: run * 1_000 + n

        case IBLT.entries(from(differences, items)) do
          {:error, :too_many} ->
            1

          {:ok, entries} ->
            assert entries == Enum.map(items, &{&1, 1})
            0
        end
      end

    assert Enum.sum(failed) <= 8
  end

  test "too many differences are noticed" do
    assert IBLT.entries(from(10, 1..1_000)) == {:error, :too_many}
    assert IBLT.difference(from(10, 1..1_000), IBLT.new(10)) == {:error, :too_many}
    # Twice the number it is made for.
    failed = Enum.count(1..100, &match?({:error, _}, IBLT.entries(from(300, &1..(&1 + 600)))))
    assert failed == 100
  end

  test "items that were added more often are different" do
    left = from(10, ["a", "a", "a", "b", "c"])
    right = from(10, ["a", "b", "c", "c"])
    assert IBLT.entries(IBLT.subtract(left, right)) == {:ok, [{"a", 2}, {"c", -1}]}
    assert IBLT.difference(left, right) == {:ok, {["a"], ["c"]}}
  end

  test "items are integers of 64 bits and binaries, whatever is in them" do
    lowest = -(2 ** 63)
    long = for n <- 1..255, into: "", do: <<n>>

    items = [
      lowest,
      -1,
      0,
      1,
      2 ** 63 - 1,
      "",
      <<0>>,
      <<0, 0>>,
      <<0, 255>>,
      <<1>>,
      "é",
      "12345678",
      <<255, 255, 255, 255, 255, 255, 255, 255>>,
      <<0::72>>,
      long
    ]

    table = from(100, items)
    assert IBLT.entries(table) == {:ok, Enum.sort(Enum.map(items, &{&1, 1}))}
    assert IBLT.difference(IBLT.new(100), table) == {:ok, {[], Enum.sort(items)}}
    assert Codec.decode(Codec.encode(table)) == {:ok, table}

    # Each on its own too, as then nothing else can be wrong.
    for item <- items, do: assert(IBLT.entries(from(1, [item])) == {:ok, [{item, 1}]})

    for item <- [lowest - 1, 2 ** 63, long <> "x", <<1::1>>, :a, 1.0, {1}, nil],
        function <- [&IBLT.add/2, &IBLT.remove/2] do
      assert_raise ArgumentError, ~r/an integer of at most 64 bits/, fn ->
        function.(table, item)
      end
    end
  end

  test "counts wrap around, so everything can be undone" do
    table = IBLT.change(from(5, 1..20), "x", 2 ** 55 - 1)
    over = IBLT.add(table, "x")
    assert IBLT.valid?(over)
    assert over != table
    assert IBLT.remove(over, "x") == table

    # Far more than there could ever be, also of the longest items.
    long = String.duplicate(<<255>>, 255)
    far = IBLT.change(IBLT.new(5), long, 2 ** 80)
    assert IBLT.valid?(far)
    assert Codec.decode(Codec.encode(far)) == {:ok, far}
    assert IBLT.change(far, long, -(2 ** 80)) == IBLT.new(5)
  end

  # Taking an item out of a cell like this puts it in three others, forever.
  test "a table that was not made from items does not keep it busy" do
    %IBLT{cells: cells} = from(5, [1])
    [place | _] = Map.keys(cells)
    table = %IBLT{IBLT.new(5) | cells: Map.take(cells, [place])}
    assert IBLT.valid?(table)
    assert IBLT.entries(table) == {:error, :too_many}
  end

  # The cells that an item has in a table of width 17, worked out as `IBLT` picks them,
  # the way `Probably.CountMin` does, and fills them.
  defp cells_of(item) do
    hash = Probably.Hash.hash(item)
    mask = 2 ** 29 - 1
    step = Bitwise.bsr(hash, 29)
    next = fn _, seed -> Bitwise.band(seed * 331_804_573 + step, mask) end
    seeds = Enum.scan(1..3, Bitwise.band(hash, mask), next)
    seeds = [Bitwise.band(hash, mask) | seeds]
    cell = {1, Bitwise.band(hash, 2 ** 32 - 1), :binary.decode_unsigned(<<1, item::binary>>)}

    Map.new(Enum.with_index(seeds), fn {seed, row} ->
      {17 * row + Bitwise.bsr(seed * 17, 29), cell}
    end)
  end

  # A table that someone else sent need not be made from items.
  test "nothing comes out that could not have been added" do
    longest = String.duplicate("x", 255)
    assert %IBLT{IBLT.new(1) | cells: cells_of(longest)} == from(1, [longest])

    too_long = String.duplicate("x", 256)
    table = %IBLT{IBLT.new(1) | cells: cells_of(too_long)}
    assert IBLT.valid?(table)
    assert IBLT.entries(table) == {:error, :too_many}
  end

  test "arguments are checked" do
    for differences <- [0, -1, 1_000_001, 1.0] do
      assert_raise FunctionClauseError, fn -> IBLT.new(Enum.at([differences], 0)) end
    end

    assert IBLT.valid?(IBLT.new(1_000_000))

    assert_raise ArgumentError, ~r/different numbers of differences/, fn ->
      IBLT.merge(IBLT.new(10), IBLT.new(100))
    end

    assert_raise ArgumentError, ~r/different numbers of differences/, fn ->
      IBLT.difference(IBLT.new(10), IBLT.new(100))
    end
  end

  test "malformed tables are not valid" do
    table = from(1, [1])
    assert table.width == 17
    assert IBLT.valid?(table)

    for change <- [
          %{width: 0},
          %{width: 375_017},
          %{width: 17.0},
          %{cells: nil},
          %{cells: [{1, {1, 1, 1}}]},
          %{cells: %{68 => {1, 1, 1}}},
          %{cells: %{-1 => {1, 1, 1}}},
          %{cells: %{1.0 => {1, 1, 1}}},
          %{cells: %{1 => {0, 0, 0}}},
          %{cells: %{1 => {1, 1}}},
          %{cells: %{1 => {1.0, 1, 1}}},
          %{cells: %{1 => {1, nil, 1}}},
          %{cells: %{1 => {1, 1, "1"}}},
          %{cells: %{1 => {2 ** 55, 1, 1}}},
          %{cells: %{1 => {1, -(2 ** 55) - 1, 1}}},
          %{cells: %{1 => {1, 1, 2 ** 2111}}}
        ] do
      refute IBLT.valid?(Map.merge(table, change)), inspect(change)
    end

    assert IBLT.valid?(%{table | cells: %{67 => {-(2 ** 55), 2 ** 55 - 1, -(2 ** 2111)}}})
    refute IBLT.valid?(nil)
  end

  test "inspect stays short" do
    assert inspect(from(100, [1])) == "#Probably.IBLT<width: 54, cells in use: 4>"
  end

  # Stored tables depend on these exact values. If this test fails, existing
  # databases can no longer be read: add a new number for the table instead.
  test "the binary format never changes" do
    table = IBLT.remove(IBLT.add(IBLT.new(1), "ab"), 5)
    five = "7FFFFF748EC2E8" <> "010009" <> "028000000000000005"
    ab = "800000A9AA2717" <> "000003" <> "016162"

    assert Base.encode16(Codec.encode(table)) ==
             "5052424C01080100E8F97ADB" <>
               "00000011" <>
               Enum.join([
                 "00000005" <> "80000000000001" <> ab,
                 "00000006" <> "7FFFFFFFFFFFFF" <> five,
                 "00000016" <> "7FFFFFFFFFFFFF" <> five,
                 "0000001F" <> "80000000000001" <> ab,
                 "00000027" <> "80000000000001" <> ab,
                 "0000002A" <> "7FFFFFFFFFFFFF" <> five,
                 "00000035" <> "7FFFFFFFFFFFFF" <> five,
                 "0000003F" <> "80000000000001" <> ab
               ])
  end

  test "any single flipped bit is noticed" do
    encoded = Codec.encode(IBLT.remove(from(1, ["ab", 5]), "x"))

    for i <- 0..(byte_size(encoded) - 1), bit <- 0..7 do
      corrupted = Bitwise.bxor(:binary.at(encoded, i), Bitwise.bsl(1, bit))
      rest = binary_part(encoded, i + 1, byte_size(encoded) - i - 1)
      assert {:error, _} = Codec.decode(binary_part(encoded, 0, i) <> <<corrupted>> <> rest)
    end
  end

  # With a checksum that fits, so that it is the content that must be refused.
  test "content that is not a valid table is refused" do
    decode = fn content ->
      sum = :erlang.phash2({{8, 0}, content}, 4_294_967_296)
      Codec.decode(<<"PRBL", 1, 8, 1, 0, sum::32, content::binary>>)
    end

    header = <<17::32>>

    cell = fn place, count, sum ->
      <<place::32, count + 2 ** 55::56, 2 ** 55 + 7::56, if(sum < 0, do: 1, else: 0), 2::16,
        abs(sum)::16>>
    end

    assert decode.(header) == {:ok, IBLT.new(1)}
    assert {:ok, table} = decode.(header <> cell.(1, 2, -300) <> cell.(67, -1, 9))
    assert table.cells == %{1 => {2, 7, -300}, 67 => {-1, 7, 9}}

    for content <- [
          "",
          <<0::32>>,
          <<375_017::32>>,
          # a place that is too high, an empty cell, and a sign there is not
          header <> cell.(68, 1, 1),
          header <> <<1::32, 2 ** 55::56, 2 ** 55::56, 0, 0::16>>,
          header <> <<1::32, 2 ** 55::56, 2 ** 55 + 7::56, 2, 1::16, 1>>,
          # a sum that is too large
          header <> <<1::32, 0::56, 0::56, 0, 264::16, 2 ** 2111::2112>>,
          # cells that end too soon
          header <> binary_part(cell.(1, 2, 3), 0, 22),
          header <> cell.(1, 2, 3) <> <<0>>
        ] do
      assert decode.(content) == {:error, :corrupt}, inspect(content)
    end
  end

  # These two had the same hash once, which left cells that never looked pure.
  test "a difference of two items is found, however alike the items are" do
    left = IBLT.add(IBLT.new(1_000_000), "1797209")
    right = IBLT.add(IBLT.new(1_000_000), "2797309")
    assert IBLT.difference(left, right) == {:ok, {["1797209"], ["2797309"]}}
  end
end
