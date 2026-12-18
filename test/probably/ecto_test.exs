defmodule Probably.EctoTest do
  use ExUnit.Case, async: true

  alias Ecto.Changeset

  alias Probably.{
    BinaryFuse,
    Bloom,
    Codec,
    CountMin,
    DailyStats,
    HLL,
    IBLT,
    KLL,
    MinHash,
    MisraGries,
    Reservoir,
    TestRepo
  }

  defp cast(field, value),
    do: Changeset.cast(%DailyStats{}, %{field => value}, [field])

  defp errors(changeset) do
    Changeset.traverse_errors(changeset, fn {message, opts} ->
      Enum.reduce(opts, message, fn {key, value}, message ->
        String.replace(message, "%{#{key}}", fn _ -> inspect(value) end)
      end)
    end)
  end

  describe "options" do
    test "are checked when the schema compiles" do
      for {message, type, opts} <- [
            {~r/:precision in 4..16/, HLL.Ecto, precision: 3},
            {~r/:precision in 4..16/, HLL.Ecto, precision: 17},
            {~r/:precision in 4..16/, HLL.Ecto, precision: 30},
            {~r/:items to be the number of items/, Bloom.Ecto, []},
            {~r/:items to be the number of items/, Bloom.Ecto, items: 0},
            {~r/:error_rate between/, Bloom.Ecto, items: 10, error_rate: 0.99e-6},
            {~r/:error_rate between/, Bloom.Ecto, items: 10, error_rate: 0.5000001},
            {~r/:error_rate between/, Bloom.Ecto, items: 10, error_rate: 1},
            {~r/:error_rate between/, Bloom.Ecto, items: 10, error_rate: "0.1"},
            {~r/:error between/, CountMin.Ecto, error: 0.99e-6},
            {~r/:error between/, CountMin.Ecto, error: 0.5000001},
            {~r/:error between/, CountMin.Ecto, error: nil},
            {~r/:confidence between/, CountMin.Ecto, confidence: 0.49},
            {~r/:confidence between/, CountMin.Ecto, confidence: 0.9999991},
            {~r/:confidence between/, CountMin.Ecto, confidence: "0.9"},
            {~r/:slots in 1..65_536/, MinHash.Ecto, slots: 0},
            {~r/:slots in 1..65_536/, MinHash.Ecto, slots: 65_537},
            {~r/:slots in 1..65_536/, MinHash.Ecto, slots: nil},
            {~r/:size in 1..65_535/, MisraGries.Ecto, size: 0},
            {~r/:size in 1..65_535/, MisraGries.Ecto, size: 65_536},
            {~r/:size in 1..65_535/, MisraGries.Ecto, size: "100"},
            {~r/:size in 1..10_000/, Reservoir.Ecto, size: 0},
            {~r/:size in 1..10_000/, Reservoir.Ecto, size: 10_001},
            {~r/:size in 64..65_535/, KLL.Ecto, size: 63},
            {~r/:size in 64..65_535/, KLL.Ecto, size: 65_536},
            {~r/:size in 64..65_535/, KLL.Ecto, size: 200.0},
            {~r/:differences in 1..1_000_000/, IBLT.Ecto, differences: 0},
            {~r/:differences in 1..1_000_000/, IBLT.Ecto, differences: 1_000_001},
            {~r/:differences in 1..1_000_000/, IBLT.Ecto, differences: nil},
            {~r/:bits to be 8 or 16/, BinaryFuse.Ecto, bits: 32},
            {~r/:bits to be 8 or 16/, BinaryFuse.Ecto, bits: 8.0},
            {~r/is too large/, Bloom.Ecto, items: 10 ** 12}
          ] do
        assert_raise ArgumentError, message, fn -> type.init(opts) end
      end
    end

    test "take the ends of their ranges" do
      for {type, opts, key, value} <- [
            {HLL.Ecto, [precision: 4], :precision, 4},
            {HLL.Ecto, [precision: 16], :precision, 16},
            {Bloom.Ecto, [items: 1, error_rate: 1.0e-6], :error_rate, 1.0e-6},
            {Bloom.Ecto, [items: 1, error_rate: 0.5], :error_rate, 0.5},
            {CountMin.Ecto, [error: 1.0e-6, confidence: 0.5], :error, 1.0e-6},
            {CountMin.Ecto, [error: 0.5, confidence: 0.999999], :confidence, 0.999999},
            {MinHash.Ecto, [slots: 1], :slots, 16},
            {MinHash.Ecto, [slots: 65_536], :slots, 65_536},
            {MisraGries.Ecto, [size: 1], :size, 1},
            {MisraGries.Ecto, [size: 65_535], :size, 65_535},
            {Reservoir.Ecto, [size: 1], :size, 1},
            {Reservoir.Ecto, [size: 10_000], :size, 10_000},
            {KLL.Ecto, [size: 64], :size, 64},
            {KLL.Ecto, [size: 65_535], :size, 65_535},
            {IBLT.Ecto, [differences: 1], :differences, 1},
            {IBLT.Ecto, [differences: 1_000_000], :differences, 1_000_000},
            {BinaryFuse.Ecto, [bits: 16], :bits, 16}
          ] do
        assert Map.fetch!(type.init(opts), key) == value
      end
    end

    test "default to those of new" do
      assert HLL.Ecto.init([]).precision == HLL.new().precision

      %Bloom{blocks: blocks, hashes: hashes} = Bloom.new(1_000)
      assert %{blocks: ^blocks, hashes: ^hashes} = Bloom.Ecto.init(items: 1_000)

      %CountMin{width: width, depth: depth} = CountMin.new()
      assert %{width: ^width, depth: ^depth} = CountMin.Ecto.init([])

      assert MinHash.Ecto.init([]).slots == MinHash.new().slots
      assert MisraGries.Ecto.init([]).size == MisraGries.new().size
      assert Reservoir.Ecto.init([]).size == Reservoir.new().size
      assert KLL.Ecto.init([]).size == KLL.new().size
      assert IBLT.Ecto.init([]).width == IBLT.new().width
      assert BinaryFuse.Ecto.init([]).bits == BinaryFuse.new([]).bits
    end

    test "give the sizes that new/2 does" do
      %Bloom{blocks: blocks, hashes: hashes} = Bloom.new(1_000, 0.001)

      assert %{blocks: ^blocks, hashes: ^hashes} =
               Bloom.Ecto.init(items: 1_000, error_rate: 0.001)

      %CountMin{width: width, depth: depth} = CountMin.new(0.1, 0.9)

      assert %{width: ^width, depth: ^depth} =
               CountMin.Ecto.init(error: 0.1, confidence: 0.9)

      assert MinHash.Ecto.init(slots: 100).slots == MinHash.new(100).slots
    end

    # Ecto checks no options of a parameterized type, so without this a misspelled one
    # would quietly give the default.
    test "that are unknown get a warning" do
      for {type, opts, known} <- [
            {HLL.Ecto, [precison: 10], ":precision"},
            {Bloom.Ecto, [items: 10, error: 0.1], ":items and :error_rate"},
            {CountMin.Ecto, [error_rate: 0.1], ":error and :confidence"},
            {MinHash.Ecto, [slot: 10], ":slots"},
            {MisraGries.Ecto, [sizes: 10], ":size"},
            {Reservoir.Ecto, [sizes: 10], ":size"},
            {KLL.Ecto, [sizes: 100], ":size"},
            {IBLT.Ecto, [difference: 10], ":differences"},
            {BinaryFuse.Ecto, [bit: 16], ":bits"}
          ] do
        [{key, _value} | _] = Enum.reverse(opts)
        warning = ExUnit.CaptureIO.capture_io(:stderr, fn -> type.init(opts) end)

        assert warning =~
                 "unknown option #{inspect(key)}. #{inspect(type)} takes #{known}, besides those of Ecto"
      end

      warning =
        ExUnit.CaptureIO.capture_io(:stderr, fn -> KLL.Ecto.init(a: 1, b: 2, size: 64) end)

      assert warning =~ "unknown options :a and :b. Probably.KLL.Ecto takes :size"
    end

    test "of Ecto get no warning" do
      opts = [
        default: nil,
        source: :times,
        redact: true,
        load_in_query: false,
        writable: :insert,
        field: :response_times,
        schema: DailyStats
      ]

      assert ExUnit.CaptureIO.capture_io(:stderr, fn -> KLL.Ecto.init(opts) end) == ""
    end

    test "that are unknown get a warning that points at the field" do
      warning =
        ExUnit.CaptureIO.capture_io(:stderr, fn ->
          Code.compile_string(~S"""
          defmodule Probably.EctoTest.Misspelled do
            use Ecto.Schema

            schema "misspelled" do
              field :visitors, Probably.HLL.Ecto, precison: 10, redact: true
            end
          end
          """)
        end)

      assert warning =~
               "unknown option :precison for field :visitors of Probably.EctoTest.Misspelled"

      assert warning =~ "nofile:5"
    end
  end

  describe "cast" do
    test "accepts sketches of the field's size" do
      for {field, sketch} <- [
            visitors: HLL.add(HLL.new(12), 1),
            seen_events: Bloom.add(Bloom.new(10_000), 1),
            page_views: CountMin.add(CountMin.new(0.005), 1),
            buyers: MinHash.add(MinHash.new(256), 1),
            top_pages: MisraGries.add(MisraGries.new(10_000), 1),
            sampled_visits: Reservoir.add(Reservoir.new(10_000), 1),
            response_times: KLL.add(KLL.new(20_000), 1),
            customer_ids: IBLT.add(IBLT.new(20), 1),
            blocked_addresses: BinaryFuse.new([1], 16)
          ] do
        assert %{valid?: true, changes: changes} = cast(field, sketch)
        assert changes == %{field => sketch}
      end
    end

    test "accepts nil, which empties the field" do
      for {field, sketch} <- [
            visitors: HLL.new(12),
            seen_events: Bloom.new(10_000),
            page_views: CountMin.new(0.005),
            buyers: MinHash.new(256),
            top_pages: MisraGries.new(10_000),
            sampled_visits: Reservoir.new(10_000),
            response_times: KLL.new(20_000),
            customer_ids: IBLT.new(20),
            blocked_addresses: BinaryFuse.new([1], 16)
          ] do
        assert %{valid?: true, changes: changes} = cast(field, nil)
        assert changes == %{}

        stored = Map.put(%DailyStats{}, field, sketch)
        changeset = Changeset.cast(stored, %{field => nil}, [field])
        assert %{valid?: true, changes: changes} = changeset
        assert changes == %{field => nil}
      end
    end

    test "says which size a sketch must have" do
      assert errors(cast(:visitors, HLL.new(14))) == %{visitors: ["must have precision 12"]}

      %Bloom{blocks: blocks, hashes: hashes} = Bloom.new(10_000)

      for filter <- [Bloom.sized(blocks + 1, hashes), Bloom.sized(blocks, hashes + 1)] do
        assert errors(cast(:seen_events, filter)) ==
                 %{seen_events: ["must be made for 10000 items at an error rate of 0.01"]}
      end

      %CountMin{width: width, depth: depth} = CountMin.new(0.005)

      for sketch <- [CountMin.sized(width + 1, depth), CountMin.sized(width, depth + 1)] do
        assert errors(cast(:page_views, sketch)) ==
                 %{page_views: ["must be made for an error of 0.005 with a confidence of 0.99"]}
      end

      assert errors(cast(:buyers, MinHash.new(512))) == %{buyers: ["must have 256 slots"]}

      assert errors(cast(:top_pages, MisraGries.new(100))) ==
               %{top_pages: ["must have size 10000"]}

      assert errors(cast(:sampled_visits, Reservoir.new(100))) ==
               %{sampled_visits: ["must have size 10000"]}

      assert errors(cast(:response_times, KLL.new())) ==
               %{response_times: ["must have size 20000"]}

      assert errors(cast(:customer_ids, IBLT.new())) ==
               %{customer_ids: ["must be made for 20 differences"]}

      assert errors(cast(:blocked_addresses, BinaryFuse.new([1]))) ==
               %{blocked_addresses: ["must have fingerprints of 16 bits"]}
    end

    test "rejects bytes, malformed sketches, other sketches and other terms" do
      hll = HLL.new(12)
      bloom = Bloom.new(10_000)
      count_min = CountMin.new(0.005)
      min_hash = MinHash.new(256)
      misra_gries = MisraGries.new(10_000)
      reservoir = Reservoir.new(10_000)
      kll = KLL.new(20_000)
      iblt = IBLT.new(20)
      fuse = BinaryFuse.new([1], 16)

      for {field, values} <- [
            visitors: [Codec.encode(hll), %{hll | registers: "short"}, bloom, count_min, min_hash],
            seen_events: [Codec.encode(bloom), %{bloom | tree: {}}, hll, count_min, min_hash],
            page_views: [Codec.encode(count_min), %{count_min | tree: {}}, hll, bloom, min_hash],
            buyers: [Codec.encode(min_hash), %{min_hash | tree: {}}, hll, misra_gries],
            top_pages: [Codec.encode(misra_gries), %{misra_gries | counts: %{a: 1}}, hll, bloom],
            sampled_visits: [Codec.encode(reservoir), %{reservoir | count: 1}, misra_gries],
            response_times: [Codec.encode(kll), %{kll | levels: []}, reservoir],
            customer_ids: [Codec.encode(iblt), %{iblt | cells: %{0 => 1}}, kll],
            blocked_addresses: [Codec.encode(fuse), %{fuse | fingerprints: <<>>}, bloom]
          ],
          value <- values ++ ["text", 1, %{}, ~D[2026-12-16]] do
        refute cast(field, value).valid?
      end
    end
  end

  test "columns hold one kind of sketch" do
    columns = [
      {HLL.new(), HLL.Ecto, []},
      {Bloom.new(10), Bloom.Ecto, items: 10},
      {CountMin.new(), CountMin.Ecto, []},
      {MinHash.new(), MinHash.Ecto, []},
      {MisraGries.new(), MisraGries.Ecto, []},
      {Reservoir.new(), Reservoir.Ecto, []},
      {KLL.new(), KLL.Ecto, []},
      {IBLT.new(), IBLT.Ecto, []},
      {BinaryFuse.new([]), BinaryFuse.Ecto, []}
    ]

    for {sketch, type, opts} <- columns, {other, _, _} <- columns, sketch != other do
      params = type.init(opts)
      assert type.type(params) == :binary
      assert {:ok, column} = type.dump(sketch, nil, params)
      assert {:ok, ^sketch} = type.load(column, nil, params)

      assert type.dump(other, nil, params) == :error
      assert type.load(Codec.encode(other), nil, params) == :error
    end
  end

  # Ecto saves a change only when the new value is not equal to the old one.
  test "a change to a sketch that is only == to the stored one is saved" do
    stored = %DailyStats{response_times: KLL.add_all(KLL.new(20_000), [1, 2, 3])}
    floats = KLL.add_all(KLL.new(20_000), [1.0, 2.0, 3.0])
    assert floats == stored.response_times

    assert Changeset.change(stored, response_times: floats).changes == %{response_times: floats}
    assert Changeset.change(stored, response_times: stored.response_times).changes == %{}
  end

  test "merging refuses a sketch that is not valid, also into a stored one" do
    params = HLL.Ecto.init(precision: 12)
    broken = %HLL{precision: 12, registers: <<>>}
    one = HLL.add(HLL.new(12), 1)

    assert HLL.Ecto.merge(nil, broken, params) == :error
    assert HLL.Ecto.merge(HLL.new(12), broken, params) == :error
    assert HLL.Ecto.merge(HLL.new(12), one, params) == {:ok, one}
  end

  defmodule Keyless do
    use Ecto.Schema

    @primary_key false
    schema "daily_stats" do
      field :visitors, HLL.Ecto, precision: 12
    end
  end

  test "merging needs a key to find the row by" do
    for {struct, opts} <- [{%Keyless{}, []}, {%DailyStats{}, [conflict_target: []]}] do
      assert_raise ArgumentError, ~r/primary key, or a :conflict_target/, fn ->
        Probably.Ecto.merge(Probably.TestRepo, struct, :visitors, HLL.new(12), opts)
      end
    end
  end

  test "sketches of another size still load and save" do
    for {sketch, type, opts} <- [
          {HLL.new(10), HLL.Ecto, []},
          {Bloom.new(10_000), Bloom.Ecto, items: 10},
          {CountMin.new(0.1), CountMin.Ecto, []},
          {MinHash.new(64), MinHash.Ecto, []},
          {MisraGries.new(5), MisraGries.Ecto, []},
          {Reservoir.new(5), Reservoir.Ecto, []},
          {KLL.new(64), KLL.Ecto, []},
          {IBLT.new(5), IBLT.Ecto, []},
          {BinaryFuse.new([1], 16), BinaryFuse.Ecto, []}
        ] do
      params = type.init(opts)
      assert {:ok, column} = type.dump(sketch, nil, params)
      assert type.load(column, nil, params) == {:ok, sketch}
    end
  end

  # Each field with a sketch of the size it asks for, and one of another size.
  @columns [
    visitors: {HLL.new(12), HLL.new(14)},
    seen_events: {Bloom.new(10_000), Bloom.new(10)},
    page_views: {CountMin.new(0.005), CountMin.new(0.1)},
    buyers: {MinHash.new(256), MinHash.new(64)},
    top_pages: {MisraGries.new(10_000), MisraGries.new(9)},
    sampled_visits: {Reservoir.new(10_000), Reservoir.new(9)},
    response_times: {KLL.new(20_000), KLL.new(64)},
    customer_ids: {IBLT.new(20), IBLT.new(2)}
  ]

  test "nil stays nil" do
    for field <- [:blocked_addresses | Keyword.keys(@columns)] do
      {:parameterized, {type, params}} = DailyStats.__schema__(:type, field)
      assert type.cast(nil, params) == {:ok, nil}
      assert type.load(nil, nil, params) == {:ok, nil}
      assert type.dump(nil, nil, params) == {:ok, nil}
    end
  end

  # What `Probably.Ecto.merge/5` does with what the column holds, without a database.
  test "a column merges only sketches of the size it has, and starts with the right one" do
    for {field, {empty, other_empty}} <- @columns do
      module = empty.__struct__
      type = Module.concat(module, Ecto)
      assert {:parameterized, {^type, params}} = DailyStats.__schema__(:type, field)
      [stored, sketch] = [Enum.into(1..10, empty), Enum.into(11..20, empty)]
      [other, more] = [Enum.into(1..10, other_empty), Enum.into(11..20, other_empty)]

      assert type.merge(nil, sketch, params) == {:ok, sketch}
      assert {:error, [{:message, "must " <> _} | _]} = type.merge(nil, other, params)
      assert type.merge(stored, sketch, params) == {:ok, module.merge(stored, sketch)}
      assert type.merge(stored, other, params) == :error
      # A row from before a change of options keeps its size.
      assert type.merge(other, more, params) == {:ok, module.merge(other, more)}
      assert type.merge(other, sketch, params) == :error
    end
  end

  # These are checked before the database is used.
  describe "merge/5 needs" do
    test "a sketch" do
      for other <- [nil, "text", %{}, ~D[2026-12-16]] do
        assert_raise ArgumentError, "expected a sketch, got: #{inspect(other)}", fn ->
          Probably.Ecto.merge(TestRepo, %DailyStats{id: 1}, :visitors, other)
        end
      end
    end

    test "a field for that sketch" do
      for {field, {empty, _}} <- @columns,
          {other, sketch} <- [{field, wrong_kind(empty)}, {:day, empty}, {:nope, empty}] do
        type = inspect(sketch.__struct__) <> ".Ecto"

        assert_raise ArgumentError,
                     "expected #{inspect(other)} in Probably.DailyStats to be a field of type #{type}",
                     fn -> Probably.Ecto.merge(TestRepo, %DailyStats{id: 1}, other, sketch) end
      end
    end

    test "values for the key of the row" do
      for {field, {empty, _}} <- @columns do
        assert_raise ArgumentError, "expected Probably.DailyStats to have a value for :day", fn ->
          Probably.Ecto.merge(TestRepo, %DailyStats{}, field, empty, conflict_target: :day)
        end

        assert_raise ArgumentError, "expected Probably.DailyStats to have a value for :id", fn ->
          Probably.Ecto.merge(TestRepo, %DailyStats{day: ~D[2026-12-16]}, field, empty)
        end
      end
    end
  end

  defp wrong_kind(%HLL{}), do: Bloom.new(10_000)
  defp wrong_kind(_sketch), do: HLL.new(12)
end

# A binary fuse filter is replaced, never merged, so the tests below are not for it.
defmodule Probably.EctoBinaryFuseTest do
  use ExUnit.Case, async: false

  alias Ecto.Changeset
  alias Probably.{BinaryFuse, DailyStats, TestRepo}

  @day ~D[2026-12-16]

  @tag :postgres
  test "round trips, and can be replaced" do
    TestRepo.delete_all(DailyStats)
    filter = BinaryFuse.new(1..1_000, 16)
    row = TestRepo.insert!(%DailyStats{day: @day, blocked_addresses: filter})
    assert TestRepo.get!(DailyStats, row.id).blocked_addresses === filter

    for value <- [BinaryFuse.new(1..2_000, 16), nil] do
      row |> Changeset.change(blocked_addresses: value) |> TestRepo.update!()
      assert TestRepo.get!(DailyStats, row.id).blocked_addresses === value
    end
  end

  test "merge says what to do instead" do
    assert_raise ArgumentError, ~r/cannot be merged: make a new one of all items/, fn ->
      filter = BinaryFuse.new([1], 16)
      Probably.Ecto.merge(TestRepo, %DailyStats{day: @day}, :blocked_addresses, filter)
    end

    refute {:merge, 3} in BinaryFuse.Ecto.__info__(:functions)
  end
end

defmodule Probably.EctoStorageTest do
  use ExUnit.Case,
    async: false,
    parameterize: [
      %{field: :visitors, empty: Probably.HLL.new(12), other: Probably.HLL.new(14)},
      %{field: :seen_events, empty: Probably.Bloom.new(10_000), other: Probably.Bloom.new(10)},
      %{
        field: :page_views,
        empty: Probably.CountMin.new(0.005),
        other: Probably.CountMin.new(0.1)
      },
      %{field: :buyers, empty: Probably.MinHash.new(256), other: Probably.MinHash.new(64)},
      # With room for all items of these tests, its counts are exact.
      %{
        field: :top_pages,
        empty: Probably.MisraGries.new(10_000),
        other: Probably.MisraGries.new(9)
      },
      %{
        field: :sampled_visits,
        empty: Probably.Reservoir.new(10_000),
        other: Probably.Reservoir.new(9)
      },
      # With room for all items too, so that the order of merges leaves no trace.
      %{field: :response_times, empty: Probably.KLL.new(20_000), other: Probably.KLL.new(64)},
      %{field: :customer_ids, empty: Probably.IBLT.new(20), other: Probably.IBLT.new(2)}
    ]

  alias Ecto.Changeset
  alias Probably.{DailyStats, KLL, Reservoir, TestRepo}

  @moduletag :postgres
  @day ~D[2026-12-16]

  setup %{field: field, empty: empty} do
    TestRepo.delete_all(DailyStats)

    %{
      sketch: &fill(empty, &1),
      insert: &TestRepo.insert!(Map.put(%DailyStats{day: @day}, field, &1)),
      stored: &settled(Map.fetch!(TestRepo.get!(DailyStats, &1.id), field)),
      merge: &Probably.Ecto.merge(TestRepo, &1, field, &2),
      upsert:
        &Probably.Ecto.merge(TestRepo, %DailyStats{day: @day}, field, &1, conflict_target: :day)
    }
  end

  # With numbers that depend on the item, samples can be told to be equal.
  defp fill(%Reservoir{} = empty, items) do
    Enum.reduce(items, empty, &Reservoir.add_random(&2, &1, Probably.Hash.hash(&1)))
  end

  defp fill(empty, items), do: settled(Enum.into(items, empty))

  # The order in which items came is no part of what a sketch says.
  defp settled(%KLL{levels: levels} = sketch),
    do: %{sketch | levels: Enum.map(levels, &Enum.sort/1)}

  defp settled(sketch), do: sketch

  test "round trips, with nil for nil", context do
    %{field: field, sketch: sketch, insert: insert, stored: stored} = context
    row = insert.(sketch.(1..1000))
    assert stored.(row) === sketch.(1..1000)

    row |> Changeset.change([{field, nil}]) |> TestRepo.update!()
    assert stored.(row) == nil
  end

  test "loading a corrupted column raises", %{field: field, sketch: sketch, insert: insert} do
    row = insert.(sketch.(1..10))

    TestRepo.query!(
      "UPDATE daily_stats SET #{field} = set_byte(#{field}, 50, get_byte(#{field}, 50) # 1)"
    )

    assert_raise ArgumentError, ~r/cannot load/, fn -> TestRepo.get!(DailyStats, row.id) end
  end

  test "merge updates an existing row", context do
    %{field: field, sketch: sketch, insert: insert, stored: stored, merge: merge} = context
    row = insert.(sketch.(1..1000))
    assert {:ok, %{^field => merged}} = merge.(row, sketch.(500..2000))
    # Both lots, as some sketches count those in both twice.
    assert settled(merged) === sketch.(Enum.concat(1..1000, 500..2000))
    assert stored.(row) === settled(merged)
  end

  test "merge fills a column that was nil", context do
    %{sketch: sketch, insert: insert, stored: stored, merge: merge} = context
    row = insert.(nil)
    assert {:ok, _} = merge.(row, sketch.(1..10))
    assert stored.(row) === sketch.(1..10)
  end

  test "merge writes nothing when there is nothing new", context do
    %{field: field, sketch: sketch, insert: insert, merge: merge} = context
    row = insert.(sketch.(1..1000))
    # Counting items again is something new.
    nothing_new = if field in [:visitors, :seen_events, :buyers], do: 1..500, else: []
    version = fn -> TestRepo.query!("SELECT xmin, ctid FROM daily_stats").rows end
    before = version.()
    assert {:ok, same} = merge.(row, sketch.(nothing_new))
    assert version.() == before
    assert same.updated_at == row.updated_at
  end

  test "merge reports missing rows and other sizes", context do
    %{empty: empty, other: other, insert: insert, stored: stored, merge: merge} = context
    row = insert.(empty)
    assert {:error, :incompatible} = merge.(row, other)
    assert stored.(row) === empty
    TestRepo.delete!(row)
    assert {:error, :not_found} = merge.(row, empty)
  end

  # It would otherwise stay, and refuse every sketch that does have the right size.
  test "the first sketch must have the size the field asks for", context do
    %{empty: empty, other: other, insert: insert, stored: stored} = context
    assert {:error, :incompatible} = context.upsert.(other)
    assert TestRepo.aggregate(DailyStats, :count) == 0

    row = insert.(nil)
    assert {:error, :incompatible} = context.merge.(row, other)
    assert stored.(row) == nil
    assert {:ok, _} = context.merge.(row, empty)
  end

  test "rows from before a change of options keep their size", context do
    %{other: other, insert: insert, stored: stored, merge: merge} = context
    row = insert.(other)
    assert {:ok, _} = merge.(row, fill(other, 1..5))
    assert stored.(row) === fill(other, 1..5)
  end

  test "concurrent merges into one row lose nothing", context do
    %{empty: empty, sketch: sketch, insert: insert, stored: stored, merge: merge} = context
    row = insert.(empty)

    1..200
    |> Task.async_stream(fn n -> {:ok, _} = merge.(row, sketch.((n * 50)..(n * 50 + 49))) end,
      max_concurrency: 20,
      timeout: 30_000
    )
    |> Stream.run()

    assert stored.(row) === sketch.(50..10_049)
  end

  test "concurrent first merges create one row and lose nothing", context do
    %{field: field, sketch: sketch, upsert: upsert} = context

    for round <- 1..25 do
      TestRepo.delete_all(DailyStats)

      1..20
      |> Task.async_stream(fn n -> {:ok, _} = upsert.(sketch.([100 * round + n])) end,
        max_concurrency: 20
      )
      |> Stream.run()

      assert [%{^field => merged}] = TestRepo.all(DailyStats)
      assert settled(merged) === sketch.(for n <- 1..20, do: 100 * round + n)
    end
  end

  test "the naive way does lose items, which is why merge exists", context do
    %{field: field, empty: empty, sketch: sketch, insert: insert, stored: stored} = context
    row = insert.(empty)

    1..200
    |> Task.async_stream(
      fn n ->
        %{^field => old} = row = TestRepo.get!(DailyStats, row.id)
        row |> Changeset.change([{field, fill(old, [n])}]) |> TestRepo.update!()
      end,
      max_concurrency: 20
    )
    |> Stream.run()

    refute stored.(row) == sketch.(1..200)
  end
end
