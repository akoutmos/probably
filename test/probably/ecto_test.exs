defmodule Probably.EctoTest do
  use ExUnit.Case, async: true

  alias Ecto.Changeset
  alias Probably.{Bloom, Codec, DailyStats, HLL}

  defp init(opts), do: Probably.Ecto.init(opts)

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
      for {message, opts} <- [
            {~r/requires the :sketch option/, []},
            {~r/to be Probably.HLL or Probably.Bloom/, [sketch: Map]},
            {~r/:precision in 4..16/, [sketch: HLL, precision: 30]},
            {~r/:items to be the number of items/, [sketch: Bloom]},
            {~r/:items to be the number of items/, [sketch: Bloom, items: 0]},
            {~r/:error_rate between/, [sketch: Bloom, items: 10, error_rate: 1]},
            {~r/:error_rate between/, [sketch: Bloom, items: 10, error_rate: "0.1"]},
            {~r/is too large/, [sketch: Bloom, items: 10 ** 12]}
          ] do
        assert_raise ArgumentError, message, fn -> init(opts) end
      end
    end

    test "default to those of new/0 and new/2" do
      assert init(sketch: HLL).precision == HLL.new().precision

      %Bloom{blocks: blocks, hashes: hashes} = Bloom.new(1_000)
      assert %{blocks: ^blocks, hashes: ^hashes} = init(sketch: Bloom, items: 1_000)
    end

    test "size Bloom filters as new/2 does" do
      %Bloom{blocks: blocks, hashes: hashes} = Bloom.new(1_000, 0.001)

      assert %{blocks: ^blocks, hashes: ^hashes} =
               init(sketch: Bloom, items: 1_000, error_rate: 0.001)
    end
  end

  describe "cast" do
    test "accepts sketches of the field's size" do
      for {field, sketch} <- [
            visitors: HLL.add(HLL.new(12), 1),
            seen_events: Bloom.add(Bloom.new(10_000), 1)
          ] do
        assert %{valid?: true, changes: changes} = cast(field, sketch)
        assert changes == %{field => sketch}
      end
    end

    test "says which size a sketch must have" do
      assert errors(cast(:visitors, HLL.new(14))) == %{visitors: ["must have precision 12"]}

      %Bloom{blocks: blocks, hashes: hashes} = Bloom.new(10_000)

      for filter <- [Bloom.sized(blocks + 1, hashes), Bloom.sized(blocks, hashes + 1)] do
        assert errors(cast(:seen_events, filter)) ==
                 %{seen_events: ["must be made for 10000 items at an error rate of 0.01"]}
      end
    end

    test "rejects bytes, malformed sketches, other sketches and other terms" do
      filter = Bloom.new(10_000)

      for value <- [Codec.encode(HLL.new(12)), %HLL{precision: 12, registers: "short"}] do
        refute cast(:visitors, value).valid?
      end

      for value <- [Codec.encode(filter), %{filter | tree: {}}] do
        refute cast(:seen_events, value).valid?
      end

      refute cast(:visitors, filter).valid?
      refute cast(:seen_events, HLL.new(12)).valid?

      for field <- [:visitors, :seen_events], value <- ["text", 1, %{}, ~D[2026-12-16]] do
        refute cast(field, value).valid?
      end
    end
  end

  test "columns hold one kind of sketch" do
    hll = init(sketch: HLL)
    bloom = init(sketch: Bloom, items: 10)

    assert Probably.Ecto.dump(Bloom.new(10), nil, hll) == :error
    assert Probably.Ecto.dump(HLL.new(), nil, bloom) == :error
    assert Probably.Ecto.load(Codec.encode(Bloom.new(10)), nil, hll) == :error
    assert Probably.Ecto.load(Codec.encode(HLL.new()), nil, bloom) == :error
  end

  test "sketches of another size still load and save" do
    for {sketch, params} <- [
          {HLL.new(10), init(sketch: HLL)},
          {Bloom.new(10_000), init(sketch: Bloom, items: 10)}
        ] do
      assert {:ok, column} = Probably.Ecto.dump(sketch, nil, params)
      assert Probably.Ecto.load(column, nil, params) == {:ok, sketch}
    end
  end
end

defmodule Probably.EctoStorageTest do
  use ExUnit.Case,
    async: false,
    parameterize: [
      %{field: :visitors, empty: Probably.HLL.new(12), other: Probably.HLL.new(14)},
      %{field: :seen_events, empty: Probably.Bloom.new(10_000), other: Probably.Bloom.new(10)}
    ]

  alias Ecto.Changeset
  alias Probably.{Bloom, DailyStats, HLL, TestRepo}

  @moduletag :postgres
  @day ~D[2026-12-16]

  setup %{field: field, empty: empty} do
    TestRepo.delete_all(DailyStats)

    %{
      sketch: &Enum.into(&1, empty),
      insert: &TestRepo.insert!(Map.put(%DailyStats{day: @day}, field, &1)),
      stored: &Map.fetch!(TestRepo.get!(DailyStats, &1.id), field),
      merge: &Probably.Ecto.merge(TestRepo, &1, field, &2),
      upsert:
        &Probably.Ecto.merge(TestRepo, %DailyStats{day: @day}, field, &1, conflict_target: :day)
    }
  end

  test "round trips, with nil for nil", %{sketch: sketch, insert: insert, stored: stored} do
    row = insert.(sketch.(1..1000))
    assert stored.(row) === sketch.(1..1000)

    row |> Changeset.change([{:visitors, nil}, {:seen_events, nil}]) |> TestRepo.update!()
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
    assert merged === sketch.(1..2000)
    assert stored.(row) === sketch.(1..2000)
  end

  test "merge fills a column that was nil", context do
    %{sketch: sketch, insert: insert, stored: stored, merge: merge} = context
    row = insert.(nil)
    assert {:ok, _} = merge.(row, sketch.(1..10))
    assert stored.(row) === sketch.(1..10)
  end

  test "merge writes nothing when there is nothing new", context do
    %{sketch: sketch, insert: insert, merge: merge} = context
    row = insert.(sketch.(1..1000))
    version = fn -> TestRepo.query!("SELECT xmin, ctid FROM daily_stats").rows end
    before = version.()
    assert {:ok, same} = merge.(row, sketch.(1..500))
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
    assert {:ok, _} = merge.(row, Enum.into(1..5, other))
    assert stored.(row) === Enum.into(1..5, other)
  end

  test "merge needs a value for the conflict target", %{field: field, empty: empty} do
    assert_raise ArgumentError, ~r/value for :day/, fn ->
      Probably.Ecto.merge(TestRepo, %DailyStats{}, field, empty, conflict_target: :day)
    end
  end

  test "merge needs a field for that sketch", %{field: field, empty: empty, insert: insert} do
    row = insert.(nil)
    wrong = if field == :visitors, do: Bloom.new(10_000), else: HLL.new(12)

    for {field, sketch} <- [{field, wrong}, {:day, empty}, {:nope, empty}] do
      assert_raise ArgumentError, ~r/to be a Probably.Ecto field with/, fn ->
        Probably.Ecto.merge(TestRepo, row, field, sketch)
      end
    end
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
      |> Task.async_stream(fn n -> {:ok, _} = upsert.(sketch.([{round, n}])) end,
        max_concurrency: 20
      )
      |> Stream.run()

      assert [%{^field => merged}] = TestRepo.all(DailyStats)
      assert merged === sketch.(for n <- 1..20, do: {round, n})
    end
  end

  test "the naive way does lose items, which is why merge exists", context do
    %{field: field, empty: empty, sketch: sketch, insert: insert, stored: stored} = context
    row = insert.(empty)

    1..200
    |> Task.async_stream(
      fn n ->
        %{^field => old} = row = TestRepo.get!(DailyStats, row.id)
        row |> Changeset.change([{field, Enum.into([n], old)}]) |> TestRepo.update!()
      end,
      max_concurrency: 20
    )
    |> Stream.run()

    refute stored.(row) == sketch.(1..200)
  end
end
