defmodule Probably.EctoTest do
  use ExUnit.Case, async: false

  alias Ecto.Changeset
  alias Probably.{Codec, DailyStats, HLL, TestRepo}

  @day ~D[2026-12-16]

  defp sketch(items, precision \\ 12), do: Enum.into(items, HLL.new(precision))

  defp merge(row, sketch, opts \\ []),
    do: Probably.Ecto.merge(TestRepo, row, :visitors, sketch, opts)

  defp upsert(sketch), do: merge(%DailyStats{day: @day}, sketch, conflict_target: :day)

  describe "options" do
    test "are checked when the schema compiles" do
      assert_raise ArgumentError, ~r/requires the :sketch option/, fn ->
        Probably.Ecto.init([])
      end

      assert_raise ArgumentError, ~r/to be Probably.HLL/, fn ->
        Probably.Ecto.init(sketch: Map)
      end

      assert_raise ArgumentError, ~r/in 4..16/, fn ->
        Probably.Ecto.init(sketch: HLL, precision: 30)
      end
    end
  end

  describe "cast" do
    test "accepts sketches of the field's precision" do
      hll = sketch(1..10)

      assert %{valid?: true} =
               change = Changeset.cast(%DailyStats{}, %{visitors: hll}, [:visitors])

      assert change.changes.visitors == hll
    end

    test "rejects bytes, other precisions and malformed sketches" do
      encoded = Codec.encode(sketch(1..10))
      malformed = %HLL{precision: 12, registers: "short"}

      for value <- [encoded, sketch(1..10, 14), malformed, "text", 1] do
        refute Changeset.cast(%DailyStats{}, %{visitors: value}, [:visitors]).valid?
      end
    end
  end

  describe "storage" do
    @describetag :postgres

    setup do
      TestRepo.delete_all(DailyStats)
      :ok
    end

    test "round trips, with nil for nil" do
      hll = sketch(1..1000)
      %{id: id} = TestRepo.insert!(%DailyStats{day: @day, visitors: hll})
      assert TestRepo.get!(DailyStats, id).visitors == hll

      %{id: id} = TestRepo.insert!(%DailyStats{day: ~D[2026-12-17]})
      assert TestRepo.get!(DailyStats, id).visitors == nil
    end

    test "loading a corrupted column raises" do
      %{id: id} = TestRepo.insert!(%DailyStats{day: @day, visitors: sketch(1..10)})
      TestRepo.query!("UPDATE daily_stats SET visitors = set_byte(visitors, 50, 9)")
      assert_raise ArgumentError, ~r/cannot load/, fn -> TestRepo.get!(DailyStats, id) end
    end

    test "merge updates an existing row" do
      row = TestRepo.insert!(%DailyStats{day: @day, visitors: sketch(1..1000)})
      assert {:ok, merged} = merge(row, sketch(500..2000))
      assert merged.visitors == sketch(1..2000)
      assert TestRepo.get!(DailyStats, row.id).visitors == sketch(1..2000)
    end

    test "merge fills a column that was nil" do
      row = TestRepo.insert!(%DailyStats{day: @day})
      assert {:ok, %{visitors: visitors}} = merge(row, sketch(1..10))
      assert visitors == sketch(1..10)
    end

    test "merge writes nothing when there is nothing new" do
      row = TestRepo.insert!(%DailyStats{day: @day, visitors: sketch(1..1000)})
      version = fn -> TestRepo.query!("SELECT xmax, xmin, ctid FROM daily_stats").rows end
      [[_, xmin, ctid]] = version.()
      assert {:ok, same} = merge(row, sketch(1..500))
      assert [[_, ^xmin, ^ctid]] = version.()
      assert same.updated_at == row.updated_at
    end

    test "merge reports missing rows and other precisions" do
      row = TestRepo.insert!(%DailyStats{day: @day, visitors: sketch(1..10)})
      assert {:error, :incompatible} = merge(row, sketch(1..10, 14))
      TestRepo.delete!(row)
      assert {:error, :not_found} = merge(row, sketch(1..10))
    end

    test "merge needs a value for the conflict target" do
      assert_raise ArgumentError, ~r/value for :day/, fn ->
        merge(%DailyStats{}, sketch(1..10), conflict_target: :day)
      end
    end

    test "concurrent merges into one row lose nothing" do
      row = TestRepo.insert!(%DailyStats{day: @day, visitors: HLL.new(12)})

      1..200
      |> Task.async_stream(fn n -> {:ok, _} = merge(row, sketch((n * 50)..(n * 50 + 49))) end,
        max_concurrency: 20,
        timeout: 30_000
      )
      |> Stream.run()

      assert TestRepo.get!(DailyStats, row.id).visitors == sketch(50..10_049)
    end

    test "concurrent first merges create one row and lose nothing" do
      for round <- 1..25 do
        TestRepo.delete_all(DailyStats)

        1..20
        |> Task.async_stream(fn n -> {:ok, _} = upsert(sketch([{round, n}])) end,
          max_concurrency: 20
        )
        |> Stream.run()

        assert [row] = TestRepo.all(DailyStats)
        assert row.visitors == sketch(for n <- 1..20, do: {round, n})
      end
    end

    test "the naive way does lose items, which is why merge exists" do
      row = TestRepo.insert!(%DailyStats{day: @day, visitors: HLL.new(12)})

      1..200
      |> Task.async_stream(
        fn n ->
          stored = TestRepo.get!(DailyStats, row.id)
          stored |> Changeset.change(visitors: HLL.add(stored.visitors, n)) |> TestRepo.update!()
        end,
        max_concurrency: 20
      )
      |> Stream.run()

      refute TestRepo.get!(DailyStats, row.id).visitors == sketch(1..200)
    end
  end
end
