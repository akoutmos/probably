if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.Ecto do
    @moduledoc """
    Store sketches as ordinary columns, and add to them safely.

    Each sketch has an Ecto type with options of its own: `Probably.HLL.Ecto`,
    `Probably.Bloom.Ecto`, `Probably.BinaryFuse.Ecto`, `Probably.CountMin.Ecto`,
    `Probably.MinHash.Ecto`, `Probably.MisraGries.Ecto`, `Probably.KLL.Ecto`,
    `Probably.Reservoir.Ecto` and `Probably.IBLT.Ecto`. All are a plain `:binary` in
    the database:

        # migration
        create table(:daily_stats) do
          add :day, :date, null: false
          add :visitors, :binary
          add :seen_events, :binary
          add :page_views, :binary
          add :buyers, :binary
          add :top_pages, :binary
          add :response_times, :binary
        end

        create unique_index(:daily_stats, [:day])

        # schema
        schema "daily_stats" do
          field :day, :date
          field :visitors, Probably.HLL.Ecto, precision: 14
          field :seen_events, Probably.Bloom.Ecto, items: 100_000
          field :page_views, Probably.CountMin.Ecto, error: 0.001
          field :buyers, Probably.MinHash.Ecto, slots: 1_024
          field :top_pages, Probably.MisraGries.Ecto, size: 100
          field :response_times, Probably.KLL.Ecto, size: 200
        end

    Options are checked when the schema compiles. A value out of range raises, and an
    option the type does not take, such as `precison: 10`, gets a warning.

    PostgreSQL is the only supported database, as it is the only one this is tested
    with.

    ## Updating a stored sketch

    Do not load a sketch, add to it and save it with `Repo.update/2`. Two
    processes doing that at once overwrite each other, and the items one of them
    added are lost. A Bloom filter then denies having seen them, which it promises
    never to do. Collect items in a sketch of your own and hand it to `merge/5`,
    which locks the row:

        visitors = Probably.HLL.add_all(Probably.HLL.new(), user_ids)

        Probably.Ecto.merge(Repo, %DailyStats{day: today}, :visitors, visitors,
          conflict_target: :day
        )

    Merge in batches rather than once per item, because every merge that adds
    something reads and writes the whole sketch. For the same reason, select only the
    columns you need when listing rows.

    Merging the same sketch again changes nothing for `Probably.HLL`, `Probably.Bloom`
    and `Probably.MinHash`. The others then count its items twice, and
    `Probably.Reservoir` only does so in its total. Before you retry a merge of those,
    make sure that it did not go through. One way is to record the batch in the same
    transaction.

    A `Probably.BinaryFuse` cannot be merged, only replaced by a new one. As nothing is
    added to what is stored, `Repo.update/2` is safe for it.

    ## Changing options

    The options of a field say which size new values must have. Changing them does not
    make stored sketches unreadable. They load with the size they were saved with, but
    no longer merge with new ones, which `merge/5` reports as
    `{:error, :incompatible}`. A sketch cannot be resized, so such a row keeps its
    size until you set the column to `nil` and fill it again.
    """

    import Ecto.Query, only: [from: 2, where: 3]

    alias Probably.{
      BinaryFuse,
      Bloom,
      Codec,
      CountMin,
      HLL,
      IBLT,
      KLL,
      MinHash,
      MisraGries,
      Reservoir
    }

    @doc """
    Merges a sketch into the one stored in `field`, holding a lock on the row.

    The row is read with `SELECT ... FOR UPDATE` inside a transaction, so
    concurrent merges into it queue up and none is lost. When the sketch adds
    nothing new, the row is left alone and nothing is written.

    By default `struct` is an existing row, found by its primary key. Returns
    `{:error, :not_found}` if it is gone.

    With `:conflict_target`, `struct` describes the row to merge into, which is
    created first if needed. The target names the field or fields of a unique
    index, and `struct` must have values for them:

        Probably.Ecto.merge(Repo, %DailyStats{day: today}, :visitors, sketch,
          conflict_target: :day
        )

    Returns `{:ok, struct}` with the merged sketch, or `{:error, changeset}`.
    Returns `{:error, :incompatible}` when the stored sketch has another size, when
    there is none yet and the given one lacks the size the field asks for, and when
    the given one is not valid.

    Raises `ArgumentError`, before anything reaches the database, when `sketch` is
    not a sketch or is a `Probably.BinaryFuse`, when `field` is not of the Ecto type
    of that sketch, when `struct` has no value for the primary key or the conflict
    target, and when the schema has no primary key and no `:conflict_target` is given.
    Ecto raises too when the stored value cannot be loaded, as it does for any query.

    It joins the surrounding transaction when there is one, and the row then
    stays locked until that ends. If one transaction merges into several rows,
    always do so in the same order, or two of them may deadlock. An error then
    aborts the surrounding transaction too, as Ecto does for any transaction
    inside another.

    ## Options

      * `:conflict_target` - a field, or list of fields, with a unique index

    Other options, such as `:prefix` and `:timeout`, are passed to the repo.
    """
    @spec merge(module(), Ecto.Schema.t(), atom(), Codec.sketch(), keyword()) ::
            {:ok, Ecto.Schema.t()}
            | {:error, :not_found | :incompatible | Ecto.Changeset.t()}
    def merge(repo, %schema{} = struct, field, sketch, opts \\ []) when is_atom(field) do
      type = type!(sketch)
      params = params!(schema, field, type)
      {target, opts} = Keyword.pop(opts, :conflict_target)
      keys = if target, do: List.wrap(target), else: schema.__schema__(:primary_key)
      query = locked_row(schema, struct, keys)

      repo.transact(
        fn ->
          # ON CONFLICT DO NOTHING waits for a concurrent insert of the same row
          # to commit, so the row exists by the time it is locked below.
          if target do
            repo.insert!(
              Map.put(struct, field, nil),
              [on_conflict: :nothing, conflict_target: keys] ++ opts
            )
          end

          with {:ok, row} <- fetch(repo, query, opts),
               {:ok, merged} <- merged(type, Map.fetch!(row, field), sketch, params) do
            # An unchanged sketch makes an empty changeset, which Ecto does not write.
            row |> Ecto.Changeset.change([{field, merged}]) |> repo.update(opts)
          end
        end,
        opts
      )
    end

    defp type!(%HLL{}), do: HLL.Ecto
    defp type!(%Bloom{}), do: Bloom.Ecto
    defp type!(%CountMin{}), do: CountMin.Ecto
    defp type!(%MinHash{}), do: MinHash.Ecto
    defp type!(%MisraGries{}), do: MisraGries.Ecto
    defp type!(%Reservoir{}), do: Reservoir.Ecto
    defp type!(%KLL{}), do: KLL.Ecto
    defp type!(%IBLT{}), do: IBLT.Ecto

    defp type!(%BinaryFuse{}) do
      raise ArgumentError,
            "a Probably.BinaryFuse cannot be merged: make a new one of all items and save " <>
              "that with Ecto.Repo.update/2"
    end

    defp type!(other), do: raise(ArgumentError, "expected a sketch, got: #{inspect(other)}")

    defp params!(schema, field, type) do
      case schema.__schema__(:type, field) do
        {:parameterized, {^type, params}} ->
          params

        _ ->
          raise ArgumentError,
                "expected #{inspect(field)} in #{inspect(schema)} to be a field of type " <>
                  inspect(type)
      end
    end

    defp fetch(repo, query, opts) do
      case repo.one(query, opts) do
        nil -> {:error, :not_found}
        row -> {:ok, row}
      end
    end

    defp merged(type, stored, sketch, params) do
      case type.merge(stored, sketch, params) do
        {:ok, merged} -> {:ok, merged}
        _ -> {:error, :incompatible}
      end
    end

    defp locked_row(schema, _struct, []) do
      raise ArgumentError,
            "expected #{inspect(schema)} to have a primary key, or a :conflict_target"
    end

    defp locked_row(schema, struct, keys) do
      Enum.reduce(keys, from(row in schema, lock: "FOR UPDATE"), fn key, query ->
        case Map.fetch!(struct, key) do
          nil ->
            raise ArgumentError, "expected #{inspect(schema)} to have a value for #{inspect(key)}"

          value ->
            where(query, [row], field(row, ^key) == ^value)
        end
      end)
    end
  end
end
