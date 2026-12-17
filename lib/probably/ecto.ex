if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.Ecto do
    @moduledoc """
    Store sketches as ordinary columns.

        # migration
        create table(:daily_stats) do
          add :day, :date, null: false
          add :visitors, :binary
        end

        create unique_index(:daily_stats, [:day])

        # schema
        schema "daily_stats" do
          field :day, :date
          field :visitors, Probably.Ecto, sketch: Probably.HLL, precision: 14
        end

    ## Updating a stored sketch

    Do not load a sketch, add to it and save it with `Repo.update/2`. Two
    processes doing that at once overwrite each other, and the items one of them
    added are lost. Collect items in a sketch of your own and hand it to
    `merge/5`, which locks the row:

        visitors = Probably.HLL.add_all(Probably.HLL.new(), user_ids)

        Probably.Ecto.merge(Repo, %DailyStats{day: today}, :visitors, visitors,
          conflict_target: :day
        )

    Merge in batches rather than once per item, because every change rewrites
    the whole column.

    ## Options

      * `:sketch` (required) - the sketch module, `Probably.HLL`
      * `:precision` - the precision new values must have. Defaults to 14

    Changing `:precision` later does not make stored sketches unreadable. They
    load with the precision they were saved with, but no longer merge with new
    ones, which `merge/5` reports as `{:error, :incompatible}`.
    """

    use Ecto.ParameterizedType

    import Ecto.Query, only: [from: 2, where: 3]

    alias Probably.{Codec, HLL}

    @impl true
    def init(opts) do
      case Keyword.fetch(opts, :sketch) do
        {:ok, HLL} ->
          :ok

        {:ok, other} ->
          raise ArgumentError, "expected :sketch to be Probably.HLL, got: #{inspect(other)}"

        :error ->
          raise ArgumentError, "Probably.Ecto requires the :sketch option"
      end

      precision = Keyword.get(opts, :precision, 14)

      if precision not in 4..16 do
        raise ArgumentError, "expected :precision in 4..16, got: #{inspect(precision)}"
      end

      %{sketch: HLL, precision: precision}
    end

    @impl true
    def type(_params), do: :binary

    # Only sketches, never bytes: what is cast comes from outside, so accepting
    # an encoded sketch would let a form submission forge one.
    @impl true
    def cast(nil, _params), do: {:ok, nil}

    def cast(%HLL{precision: precision} = hll, %{precision: precision}) do
      if HLL.valid?(hll), do: {:ok, hll}, else: :error
    end

    def cast(%HLL{}, %{precision: precision}),
      do: {:error, message: "must have precision %{precision}", precision: precision}

    def cast(_, _params), do: :error

    @impl true
    def load(nil, _loader, _params), do: {:ok, nil}

    def load(binary, _loader, _params) do
      case Codec.decode(binary) do
        {:ok, %HLL{} = hll} -> {:ok, hll}
        # Damaged, or a sketch of another kind.
        _ -> :error
      end
    end

    @impl true
    def dump(nil, _dumper, _params), do: {:ok, nil}
    def dump(%HLL{} = hll, _dumper, _params), do: {:ok, Codec.encode(hll)}
    def dump(_, _dumper, _params), do: :error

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

    Returns `{:ok, struct}` with the merged sketch, `{:error, :incompatible}`
    when the stored sketch has another precision, or `{:error, changeset}`.

    It joins the surrounding transaction when there is one, and the row then
    stays locked until that ends. If one transaction merges into several rows,
    always do so in the same order, or two of them may deadlock.

    Requires a database with row locks, such as PostgreSQL. `:conflict_target`
    is not supported by MySQL.

    ## Options

      * `:conflict_target` - a field, or list of fields, with a unique index

    Other options, such as `:prefix` and `:timeout`, are passed to the repo.
    """
    @spec merge(module(), Ecto.Schema.t(), atom(), HLL.t(), keyword()) ::
            {:ok, Ecto.Schema.t()}
            | {:error, :not_found | :incompatible | Ecto.Changeset.t()}
    def merge(repo, %schema{} = struct, field, %HLL{} = sketch, opts \\ []) when is_atom(field) do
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

          case repo.one(query, opts) do
            nil -> {:error, :not_found}
            row -> merge_into(repo, row, field, sketch, opts)
          end
        end,
        opts
      )
    end

    defp merge_into(repo, row, field, sketch, opts) do
      case Map.fetch!(row, field) do
        nil -> update(repo, row, field, sketch, opts)
        %HLL{precision: p} when p != sketch.precision -> {:error, :incompatible}
        stored -> update(repo, row, field, HLL.merge(stored, sketch), opts)
      end
    end

    # An unchanged sketch makes an empty changeset, which Ecto does not write.
    defp update(repo, row, field, sketch, opts),
      do: row |> Ecto.Changeset.change([{field, sketch}]) |> repo.update(opts)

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
