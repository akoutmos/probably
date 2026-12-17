if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.Ecto do
    @moduledoc """
    Store sketches as ordinary columns.

        # migration
        create table(:daily_stats) do
          add :day, :date, null: false
          add :visitors, :binary
          add :seen_events, :binary
          add :page_views, :binary
          add :buyers, :binary
          add :top_pages, :binary
        end

        create unique_index(:daily_stats, [:day])

        # schema
        schema "daily_stats" do
          field :day, :date
          field :visitors, Probably.Ecto, sketch: Probably.HLL, precision: 14
          field :seen_events, Probably.Ecto, sketch: Probably.Bloom, items: 100_000
          field :page_views, Probably.Ecto, sketch: Probably.CountMin, error: 0.001
          field :buyers, Probably.Ecto, sketch: Probably.MinHash, slots: 1_024
          field :top_pages, Probably.Ecto, sketch: Probably.MisraGries, size: 100
        end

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

    Merge in batches rather than once per item, because every change rewrites
    the whole column.

    Merging the same sketch again changes nothing, except for `Probably.CountMin`
    and `Probably.MisraGries`, which then count its items twice. Before you retry a
    merge of those, make sure that it did not go through. One way is to record the
    batch in the same transaction.

    ## Options

      * `:sketch` (required) - the sketch module, `Probably.HLL`, `Probably.Bloom`,
        `Probably.CountMin`, `Probably.MinHash` or `Probably.MisraGries`

    For `Probably.HLL`:

      * `:precision` - the precision new values must have. Defaults to 14

    For `Probably.Bloom`, the arguments of `Probably.Bloom.new/2`. New values must
    have the size it gives for them:

      * `:items` (required) - how many items to expect in one row, in total
      * `:error_rate` - the error rate to have with that many. Defaults to 0.01

    For `Probably.CountMin`, likewise the arguments of `Probably.CountMin.new/2`:

      * `:error` - how much too high an estimate may be, as a fraction of the sum
        of all counts. Defaults to 0.001
      * `:confidence` - the probability that it is not more. Defaults to 0.99

    For `Probably.MinHash`:

      * `:slots` - the number of slots of new values, rounded up to a multiple of 16.
        Defaults to 1,024

    For `Probably.MisraGries`:

      * `:size` - the size of new values. Defaults to 100

    Changing these later does not make stored sketches unreadable. They load with
    the size they were saved with, but no longer merge with new ones, which
    `merge/5` reports as `{:error, :incompatible}`. A sketch cannot be resized, so
    such a row keeps its size until you set the column to `nil` and fill it again.

    ## Size

    Every merge that adds something reads and writes the whole sketch, and all but
    `Probably.MisraGries` have their full size from the start. Select only the columns
    you need when listing rows. With the default options, rows take:

      * `Probably.HLL`: 16 KB
      * `Probably.Bloom`: 1.2 bytes per expected item, so 1.2 MB for a million.
        Prefer a row per day or per customer to one large filter
      * `Probably.CountMin`: 95 KB
      * `Probably.MinHash`: 7 KB
      * `Probably.MisraGries`: up to 200 items, with 11 bytes more for each string and
        17 bytes in all for each integer

    PostgreSQL compresses sketches that are far from full.
    """

    use Ecto.ParameterizedType

    import Ecto.Query, only: [from: 2, where: 3]

    alias Probably.{Bloom, Codec, CountMin, HLL, MinHash, MisraGries}

    @impl true
    def init(opts) do
      case Keyword.fetch(opts, :sketch) do
        {:ok, HLL} ->
          init_hll(Keyword.get(opts, :precision, 14))

        {:ok, Bloom} ->
          init_bloom(Keyword.get(opts, :items), Keyword.get(opts, :error_rate, 0.01))

        {:ok, CountMin} ->
          init_count_min(Keyword.get(opts, :error, 0.001), Keyword.get(opts, :confidence, 0.99))

        {:ok, MinHash} ->
          init_min_hash(Keyword.get(opts, :slots, 1_024))

        {:ok, MisraGries} ->
          init_misra_gries(Keyword.get(opts, :size, 100))

        {:ok, other} ->
          raise ArgumentError,
                "expected :sketch to be Probably.HLL, Probably.Bloom, Probably.CountMin, " <>
                  "Probably.MinHash or Probably.MisraGries, got: #{inspect(other)}"

        :error ->
          raise ArgumentError, "Probably.Ecto requires the :sketch option"
      end
    end

    defp init_hll(precision) when precision in 4..16, do: %{sketch: HLL, precision: precision}

    defp init_hll(precision),
      do: raise(ArgumentError, "expected :precision in 4..16, got: #{inspect(precision)}")

    defp init_bloom(items, _error_rate) when not is_integer(items) or items < 1 do
      raise ArgumentError,
            "expected :items to be the number of items a Bloom filter is for, " <>
              "got: #{inspect(items)}"
    end

    defp init_bloom(_items, error_rate)
         when not is_number(error_rate) or error_rate < 1.0e-6 or error_rate > 0.5 do
      raise ArgumentError,
            "expected :error_rate between 0.000001 and 0.5, got: #{inspect(error_rate)}"
    end

    defp init_bloom(items, error_rate) do
      %Bloom{blocks: blocks, hashes: hashes} = Bloom.new(items, error_rate)
      %{sketch: Bloom, items: items, error_rate: error_rate, blocks: blocks, hashes: hashes}
    end

    defp init_count_min(error, _confidence)
         when not is_number(error) or error < 1.0e-6 or error > 0.5 do
      raise ArgumentError, "expected :error between 0.000001 and 0.5, got: #{inspect(error)}"
    end

    defp init_count_min(_error, confidence)
         when not is_number(confidence) or confidence < 0.5 or confidence > 0.999999 do
      raise ArgumentError,
            "expected :confidence between 0.5 and 0.999999, got: #{inspect(confidence)}"
    end

    defp init_count_min(error, confidence) do
      %CountMin{width: width, depth: depth} = CountMin.new(error, confidence)
      %{sketch: CountMin, error: error, confidence: confidence, width: width, depth: depth}
    end

    defp init_min_hash(slots) when slots in 1..65_536,
      do: %{sketch: MinHash, slots: MinHash.new(slots).slots}

    defp init_min_hash(slots),
      do: raise(ArgumentError, "expected :slots in 1..65_536, got: #{inspect(slots)}")

    defp init_misra_gries(size) when size in 1..65_535, do: %{sketch: MisraGries, size: size}

    defp init_misra_gries(size),
      do: raise(ArgumentError, "expected :size in 1..65_535, got: #{inspect(size)}")

    @impl true
    def type(_params), do: :binary

    # Only sketches, never bytes: what is cast comes from outside, so accepting
    # an encoded sketch would let a form submission forge one.
    @impl true
    def cast(nil, _params), do: {:ok, nil}

    def cast(%kind{} = sketch, %{sketch: kind} = params) do
      cond do
        not fits?(sketch, params) -> {:error, misfit(params)}
        kind.valid?(sketch) -> {:ok, sketch}
        true -> :error
      end
    end

    def cast(_, _params), do: :error

    # Whether a sketch has the size the options of the field ask for.
    defp fits?(%HLL{precision: precision}, %{precision: precision}), do: true
    defp fits?(%Bloom{blocks: b, hashes: h}, %{blocks: b, hashes: h}), do: true
    defp fits?(%CountMin{width: w, depth: d}, %{width: w, depth: d}), do: true
    defp fits?(%MinHash{slots: slots}, %{slots: slots}), do: true
    defp fits?(%MisraGries{size: size}, %{size: size}), do: true
    defp fits?(_sketch, _params), do: false

    defp misfit(%{sketch: HLL, precision: precision}),
      do: [message: "must have precision %{precision}", precision: precision]

    defp misfit(%{sketch: Bloom, items: items, error_rate: error_rate}) do
      [
        message: "must be made for %{items} items at an error rate of %{error_rate}",
        items: items,
        error_rate: error_rate
      ]
    end

    defp misfit(%{sketch: CountMin, error: error, confidence: confidence}) do
      [
        message: "must be made for an error of %{error} with a confidence of %{confidence}",
        error: error,
        confidence: confidence
      ]
    end

    defp misfit(%{sketch: MinHash, slots: slots}),
      do: [message: "must have %{slots} slots", slots: slots]

    defp misfit(%{sketch: MisraGries, size: size}),
      do: [message: "must have size %{size}", size: size]

    @impl true
    def load(nil, _loader, _params), do: {:ok, nil}

    def load(binary, _loader, %{sketch: kind}) do
      case Codec.decode(binary) do
        {:ok, %^kind{} = sketch} -> {:ok, sketch}
        # Damaged, or a sketch of another kind.
        _ -> :error
      end
    end

    # Any size, so that sketches from before a change of options can be saved.
    @impl true
    def dump(nil, _dumper, _params), do: {:ok, nil}
    def dump(%kind{} = sketch, _dumper, %{sketch: kind}), do: {:ok, Codec.encode(sketch)}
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

    Returns `{:ok, struct}` with the merged sketch, or `{:error, changeset}`.
    Returns `{:error, :incompatible}` when the stored sketch has another size, or
    when there is none yet and the given one lacks the size the field asks for.

    It joins the surrounding transaction when there is one, and the row then
    stays locked until that ends. If one transaction merges into several rows,
    always do so in the same order, or two of them may deadlock.

    Requires a database with row locks, such as PostgreSQL. `:conflict_target`
    is not supported by MySQL.

    ## Options

      * `:conflict_target` - a field, or list of fields, with a unique index

    Other options, such as `:prefix` and `:timeout`, are passed to the repo.
    """
    @spec merge(module(), Ecto.Schema.t(), atom(), Codec.sketch(), keyword()) ::
            {:ok, Ecto.Schema.t()}
            | {:error, :not_found | :incompatible | Ecto.Changeset.t()}
    def merge(repo, %schema{} = struct, field, %kind{} = sketch, opts \\ [])
        when is_atom(field) do
      params = params!(schema, field, kind)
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
            row -> merge_into(repo, row, field, sketch, params, opts)
          end
        end,
        opts
      )
    end

    defp params!(schema, field, kind) do
      case schema.__schema__(:type, field) do
        {:parameterized, {__MODULE__, %{sketch: ^kind} = params}} ->
          params

        _ ->
          raise ArgumentError,
                "expected #{inspect(field)} in #{inspect(schema)} to be a Probably.Ecto field " <>
                  "with sketch: #{inspect(kind)}"
      end
    end

    defp merge_into(repo, row, field, sketch, params, opts) do
      case merged(Map.fetch!(row, field), sketch, params) do
        # An unchanged sketch makes an empty changeset, which Ecto does not write.
        {:ok, merged} -> row |> Ecto.Changeset.change([{field, merged}]) |> repo.update(opts)
        _ -> {:error, :incompatible}
      end
    end

    # The first sketch decides which ones can be merged later, so it must fit.
    defp merged(nil, sketch, params), do: cast(sketch, params)

    defp merged(%HLL{precision: p} = stored, %HLL{precision: p} = sketch, _params),
      do: {:ok, HLL.merge(stored, sketch)}

    defp merged(%Bloom{blocks: b, hashes: h} = stored, %Bloom{blocks: b, hashes: h} = sketch, _),
      do: {:ok, Bloom.merge(stored, sketch)}

    defp merged(%CountMin{width: w, depth: d} = a, %CountMin{width: w, depth: d} = b, _params),
      do: {:ok, CountMin.merge(a, b)}

    defp merged(%MinHash{slots: n} = stored, %MinHash{slots: n} = sketch, _params),
      do: {:ok, MinHash.merge(stored, sketch)}

    defp merged(%MisraGries{size: n} = stored, %MisraGries{size: n} = sketch, _params),
      do: {:ok, MisraGries.merge(stored, sketch)}

    defp merged(_stored, _sketch, _params), do: :error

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
