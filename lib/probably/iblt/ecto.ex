if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.IBLT.Ecto do
    @moduledoc """
    Stores a `Probably.IBLT` in a column.

        field :customer_ids, Probably.IBLT.Ecto, differences: 100

    Use `Probably.Ecto.merge/5` to add to a stored table. `Probably.Ecto` explains
    why, and covers what the columns of all sketches have in common. Merging the same
    table again adds its items again, which makes them differ from other tables.

    To take items out, merge a table that they were taken out of:

        gone = Probably.IBLT.remove(Probably.IBLT.new(100), customer_id)
        Probably.Ecto.merge(Repo, shop, :customer_ids, gone)

    ## Options

      * `:differences` - how many differences new values are made for, up to
        1,000,000. Defaults to 100

    A row with many items takes about 45 bytes for each difference and 2 KB more, when
    the items are integers. With the default that is 7 KB.
    """

    use Probably.Ecto.Type, sketch: Probably.IBLT

    alias Probably.IBLT

    @impl true
    def init(opts) do
      warn_unknown(opts, [:differences])

      case Keyword.get(opts, :differences, 100) do
        differences when differences in 1..1_000_000 ->
          %{width: IBLT.new(differences).width, differences: differences}

        differences ->
          raise ArgumentError,
                "expected :differences in 1..1_000_000, got: #{inspect(differences)}"
      end
    end

    defp fits?(%IBLT{width: width}, %{width: width}), do: true
    defp fits?(_sketch, _size), do: false

    defp misfit(%{differences: differences}),
      do: [message: "must be made for %{differences} differences", differences: differences]
  end
end
