if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.HLL.Ecto do
    @moduledoc """
    Stores a `Probably.HLL` in a column.

        field :visitors, Probably.HLL.Ecto, precision: 14

    Use `Probably.Ecto.merge/5` to add to a stored sketch. `Probably.Ecto` explains
    why, and covers what the columns of all sketches have in common.

    ## Options

      * `:precision` - the precision new values must have, from 4 to 16. Defaults to 14

    A row takes `2 ** precision` bytes, so 16 KB by default. PostgreSQL compresses
    that to less than 10 KB.
    """

    use Probably.Ecto.Type, sketch: Probably.HLL

    alias Probably.HLL

    @impl true
    def init(opts) do
      warn_unknown(opts, [:precision])

      case Keyword.get(opts, :precision, 14) do
        precision when precision in 4..16 ->
          %{precision: precision}

        precision ->
          raise ArgumentError, "expected :precision in 4..16, got: #{inspect(precision)}"
      end
    end

    defp fits?(%HLL{precision: precision}, %{precision: precision}), do: true
    defp fits?(_sketch, _size), do: false

    defp misfit(%{precision: precision}),
      do: [message: "must have precision %{precision}", precision: precision]
  end
end
