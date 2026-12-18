if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.MisraGries.Ecto do
    @moduledoc """
    Stores a `Probably.MisraGries` in a column.

        field :top_pages, Probably.MisraGries.Ecto, size: 100

    Use `Probably.Ecto.merge/5` to add to a stored sketch. `Probably.Ecto` explains
    why, and covers what the columns of all sketches have in common. Merging the same
    sketch again counts its items again.

    ## Options

      * `:size` - the size of new values, up to 65,535. Defaults to 100

    A row holds up to twice as many items as the size, so 200 by default. Each takes
    its own bytes and 11 more for a string, and 17 bytes in all for an integer.
    """

    use Probably.Ecto.Type, sketch: Probably.MisraGries

    alias Probably.MisraGries

    @impl true
    def init(opts) do
      warn_unknown(opts, [:size])

      case Keyword.get(opts, :size, 100) do
        size when size in 1..65_535 ->
          %{size: size}

        size ->
          raise ArgumentError, "expected :size in 1..65_535, got: #{inspect(size)}"
      end
    end

    defp fits?(%MisraGries{size: size}, %{size: size}), do: true
    defp fits?(_sketch, _size), do: false

    defp misfit(%{size: size}), do: [message: "must have size %{size}", size: size]
  end
end
