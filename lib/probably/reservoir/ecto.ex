if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.Reservoir.Ecto do
    @moduledoc """
    Stores a `Probably.Reservoir` in a column.

        field :sampled_visits, Probably.Reservoir.Ecto, size: 1_000

    Use `Probably.Ecto.merge/5` to add to a stored sketch. `Probably.Ecto` explains
    why, and covers what the columns of all sketches have in common. Merging the same
    sketch again does not harm the sample, but counts its items in the total again.

    ## Options

      * `:size` - the size of new values, up to 10,000. Defaults to 1,000

    Each item in the sample takes its own bytes and 11 more for a string, and 17 bytes
    in all for an integer. So with the default, a row of integers takes up to 17 KB.
    """

    use Probably.Ecto.Type, sketch: Probably.Reservoir

    alias Probably.Reservoir

    @impl true
    def init(opts) do
      warn_unknown(opts, [:size])

      case Keyword.get(opts, :size, 1_000) do
        size when size in 1..10_000 ->
          %{size: size}

        size ->
          raise ArgumentError, "expected :size in 1..10_000, got: #{inspect(size)}"
      end
    end

    defp fits?(%Reservoir{size: size}, %{size: size}), do: true
    defp fits?(_sketch, _size), do: false

    defp misfit(%{size: size}), do: [message: "must have size %{size}", size: size]
  end
end
