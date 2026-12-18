if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.KLL.Ecto do
    @moduledoc """
    Stores a `Probably.KLL` in a column.

        field :response_times, Probably.KLL.Ecto, size: 200

    Use `Probably.Ecto.merge/5` to add to a stored sketch. `Probably.Ecto` explains
    why, and covers what the columns of all sketches have in common. Merging the same
    sketch again counts its items again.

    ## Options

      * `:size` - the size of new values, from 64 to 65,535. Defaults to 200

    Each item that is kept takes 9 bytes. With the default, a row takes up to 2 KB for
    200 items, and 8 KB for a million.
    """

    use Probably.Ecto.Type, sketch: Probably.KLL

    alias Probably.KLL

    @impl true
    def init(opts) do
      warn_unknown(opts, [:size])

      case Keyword.get(opts, :size, 200) do
        size when size in 64..65_535 ->
          %{size: size}

        size ->
          raise ArgumentError, "expected :size in 64..65_535, got: #{inspect(size)}"
      end
    end

    defp fits?(%KLL{size: size}, %{size: size}), do: true
    defp fits?(_sketch, _size), do: false

    defp misfit(%{size: size}), do: [message: "must have size %{size}", size: size]
  end
end
