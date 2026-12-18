if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.MinHash.Ecto do
    @moduledoc """
    Stores a `Probably.MinHash` in a column.

        field :buyers, Probably.MinHash.Ecto, slots: 1_024

    Use `Probably.Ecto.merge/5` to add to a stored sketch. `Probably.Ecto` explains
    why, and covers what the columns of all sketches have in common.

    ## Options

      * `:slots` - the number of slots of new values, up to 65,536. It is rounded up
        to a multiple of 16. Defaults to 1,024

    A row takes 7 bytes per slot, so 7 KB by default.
    """

    use Probably.Ecto.Type, sketch: Probably.MinHash

    alias Probably.MinHash

    @impl true
    def init(opts) do
      warn_unknown(opts, [:slots])

      case Keyword.get(opts, :slots, 1_024) do
        slots when slots in 1..65_536 ->
          %{slots: MinHash.new(slots).slots}

        slots ->
          raise ArgumentError, "expected :slots in 1..65_536, got: #{inspect(slots)}"
      end
    end

    defp fits?(%MinHash{slots: slots}, %{slots: slots}), do: true
    defp fits?(_sketch, _size), do: false

    defp misfit(%{slots: slots}), do: [message: "must have %{slots} slots", slots: slots]
  end
end
