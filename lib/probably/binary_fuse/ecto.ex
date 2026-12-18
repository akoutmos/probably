if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.BinaryFuse.Ecto do
    @moduledoc """
    Stores a `Probably.BinaryFuse` in a column.

        field :blocked_addresses, Probably.BinaryFuse.Ecto, bits: 8

    Nothing can be added to a stored filter, so `Probably.Ecto.merge/5` does not take
    one. To change the set, make a new filter of all items and replace the old one:

        filter = Probably.BinaryFuse.new(addresses)
        settings |> Ecto.Changeset.change(blocked_addresses: filter) |> Repo.update()

    `Probably.Ecto` covers what the columns of all sketches have in common.

    ## Options

      * `:bits` - size of the fingerprints of new values, 8 or 16. Defaults to 8

    A row takes a little more than `:bits` for each item: 11 KB for 8,000 of them, and
    1.2 MB for a million.
    """

    use Probably.Ecto.Type, sketch: Probably.BinaryFuse, merge: false

    alias Probably.BinaryFuse

    @impl true
    def init(opts) do
      warn_unknown(opts, [:bits])

      case Keyword.get(opts, :bits, 8) do
        bits when bits in [8, 16] -> %{bits: bits}
        bits -> raise ArgumentError, "expected :bits to be 8 or 16, got: #{inspect(bits)}"
      end
    end

    defp fits?(%BinaryFuse{bits: bits}, %{bits: bits}), do: true
    defp fits?(_filter, _size), do: false

    defp misfit(%{bits: bits}),
      do: [message: "must have fingerprints of %{bits} bits", bits: bits]
  end
end
