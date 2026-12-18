if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.Bloom.Ecto do
    @moduledoc """
    Stores a `Probably.Bloom` in a column.

        field :seen_events, Probably.Bloom.Ecto, items: 100_000

    Use `Probably.Ecto.merge/5` to add to a stored filter. `Probably.Ecto` explains
    why, and covers what the columns of all sketches have in common.

    ## Options

    These are the arguments of `Probably.Bloom.new/2`. New values must have the size
    it gives for them:

      * `:items` (required) - how many items to expect in one row, in total
      * `:error_rate` - the error rate to have with that many, from 0.000001 to 0.5.
        Defaults to 0.01

    A row takes 1.2 bytes per expected item with the default error rate, so 1.2 MB
    for a million. Every merge that adds something rewrites all of it, so prefer a
    row per day or per customer to one large filter.
    """

    use Probably.Ecto.Type, sketch: Probably.Bloom

    alias Probably.Bloom

    @impl true
    def init(opts) do
      warn_unknown(opts, [:items, :error_rate])

      items = Keyword.get(opts, :items)
      error_rate = Keyword.get(opts, :error_rate, 0.01)

      if not is_integer(items) or items < 1 do
        raise ArgumentError,
              "expected :items to be the number of items a Bloom filter is for, " <>
                "got: #{inspect(items)}"
      end

      if not is_number(error_rate) or error_rate < 1.0e-6 or error_rate > 0.5 do
        raise ArgumentError,
              "expected :error_rate between 0.000001 and 0.5, got: #{inspect(error_rate)}"
      end

      %Bloom{blocks: blocks, hashes: hashes} = Bloom.new(items, error_rate)
      %{items: items, error_rate: error_rate, blocks: blocks, hashes: hashes}
    end

    defp fits?(%Bloom{blocks: b, hashes: h}, %{blocks: b, hashes: h}), do: true
    defp fits?(_sketch, _size), do: false

    defp misfit(%{items: items, error_rate: error_rate}) do
      [
        message: "must be made for %{items} items at an error rate of %{error_rate}",
        items: items,
        error_rate: error_rate
      ]
    end
  end
end
