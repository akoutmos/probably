if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.CountMin.Ecto do
    @moduledoc """
    Stores a `Probably.CountMin` in a column.

        field :page_views, Probably.CountMin.Ecto, error: 0.001

    Use `Probably.Ecto.merge/5` to add to a stored sketch. `Probably.Ecto` explains
    why, and covers what the columns of all sketches have in common. Merging the same
    sketch again counts its items again.

    ## Options

    These are the arguments of `Probably.CountMin.new/2`. New values must have the
    size it gives for them:

      * `:error` - how much too high an estimate may be, as a fraction of the sum of
        all counts, from 0.000001 to 0.5. Defaults to 0.001
      * `:confidence` - the probability that it is not more, from 0.5 to 0.999999.
        Defaults to 0.99

    A row takes 95 KB by default, in proportion to `1 / error`. PostgreSQL stores a
    sketch with a million different items in 26 KB.
    """

    use Probably.Ecto.Type, sketch: Probably.CountMin

    alias Probably.CountMin

    @impl true
    def init(opts) do
      warn_unknown(opts, [:error, :confidence])

      error = Keyword.get(opts, :error, 0.001)
      confidence = Keyword.get(opts, :confidence, 0.99)

      if not is_number(error) or error < 1.0e-6 or error > 0.5 do
        raise ArgumentError, "expected :error between 0.000001 and 0.5, got: #{inspect(error)}"
      end

      if not is_number(confidence) or confidence < 0.5 or confidence > 0.999999 do
        raise ArgumentError,
              "expected :confidence between 0.5 and 0.999999, got: #{inspect(confidence)}"
      end

      %CountMin{width: width, depth: depth} = CountMin.new(error, confidence)
      %{error: error, confidence: confidence, width: width, depth: depth}
    end

    defp fits?(%CountMin{width: w, depth: d}, %{width: w, depth: d}), do: true
    defp fits?(_sketch, _size), do: false

    defp misfit(%{error: error, confidence: confidence}) do
      [
        message: "must be made for an error of %{error} with a confidence of %{confidence}",
        error: error,
        confidence: confidence
      ]
    end
  end
end
