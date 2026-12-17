# Times `Probably.MisraGries` and shows how far off it is. Run with:
#
#     mix run bench/misra_gries.exs
#
#     ITEMS=100000 mix run bench/misra_gries.exs

defmodule Bench.MisraGries do
  @moduledoc false
  alias Probably.{Codec, MisraGries}

  def main(items) do
    :rand.seed(:exsss, {1, 2, 3})

    streams = [
      # Item n comes about 1 / n as often as the first, out of a million.
      skewed: for(_ <- 1..items, do: {"page-#{trunc(1_000_000 ** :rand.uniform())}", 1}),
      "all different": for(n <- 1..items, do: {"page-#{n}", 1}),
      "with amounts":
        for(_ <- 1..items, do: {"page-#{:rand.uniform(50_000)}", :rand.uniform(1_000)})
    ]

    IO.puts("#{items} short strings. OTP #{System.otp_release()}, Elixir #{System.version()}\n")
    IO.puts("stream         size   per add   error, of total   allowed")

    for {name, stream} <- streams, size <- [100, 1_000] do
      empty = MisraGries.new(size)
      sketch = add(stream, empty)
      total = MisraGries.total(sketch)

      IO.puts(
        String.pad_trailing(to_string(name), 15) <>
          String.pad_trailing(to_string(size), 7) <>
          String.pad_trailing("#{round(median(fn -> add(stream, empty) end, 1) / items)} ns", 10) <>
          String.pad_trailing("#{percent(MisraGries.error(sketch) / total)}", 18) <>
          percent(1 / (size + 1))
      )
    end

    sketch = add(streams[:skewed], MisraGries.new())
    encoded = Codec.encode(sketch)
    IO.puts("\nWith the default size, after the skewed stream: #{map_size(sketch.counts)} items")
    once("estimate/2", 1_000, fn -> MisraGries.estimate(sketch, "page-1") end)
    once("top/2", 100, fn -> MisraGries.top(sketch) end)
    once("merge/2", 100, fn -> MisraGries.merge(sketch, sketch) end)
    once("valid?/1", 100, fn -> MisraGries.valid?(sketch) end)
    once("Codec.encode/1", 100, fn -> Codec.encode(sketch) end)
    once("Codec.decode/1", 100, fn -> Codec.decode(encoded) end)
    IO.puts("#{byte_size(encoded)} bytes encoded")
  end

  defp add([{item, amount} | stream], sketch),
    do: add(stream, MisraGries.add(sketch, item, amount))

  defp add([], sketch), do: sketch

  defp percent(share), do: "#{Float.round(100 * share, 4)}%"

  defp once(name, times, fun) do
    micros = median(fun, times) / times / 1_000
    IO.puts(String.pad_trailing(name, 20) <> "#{Float.round(micros, 2)} µs")
  end

  # The median of seven runs, each in a process of its own, of calling it `times` times.
  defp median(fun, times) do
    for _ <- 1..7 do
      Task.await(
        Task.async(fn ->
          start = System.monotonic_time(:nanosecond)
          Enum.each(1..times, fn _ -> fun.() end)
          System.monotonic_time(:nanosecond) - start
        end),
        :infinity
      )
    end
    |> Enum.sort()
    |> Enum.at(3)
  end
end

Bench.MisraGries.main(String.to_integer(System.get_env("ITEMS", "1000000")))
