# Times `Probably.KLL` and shows how far off its ranks are. Run with:
#
#     mix run bench/kll.exs
#
#     ITEMS=100000 mix run bench/kll.exs

defmodule Bench.KLL do
  @moduledoc false
  alias Probably.{Codec, KLL}

  def main(items) do
    :rand.seed(:exsss, {1, 2, 3})
    stream = for _ <- 1..items, do: :rand.uniform(1_000_000_000)
    IO.puts("#{items} random integers. OTP #{System.otp_release()}, Elixir #{System.version()}\n")
    IO.puts("size   per add   quantile   merge      encode     decode     encoded")

    for size <- [100, 200, 800] do
      empty = KLL.new(size)
      add = round(median(fn -> KLL.add_all(empty, stream) end, 1) / items)
      sketch = KLL.add_all(empty, stream)
      encoded = Codec.encode(sketch)

      IO.puts(
        String.pad_trailing("#{size}", 7) <>
          String.pad_trailing("#{add} ns", 10) <>
          String.pad_trailing(micros(fn -> KLL.quantile(sketch, 0.99) end), 11) <>
          String.pad_trailing(micros(fn -> KLL.merge(sketch, sketch) end), 11) <>
          String.pad_trailing(micros(fn -> Codec.encode(sketch) end), 11) <>
          String.pad_trailing(micros(fn -> Codec.decode(encoded) end), 11) <>
          "#{byte_size(encoded)} bytes"
      )
    end

    runs = 40
    IO.puts("\nErrors at 99 percentiles, over #{runs} runs, as a share of all items")
    IO.puts("order      size   items     typical   highest of 99   limit")

    for order <- [:random, :sorted], size <- [100, 200, 400, 800], count <- [10_000, items] do
      results =
        1..runs
        |> Task.async_stream(fn run -> errors(order, size, count, run) end, timeout: :infinity)
        |> Enum.map(fn {:ok, result} -> result end)

      mean = fn at -> Enum.sum(Enum.map(results, &elem(&1, at))) / runs end

      IO.puts(
        String.pad_trailing("#{order}", 11) <>
          String.pad_trailing("#{size}", 7) <>
          String.pad_trailing("#{count}", 10) <>
          String.pad_trailing(percent(:math.sqrt(mean.(0))), 10) <>
          String.pad_trailing(percent(mean.(1)), 16) <>
          percent(mean.(2))
      )
    end
  end

  defp errors(order, size, count, run) do
    :rand.seed(:exsss, {run, count, size})
    # Other numbers for each run, as the same ones in order would always give the same.
    items = for n <- 1..count, do: n * 1_000 + run
    items = if order == :random, do: Enum.shuffle(items), else: items
    sketch = KLL.add_all(KLL.new(size), items)

    off =
      for percent <- 1..99 do
        rank = div(percent * count, 100)
        abs(KLL.at_most(sketch, rank * 1_000 + run) - rank) / count
      end

    {Enum.sum(Enum.map(off, &(&1 * &1))) / 99, Enum.max(off), KLL.error(sketch) / count}
  end

  defp percent(share), do: "#{Float.round(100 * share, 2)}%"
  defp micros(fun), do: "#{Float.round(median(fun, 50) / 50 / 1_000, 1)} µs"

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

Bench.KLL.main(String.to_integer(System.get_env("ITEMS", "1000000")))
