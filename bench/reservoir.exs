# Times `Probably.Reservoir` and shows how far off shares estimated from it are. Run with:
#
#     mix run bench/reservoir.exs
#
#     ITEMS=100000 mix run bench/reservoir.exs

defmodule Bench.Reservoir do
  @moduledoc false
  alias Probably.{Codec, Reservoir}

  def main(items) do
    :rand.seed(:exsss, {1, 2, 3})
    stream = for n <- 1..items, do: "visit-#{n}"
    IO.puts("#{items} short strings. OTP #{System.otp_release()}, Elixir #{System.version()}\n")
    IO.puts("size    per add   merge      encode     decode     encoded")

    for size <- [100, 1_000, 10_000] do
      empty = Reservoir.new(size)
      add = round(median(fn -> Reservoir.add_all(empty, stream) end, 1) / items)
      left = Reservoir.add_all(empty, stream)
      right = Reservoir.add_all(empty, stream)
      encoded = Codec.encode(left)

      IO.puts(
        String.pad_trailing("#{size}", 8) <>
          String.pad_trailing("#{add} ns", 10) <>
          String.pad_trailing(micros(fn -> Reservoir.merge(left, right) end), 11) <>
          String.pad_trailing(micros(fn -> Codec.encode(left) end), 11) <>
          String.pad_trailing(micros(fn -> Codec.decode(encoded) end), 11) <>
          "#{byte_size(encoded)} bytes"
      )
    end

    IO.puts("\nTypical error of a share, in points, over 300 samples of 100,000 items")
    IO.puts("size    share   measured   expected")
    stream = Enum.to_list(1..100_000)

    for size <- [100, 1_000, 10_000], share <- [0.5, 0.12] do
      limit = round(share * 100_000)

      squares =
        1..300
        |> Task.async_stream(
          fn _ ->
            sample = Reservoir.sample(Reservoir.add_all(Reservoir.new(size), stream))
            (Enum.count(sample, &(&1 <= limit)) / size - share) ** 2
          end,
          timeout: :infinity
        )
        |> Enum.reduce(0, fn {:ok, square}, sum -> sum + square end)

      IO.puts(
        String.pad_trailing("#{size}", 8) <>
          String.pad_trailing("#{share}", 8) <>
          String.pad_trailing(points(:math.sqrt(squares / 300)), 11) <>
          points(:math.sqrt(share * (1 - share) / size))
      )
    end
  end

  defp points(error), do: "#{Float.round(100 * error, 2)}"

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

Bench.Reservoir.main(String.to_integer(System.get_env("ITEMS", "1000000")))
