# Times `Probably.HLL`, hashing included, and shows how far off it is. Run with:
#
#     mix run bench/hll.exs
#
#     ITEMS=100000 mix run bench/hll.exs

defmodule Bench.HLL do
  @moduledoc false
  alias Probably.{Codec, HLL}

  def main(items) do
    added = Enum.map(1..items, &"user-#{&1}")
    others = Enum.map((div(items, 2) + 1)..(items + div(items, 2)), &"user-#{&1}")
    empty = HLL.new()
    full = HLL.add_all(empty, added)
    second = HLL.add_all(empty, others)
    encoded = Codec.encode(full)

    IO.puts("#{items} short strings in a sketch with the defaults: #{inspect(full)}")
    IO.puts("OTP #{System.otp_release()}, Elixir #{System.version()}\n")

    # Raising a register copies all of them, which happens less often as they fill up.
    for count <- [1_000, 10_000, 100_000, items], count <= items do
      first = Enum.take(added, count)
      each("add_all/2, #{count}", count, fn -> HLL.add_all(empty, first) end)
    end

    each("add_all/2, again", items, fn -> HLL.add_all(full, added) end)
    once("estimate/1", fn -> HLL.estimate(full) end)
    once("merge/2", fn -> HLL.merge(full, second) end)
    once("valid?/1", fn -> HLL.valid?(full) end)
    once("Codec.encode/1", fn -> Codec.encode(full) end)
    once("Codec.decode/1", fn -> Codec.decode(encoded) end)

    IO.puts("\n#{byte_size(full.registers)} bytes in memory, #{byte_size(encoded)} encoded\n")
    errors()
  end

  # Over many sets, how far off the estimate typically is.
  defp errors do
    counts = [100, 1_000, 10_000, 100_000]
    IO.puts("Typical error in percent, over 200 sets of each size")
    IO.puts(Enum.join(["precision", "promised" | counts], "\t"))

    for precision <- [10, 12, 14] do
      typical =
        for count <- counts do
          squares =
            1..200
            |> Task.async_stream(fn round -> off(precision, round, count) ** 2 end,
              timeout: :infinity
            )
            |> Enum.map(fn {:ok, square} -> square end)

          percent(:math.sqrt(Enum.sum(squares) / length(squares)))
        end

      promised = percent(1.04 / :math.sqrt(2 ** precision))
      IO.puts(Enum.join([precision, "\t#{promised}" | typical], "\t"))
    end
  end

  defp off(precision, round, count) do
    sketch = HLL.add_all(HLL.new(precision), for(n <- 1..count, do: {round, n}))
    HLL.estimate(sketch) / count - 1
  end

  defp percent(share), do: "#{Float.round(100 * share, 2)}"

  defp each(name, items, fun), do: line(name, "#{round(median(fun, 1) / items)} ns per item")
  defp once(name, fun), do: line(name, "#{Float.round(median(fun, 50) / 50 / 1_000, 1)} µs")
  defp line(name, value), do: IO.puts(String.pad_trailing(name, 20) <> value)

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

Bench.HLL.main(String.to_integer(System.get_env("ITEMS", "1000000")))
