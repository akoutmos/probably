# Times `Probably.MinHash`, hashing included, and shows how far off it is. Run with:
#
#     mix run bench/min_hash.exs
#
#     ITEMS=100000 mix run bench/min_hash.exs

defmodule Bench.MinHash do
  @moduledoc false
  alias Probably.{Codec, MinHash}

  def main(items) do
    added = Enum.map(1..items, &"user-#{&1}")
    others = Enum.map((div(items, 2) + 1)..(items + div(items, 2)), &"user-#{&1}")
    empty = MinHash.new()
    full = MinHash.add_all(empty, added)
    second = MinHash.add_all(empty, others)
    encoded = Codec.encode(full)

    IO.puts("#{items} short strings in a sketch with the defaults: #{inspect(full)}")
    IO.puts("OTP #{System.otp_release()}, Elixir #{System.version()}\n")
    each("add_all/2", items, fn -> MinHash.add_all(empty, added) end)
    once("similarity/2", fn -> MinHash.similarity(full, second) end)
    once("merge/2", fn -> MinHash.merge(full, second) end)
    once("valid?/1", fn -> MinHash.valid?(full) end)
    once("Codec.encode/1", fn -> Codec.encode(full) end)
    once("Codec.decode/1", fn -> Codec.decode(encoded) end)

    words = :erts_debug.size(full) * :erlang.system_info(:wordsize)
    IO.puts("\n#{words} bytes in memory, #{byte_size(encoded)} bytes encoded\n")
    errors()
  end

  # Over many pairs of sets, how far off the similarity typically is, in points.
  defp errors do
    IO.puts("Typical error in points, for pairs of sets of 10,000 items")
    IO.puts("slots   promised  1% similar  33% similar  82% similar")

    for slots <- [256, 1_024, 4_096] do
      typical =
        for common <- [200, 5_000, 9_000] do
          expected = common / (20_000 - common)

          squares =
            1..200
            |> Task.async_stream(fn round ->
              (similarity(slots, round, common) - expected) ** 2
            end)
            |> Enum.map(fn {:ok, square} -> square end)

          points(:math.sqrt(Enum.sum(squares) / length(squares)))
        end

      IO.puts(Enum.join([slots, points(0.5 / :math.sqrt(slots)) | typical], "\t"))
    end
  end

  defp similarity(slots, round, common) do
    empty = MinHash.new(slots)
    left = MinHash.add_all(empty, for(n <- 1..10_000, do: {round, n}))
    right = MinHash.add_all(empty, for(n <- (10_001 - common)..(20_000 - common), do: {round, n}))
    MinHash.similarity(left, right)
  end

  defp points(share), do: "#{Float.round(100 * share, 2)}"

  defp each(name, items, fun), do: line(name, "#{round(median(fun, 1) / items)} ns per item")
  defp once(name, fun), do: line(name, "#{Float.round(median(fun, 200) / 200 / 1_000, 1)} µs")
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

Bench.MinHash.main(String.to_integer(System.get_env("ITEMS", "1000000")))
