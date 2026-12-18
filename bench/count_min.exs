# Times `Probably.CountMin`, hashing included, and shows how far off it is. Run with:
#
#     mix run bench/count_min.exs
#
#     ITEMS=100000 mix run bench/count_min.exs

defmodule Bench.CountMin do
  @moduledoc false
  alias Probably.{Codec, CountMin}

  def main(items) do
    added = Enum.map(1..items, &"user-#{&1}")
    empty = CountMin.new()
    full = CountMin.add_all(empty, added)
    encoded = Codec.encode(full)

    IO.puts("#{items} short strings in a sketch with the defaults: #{inspect(full)}")
    IO.puts("OTP #{System.otp_release()}, Elixir #{System.version()}\n")
    each("add_all/2", items, fn -> CountMin.add_all(empty, added) end)
    each("estimate/2", items, fn -> estimate_all(added, full) end)
    once("merge/2", fn -> CountMin.merge(full, full) end)
    once("valid?/1", fn -> CountMin.valid?(full) end)
    once("Codec.encode/1", fn -> Codec.encode(full) end)
    once("Codec.decode/1", fn -> Codec.decode(encoded) end)
    once("new/2", fn -> CountMin.new() end)

    words = :erts_debug.size(full) * :erlang.system_info(:wordsize)
    IO.puts("\n#{div(words, 1024)} KB in memory, #{div(byte_size(encoded), 1024)} KB encoded\n")
    errors()
  end

  # Item n is added 1,000,000 / n times, so the first few make up most of the total.
  defp errors do
    amounts = for n <- 1..100_000, do: {"user-#{n}", div(1_000_000, n)}
    total = amounts |> Enum.map(&elem(&1, 1)) |> Enum.sum()
    IO.puts("100,000 items, where item n is added 1,000,000 / n times, #{total} in total")

    for {error, confidence} <- [{0.01, 0.99}, {0.001, 0.99}, {0.0001, 0.99}] do
      sketch =
        Enum.reduce(amounts, CountMin.new(error, confidence), fn {item, n}, sketch ->
          CountMin.add(sketch, item, n)
        end)

      off = Enum.sort(for {item, n} <- amounts, do: CountMin.estimate(sketch, item) - n)
      beyond = Enum.count(off, &(&1 > error * total)) / length(off)

      IO.puts(
        "error #{error}: allowed #{round(error * total)}, half of all estimates are at most " <>
          "#{Enum.at(off, 50_000)} too high, 99% at most #{Enum.at(off, 99_000)}, " <>
          "#{Float.round(100 * beyond, 3)}% are over what is allowed"
      )
    end
  end

  defp estimate_all([], _sketch), do: :ok

  defp estimate_all([item | items], sketch) do
    CountMin.estimate(sketch, item)
    estimate_all(items, sketch)
  end

  defp each(name, items, fun), do: line(name, "#{round(median(fun) / items)} ns per item")
  defp once(name, fun), do: line(name, "#{Float.round(median(fun) / 1_000_000, 3)} ms")
  defp line(name, value), do: IO.puts(String.pad_trailing(name, 20) <> value)

  # The median of seven runs, each in a process of its own.
  defp median(fun) do
    for _ <- 1..7 do
      Task.await(
        Task.async(fn ->
          start = System.monotonic_time(:nanosecond)
          fun.()
          System.monotonic_time(:nanosecond) - start
        end),
        :infinity
      )
    end
    |> Enum.sort()
    |> Enum.at(3)
  end
end

Bench.CountMin.main(String.to_integer(System.get_env("ITEMS", "1000000")))
