# Times `Probably.Bloom` itself, hashing included. Run with:
#
#     mix run bench/bloom.exs
#
#     ITEMS=100000 mix run bench/bloom.exs

defmodule Bench.Bloom do
  @moduledoc false
  alias Probably.{Bloom, Codec}

  def main(items) do
    added = Enum.map(1..items, &"user-#{&1}")
    others = Enum.map((items + 1)..(2 * items), &"user-#{&1}")
    empty = Bloom.new(items)
    full = Bloom.add_all(empty, added)
    second = Bloom.add_all(empty, others)
    encoded = Codec.encode(full)

    IO.puts("#{items} short strings at an error rate of 1%: #{inspect(full)}")
    IO.puts("OTP #{System.otp_release()}, Elixir #{System.version()}\n")
    each("add_all/2", items, fn -> Bloom.add_all(empty, added) end)
    each("member?/2, true", items, fn -> count(added, full, 0) end)
    each("member?/2, false", items, fn -> count(others, full, 0) end)
    once("merge/2", fn -> Bloom.merge(full, second) end)
    once("valid?/1", fn -> Bloom.valid?(full) end)
    once("Codec.encode/1", fn -> Codec.encode(full) end)
    once("Codec.decode/1", fn -> Codec.decode(encoded) end)
    once("new/2", fn -> Bloom.new(items) end)

    words = :erts_debug.size(full) * :erlang.system_info(:wordsize)
    IO.puts("\n#{div(words, 1024)} KB in memory, #{div(byte_size(encoded), 1024)} KB encoded")
    IO.puts("#{Float.round(100 * count(others, full, 0) / items, 3)}% false positives")
  end

  defp count([], _filter, n), do: n

  defp count([item | items], filter, n),
    do: count(items, filter, if(Bloom.member?(filter, item), do: n + 1, else: n))

  defp each(name, items, fun), do: line(name, "#{round(median(fun) / items)} ns per item")
  defp once(name, fun), do: line(name, "#{Float.round(median(fun) / 1_000_000, 2)} ms")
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

Bench.Bloom.main(String.to_integer(System.get_env("ITEMS", "1000000")))
