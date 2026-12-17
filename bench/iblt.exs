# Times `Probably.IBLT` and shows how often it finds all differences. Run with:
#
#     mix run bench/iblt.exs
#
#     ITEMS=100000 mix run bench/iblt.exs

defmodule Bench.IBLT do
  @moduledoc false
  alias Probably.{Codec, IBLT}

  def main(items) do
    ids = Enum.to_list(1..items)
    IO.puts("#{items} integers. OTP #{System.otp_release()}, Elixir #{System.version()}\n")
    IO.puts("differences   per add   difference   merge      encode     decode     encoded")

    for differences <- [10, 100, 1_000] do
      empty = IBLT.new(differences)
      add = round(median(fn -> IBLT.add_all(empty, ids) end, 1) / items)
      left = IBLT.add_all(empty, ids)
      # As many only in the one as only in the other.
      half = div(differences, 2)
      right = IBLT.add_all(empty, Enum.to_list((half + 1)..(items + half)))
      {:ok, {gone, new}} = IBLT.difference(left, right)
      ^differences = length(gone) + length(new)
      encoded = Codec.encode(left)

      IO.puts(
        String.pad_trailing("#{differences}", 14) <>
          String.pad_trailing("#{add} ns", 10) <>
          String.pad_trailing(micros(fn -> IBLT.difference(left, right) end), 13) <>
          String.pad_trailing(micros(fn -> IBLT.merge(left, right) end), 11) <>
          String.pad_trailing(micros(fn -> Codec.encode(left) end), 11) <>
          String.pad_trailing(micros(fn -> Codec.decode(encoded) end), 11) <>
          "#{byte_size(encoded)} bytes"
      )
    end

    shares = [1, 1.1, 1.3, 1.5, 2]
    IO.puts("\nHow often there are too many, for a share of the differences it is made for")
    IO.puts("differences   " <> Enum.map_join(shares, &String.pad_trailing("#{&1}", 9)))

    for differences <- [1, 3, 10, 30, 100, 300, 1_000] do
      runs = if differences < 300, do: 20_000, else: 2_000

      failed =
        for share <- shares do
          count = ceil(share * differences)

          1..runs
          |> Task.async_stream(fn run ->
            items = for n <- 1..count, do: run * 10_000 + n
            IBLT.entries(IBLT.add_all(IBLT.new(differences), items)) == {:error, :too_many}
          end)
          |> Enum.count(&(&1 == {:ok, true}))
        end

      IO.puts(
        String.pad_trailing("#{differences}", 14) <>
          Enum.map_join(failed, &String.pad_trailing("#{Float.round(100 * &1 / runs, 3)}%", 9))
      )
    end
  end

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

Bench.IBLT.main(String.to_integer(System.get_env("ITEMS", "1000000")))
