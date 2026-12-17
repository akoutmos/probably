# Times `Probably.BinaryFuse`, next to `Probably.Bloom` for the same rate, and shows how
# often both wrongly say yes. Run with:
#
#     mix run bench/binary_fuse.exs
#
#     ITEMS=1000,100000 mix run bench/binary_fuse.exs

defmodule Bench.BinaryFuse do
  @moduledoc false
  alias Probably.{BinaryFuse, Bloom, Codec}

  @asked 1_000_000

  def main(counts) do
    IO.puts("Integers. OTP #{System.otp_release()}, Elixir #{System.version()}\n")

    IO.puts(
      "items     filter     per item   member?   encode     decode     bits/item  wrong yes"
    )

    for count <- counts, bits <- [8, 16] do
      items = Enum.to_list(1..count)
      rate = 1 / 2 ** bits
      bloom = Bloom.new(count, rate)

      row(count, "fuse #{bits}", BinaryFuse, fn -> BinaryFuse.new(items, bits) end)
      row(count, "Bloom", Bloom, fn -> Bloom.add_all(bloom, items) end)
    end
  end

  defp row(count, name, module, make) do
    made = median(make, 1) / count
    filter = make.()
    encoded = Codec.encode(filter)
    present = Enum.take(Stream.cycle(1..count), 100_000)
    ask = fn -> Enum.each(present, &module.member?(filter, &1)) end
    wrong = Enum.count((count + 1)..(count + @asked), &module.member?(filter, &1))

    IO.puts(
      String.pad_trailing("#{count}", 10) <>
        String.pad_trailing(name, 11) <>
        String.pad_trailing("#{round(made)} ns", 11) <>
        String.pad_trailing("#{round(median(ask, 1) / 100_000)} ns", 10) <>
        String.pad_trailing(micros(fn -> Codec.encode(filter) end), 11) <>
        String.pad_trailing(micros(fn -> Codec.decode(encoded) end), 11) <>
        String.pad_trailing("#{Float.round(8 * byte_size(encoded) / count, 1)}", 11) <>
        "#{wrong} in #{@asked}"
    )
  end

  defp micros(fun), do: "#{Float.round(median(fun, 5) / 5 / 1_000, 1)} µs"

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

"ITEMS"
|> System.get_env("1000,100000,1000000")
|> String.split(",")
|> Enum.map(&String.to_integer/1)
|> Bench.BinaryFuse.main()
