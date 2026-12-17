defmodule Probably.MisraGries do
  @moduledoc """
  Misra-Gries: finds the items that were added most often.

      iex> sketch = Probably.MisraGries.new() |> Probably.MisraGries.add_all(["a", "b", "a"])
      iex> Probably.MisraGries.top(sketch)
      [{"a", 2}, {"b", 1}]

  It keeps a number of items with a counter each, and forgets the rarest ones when
  there are too many. Unlike the other sketches it relies on no hashes and no
  chance, so its whole guarantee is proven, for every input, in
  `test/laws/misra_gries_test.exs`:

    * A count is never too high.
    * It is too low by at most `error/1`, also for items that were forgotten.
    * That is at most a `size + 1`th of the total. With the default size of 100, no
      count is off by more than 1% of everything added.
    * So every item that makes up more than that is in the sketch.

  All of it still holds after merging sketches, in any order and any number of
  times.

  ## Items

  An item is an integer of at most 64 bits, or a binary of at most 65,535 bytes,
  such as a string. Sketches contain the items themselves and not only hashes, and
  only these can be stored safely. Turn others into a string, such as
  `"\#{country}/\#{path}"`.

  ## Choosing a size

  To find every item that makes up more than 1% of the total, use a size of 100,
  and 1,000 for 0.1%. Counts are often much closer than the guarantee:
  `error/1` is the most that they are off by, given what was added. It is 0 until
  there were more than twice as many different items as the size.

  ## Merging counts everything again

  As with `Probably.CountMin`, merging a sketch twice counts its items twice. Make
  sure that a job that is retried does not merge what it already merged.

  ## Representation

  Counters are a map from items to counts. Once there are more than twice `size`,
  the highest count that is not among the `size` highest is taken off all of them,
  and those that reach zero are dropped. Textbooks do so as soon as there are more
  than `size`, which has the same guarantee. Waiting keeps adding fast whatever the
  amounts are, and the error lower.
  """

  alias __MODULE__

  @enforce_keys [:size, :counts, :total, :error]
  defstruct [:size, :counts, :total, :error]

  @typedoc "An integer of at most 64 bits, or a binary of at most 65,535 bytes."
  @type item :: integer() | binary()

  @type t :: %MisraGries{
          size: pos_integer(),
          counts: %{item() => pos_integer()},
          total: non_neg_integer(),
          error: non_neg_integer()
        }

  @max_size 65_535
  @max_bytes 65_535
  # As high as the counters of other sketches go, which is over 72 quadrillion.
  @max_total 2 ** 56 - 1
  @offset 2 ** 63

  defguardp is_size(size) when is_integer(size) and size >= 1 and size <= @max_size

  defguardp is_item(item)
            when (is_integer(item) and item >= -@offset and item < @offset) or
                   (is_binary(item) and byte_size(item) <= @max_bytes)

  @doc """
  An empty sketch.

  Counts are too low by at most a `size + 1`th of the total. The size is at most
  65,535. Only sketches of the same size can be merged.
  """
  @spec new(pos_integer()) :: t()
  def new(size \\ 100) when is_size(size),
    do: %MisraGries{size: size, counts: %{}, total: 0, error: 0}

  @doc """
  Adds an item, `amount` times.

  The amount is a non-negative integer, so it can also be something to sum up,
  such as bytes or cents.

  Raises `ArgumentError` when the item is not a string or a 64-bit integer, and when
  the total gets over `2 ** 56 - 1`.
  """
  @spec add(t(), item(), non_neg_integer()) :: t()
  def add(sketch, item, amount \\ 1)

  def add(%MisraGries{} = sketch, item, 0) when is_item(item), do: sketch

  def add(%MisraGries{size: size, counts: counts, total: total, error: error}, item, amount)
      when is_size(size) and is_item(item) and is_integer(amount) and amount > 0 do
    total = add_up(total, amount)
    {counts, error} = cut_back(count(counts, item, amount), size, error)
    %MisraGries{size: size, counts: counts, total: total, error: error}
  end

  def add(%MisraGries{}, _item, amount) when is_integer(amount) and amount >= 0 do
    raise ArgumentError,
          "expected an item of a Misra-Gries sketch to be an integer of at most 64 bits " <>
            "or a binary of at most 65,535 bytes"
  end

  @doc """
  Adds every item of a list, once for each time it is in there.

  For other enumerables use `Enum.into(stream, sketch)`.
  """
  @spec add_all(t(), [item()]) :: t()
  def add_all(%MisraGries{} = sketch, []), do: sketch
  def add_all(%MisraGries{} = sketch, [item | items]), do: add_all(add(sketch, item, 1), items)

  defp add_up(total, amount) when total + amount <= @max_total, do: total + amount

  defp add_up(_total, _amount),
    do: raise(ArgumentError, "a Misra-Gries sketch counts up to 2 ** 56 - 1 in total")

  defp count(counts, item, amount) do
    case counts do
      %{^item => count} -> %{counts | item => count + amount}
      %{} -> :maps.put(item, amount, counts)
    end
  end

  # Taking `cut` off every counter takes it off more than `size` of them, so the
  # error grows by at most a `size + 1`th of what the counters lose together.
  defp cut_back(counts, size, error) when map_size(counts) <= 2 * size, do: {counts, error}

  defp cut_back(counts, size, error) do
    entries = :maps.to_list(counts)
    cut = nth(:lists.sort(amounts(entries)), map_size(counts) - size - 1)
    {:maps.from_list(lower(entries, cut)), error + cut}
  end

  defp amounts([{_item, count} | entries]), do: [count | amounts(entries)]
  defp amounts([]), do: []

  defp nth([first | _], 0), do: first
  defp nth([_ | rest], index), do: nth(rest, index - 1)

  defp lower([{item, count} | entries], cut) when count > cut,
    do: [{item, count - cut} | lower(entries, cut)]

  defp lower([_ | entries], cut), do: lower(entries, cut)
  defp lower([], _cut), do: []

  @doc """
  How often an item was added, or somewhat less.

  It is never more, and less by at most `error/1`. Items that were never added
  have 0, and so do those that were forgotten.
  """
  @spec estimate(t(), term()) :: non_neg_integer()
  def estimate(%MisraGries{counts: counts}, item) do
    case counts do
      %{^item => count} -> count
      %{} -> 0
    end
  end

  @doc """
  The most that any count is too low by.

  Never more than `total(sketch) / (size + 1)`.
  """
  @spec error(t()) :: non_neg_integer()
  def error(%MisraGries{error: error}), do: error

  @doc "The sum of everything that was added. It is exact."
  @spec total(t()) :: non_neg_integer()
  def total(%MisraGries{total: total}), do: total

  @doc """
  The items with the highest counts, at most `limit` of them, from high to low.

  Items with the same count are in term order. An item that is missing was added at
  most `error/1` times more than the last one in the list.
  """
  @spec top(t(), non_neg_integer()) :: [{item(), pos_integer()}]
  def top(%MisraGries{counts: counts}, limit \\ 10) when is_integer(limit) and limit >= 0,
    do: take(:lists.sort(ranked(:maps.to_list(counts))), limit)

  defp ranked([{item, count} | entries]), do: [{-count, item} | ranked(entries)]
  defp ranked([]), do: []

  defp take([{rank, item} | entries], limit) when limit > 0,
    do: [{item, -rank} | take(entries, limit - 1)]

  defp take(_entries, _limit), do: []

  @doc """
  Merges two sketches of the same size.

  The result has the same guarantee for everything added to either. The order in
  which shards are merged can change the counts a little, but not the guarantee.
  Merging is *not* idempotent: merging the same sketch again counts its items again.

  Raises `ArgumentError` when the sizes differ, and when the total gets over
  `2 ** 56 - 1`.
  """
  @spec merge(t(), t()) :: t()
  def merge(%MisraGries{size: size} = left, %MisraGries{size: size} = right)
      when is_size(size) do
    total = add_up(left.total, right.total)
    counts = count_all(left.counts, :maps.to_list(right.counts))
    {counts, error} = cut_back(counts, size, left.error + right.error)
    %MisraGries{size: size, counts: counts, total: total, error: error}
  end

  def merge(%MisraGries{}, %MisraGries{}) do
    raise ArgumentError, "cannot merge Misra-Gries sketches of different sizes"
  end

  defp count_all(counts, [{item, amount} | entries]),
    do: count_all(count(counts, item, amount), entries)

  defp count_all(counts, []), do: counts

  @doc """
  Whether a term is a well-formed sketch.

  Every function here returns valid sketches when given valid ones, and
  `Probably.Codec.decode/1` never returns an invalid one.
  """
  @spec valid?(term()) :: boolean()
  def valid?(%MisraGries{size: size, counts: counts, total: total, error: error})
      when is_size(size) and is_map(counts) and map_size(counts) <= 2 * size and
             is_integer(total) and total <= @max_total and is_integer(error) and error >= 0 do
    # What was taken off more than `size` counters, and what is left in them.
    case sum(:maps.to_list(counts), (size + 1) * error) do
      :error -> false
      sum -> sum <= total
    end
  end

  def valid?(_), do: false

  defp sum([{item, count} | entries], sum)
       when is_item(item) and is_integer(count) and count >= 1,
       do: sum(entries, sum + count)

  defp sum([], sum), do: sum
  defp sum(_, _sum), do: :error

  # The sketch as bytes, for `Probably.Codec`, which documents them. Entries are
  # sorted, so equal sketches have equal bytes.
  @doc false
  @spec to_bytes(t()) :: binary()
  def to_bytes(%MisraGries{size: size, counts: counts, total: total, error: error}) do
    write(:lists.sort(:maps.to_list(counts)), <<size::16, total::64, error::64>>)
  end

  defp write([{item, count} | entries], bytes) when is_integer(item),
    do: write(entries, <<bytes::binary, 0, item + @offset::64, count::64>>)

  defp write([{item, count} | entries], bytes) when is_binary(item),
    do: write(entries, <<bytes::binary, 1, byte_size(item)::16, item::binary, count::64>>)

  defp write([], bytes), do: bytes

  # The sketch that `to_bytes/1` wrote, or `:error`.
  @doc false
  @spec from_bytes(binary()) :: {:ok, t()} | :error
  def from_bytes(<<size::16, total::64, error::64, entries::binary>>) do
    case read(entries, []) do
      :error -> :error
      counts -> checked(%MisraGries{size: size, counts: counts, total: total, error: error})
    end
  end

  def from_bytes(_), do: :error

  defp checked(sketch), do: if(valid?(sketch), do: {:ok, sketch}, else: :error)

  defp read(<<0, item::64, count::64, rest::binary>>, entries),
    do: read(rest, [{item - @offset, count} | entries])

  defp read(<<1, bytes::16, item::binary-size(bytes), count::64, rest::binary>>, entries),
    do: read(rest, [{item, count} | entries])

  defp read(<<>>, entries), do: :maps.from_list(entries)
  defp read(_, _entries), do: :error

  defimpl Collectable do
    def into(sketch) do
      {sketch,
       fn
         sketch, {:cont, item} -> Probably.MisraGries.add(sketch, item)
         sketch, :done -> sketch
         _sketch, :halt -> :ok
       end}
    end
  end

  defimpl Inspect do
    def inspect(sketch, _opts) do
      "#Probably.MisraGries<size: #{sketch.size}, total: #{sketch.total}, error: #{sketch.error}>"
    end
  end
end
