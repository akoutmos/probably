defmodule Probably.Reservoir do
  @moduledoc """
  Reservoir sampling: keeps a fair random sample of everything that was added.

      iex> reservoir = Probably.Reservoir.new(3) |> Probably.Reservoir.add_all(["a", "b"])
      iex> reservoir |> Probably.Reservoir.sample() |> Enum.sort()
      ["a", "b"]

      iex> reservoir = Probably.Reservoir.new(3) |> Probably.Reservoir.add_all(Enum.to_list(1..1_000))
      iex> reservoir |> Probably.Reservoir.sample() |> length()
      3

  However many items there are, each has the same chance to be in the sample. That
  makes it a small version of the whole: if 12% of the sample came from France, then
  so did about 12% of everything. How far off that is depends on the size of the
  sample, and not on that of the stream:

  | Size | Highest typical error of a share | A million items take |
  |---|---|---|
  | 100 | 5 points | 0.04 s |
  | 1,000 (default) | 1.6 points | 0.09 s |
  | 10,000 | 0.5 points | 3.3 s |

  An item that makes it into the sample takes time in proportion to the size, so
  the largest samples are much slower to fill. Times are from an Apple M5 Pro.

  ## How it works, and what is proven

  Every item draws a random number, and the items with the lowest ones are kept.
  `test/laws/reservoir_test.exs` proves that for every input: whatever the numbers
  are, the sample is *exactly* the items with the lowest, in any order of adding
  and after any merges. As every item is as likely as any other to draw a low
  number, the sample is fair. That last step relies on `:rand`, and is tested.

  ## Items

  An item is an integer of at most 64 bits, or a binary of at most 65,535 bytes,
  such as a string. The sample has the items themselves, and only these can be
  stored safely. Sample the ids of larger things, or turn them into a string.

  ## Merging

  The merged sample is as fair as one of all the items together, also when one
  sketch saw a million items and the other ten. Merging the same sketch again does
  not harm the sample, as it has the same numbers. Only `total/1` then counts its
  items twice.
  """

  import Bitwise
  import Probably.Item, only: [is_item: 1]

  alias __MODULE__
  alias Probably.Item

  @enforce_keys [:size, :total, :count, :entries]
  defstruct [:size, :total, :count, :entries]

  @typedoc "An integer of at most 64 bits, or a binary of at most 65,535 bytes."
  @type item :: integer() | binary()

  # Entries are items with the number they drew, from the highest number to the
  # lowest. The first is the one to beat once there are `size` of them, so most
  # items of a long stream take no more than a comparison.
  @typedoc """
  A sample of at most `size` items, and how many were added. `size` can be read from it.
  The rest is internal and can change in any release.
  """
  @type t :: %Reservoir{
          size: pos_integer(),
          total: non_neg_integer(),
          count: non_neg_integer(),
          entries: [{non_neg_integer(), item()}]
        }

  @max_size 10_000
  # As high as the counters of other sketches go, which is over 72 quadrillion.
  @max_total bsl(1, 56) - 1
  # What `:rand` gives in one go.
  @random_range bsl(1, 58)

  defguardp is_size(size) when is_integer(size) and size >= 1 and size <= @max_size

  defguardp is_random(random)
            when is_integer(random) and random >= 0 and random < @random_range

  @doc """
  An empty sketch, for a sample of at most `size` items.

  The size is at most 10,000. Only sketches of the same size can be merged.
  """
  @spec new(pos_integer()) :: t()
  def new(size \\ 1_000) when is_size(size),
    do: %Reservoir{size: size, total: 0, count: 0, entries: []}

  @doc """
  Adds an item, which may or may not end up in the sample.

  The random number comes from `:rand`, so a sample can be repeated by calling
  `:rand.seed/2` first. Do not seed shards that will be merged the same way, or their
  items draw the same numbers and the merged sample is not fair.

  Raises `ArgumentError` when the item is not a 64-bit integer or a binary of at most
  65,535 bytes.
  """
  @spec add(t(), item()) :: t()
  def add(%Reservoir{} = sketch, item),
    do: add_random(sketch, item, :rand.uniform(@random_range) - 1)

  @doc """
  Adds every item of a list.

  For other enumerables use `Enum.into(stream, sketch)`.
  """
  @spec add_all(t(), [item()]) :: t()
  def add_all(%Reservoir{} = sketch, []), do: sketch
  def add_all(%Reservoir{} = sketch, [item | items]), do: add_all(add(sketch, item), items)

  @doc """
  Adds an item with a random number of your own, an integer in `0..2**58 - 1`.

  The items with the lowest numbers are kept. An item with the same number as before
  is the same entry, and only counts for `total/1`.

  That makes it possible to sample *distinct* items, where one that is added a
  thousand times is as likely to be kept as one that is added once. Use the hash of
  the item as its number:

      iex> add = fn item, sketch ->
      ...>   Probably.Reservoir.add_random(sketch, item, Probably.Hash.hash(item))
      ...> end
      iex> sketch = Enum.reduce(["ann", "bob", "ann", "ann"], Probably.Reservoir.new(3), add)
      iex> sketch |> Probably.Reservoir.sample() |> Enum.sort()
      ["ann", "bob"]
  """
  @spec add_random(t(), item(), non_neg_integer()) :: t()
  def add_random(
        %Reservoir{size: size, total: total, count: count, entries: entries},
        item,
        random
      )
      when is_size(size) and is_item(item) and is_random(random) do
    total = add_up(total, 1)

    case entries do
      [highest | _] when count == size and {random, item} >= highest ->
        %Reservoir{size: size, total: total, count: count, entries: entries}

      _ ->
        made(size, total, join(entries, [{random, item}]))
    end
  end

  def add_random(%Reservoir{}, _item, random) when is_random(random) do
    raise ArgumentError,
          "expected an item of a reservoir to be an integer of at most 64 bits " <>
            "or a binary of at most 65,535 bytes"
  end

  defp add_up(left, right), do: min(left + right, @max_total)

  defp made(size, total, entries) do
    entries = lowest(entries, length(entries) - size)
    %Reservoir{size: size, total: total, count: length(entries), entries: entries}
  end

  # All entries of both, without the same one twice.
  defp join([left | lefts], [right | _] = rights) when left > right,
    do: [left | join(lefts, rights)]

  defp join([entry | lefts], [entry | rights]), do: [entry | join(lefts, rights)]
  defp join([_ | _] = lefts, [right | rights]), do: [right | join(lefts, rights)]
  defp join(lefts, []), do: lefts
  defp join([], rights), do: rights

  defp lowest([_ | entries], excess) when excess > 0, do: lowest(entries, excess - 1)
  defp lowest(entries, _excess), do: entries

  @doc """
  The sample: every item that was added, or `size` of them when there were more.

  It is in random order, so the first ten are a fair sample too. An item that was
  added more than once can be in there more than once.
  """
  @spec sample(t()) :: [item()]
  def sample(%Reservoir{entries: entries}), do: items(entries, [])

  defp items([{_random, item} | entries], items), do: items(entries, [item | items])
  defp items([], items), do: items

  @doc """
  How many items were added, in total.

  It is exact, and stops at `2 ** 56 - 1`. To estimate how many items of everything
  have a property, multiply it by the share of the sample that does.
  """
  @spec total(t()) :: non_neg_integer()
  def total(%Reservoir{total: total}), do: total

  @doc """
  Merges two sketches of the same size.

  The result is the sketch of everything added to either. Merging is commutative
  and associative, so shards can be merged in any order.

  Raises `ArgumentError` when the sizes differ.
  """
  @spec merge(t(), t()) :: t()
  def merge(
        %Reservoir{size: size, total: left_total, entries: left},
        %Reservoir{size: size, total: right_total, entries: right}
      )
      when is_size(size),
      do: made(size, add_up(left_total, right_total), join(left, right))

  def merge(%Reservoir{}, %Reservoir{}) do
    raise ArgumentError, "cannot merge reservoirs of different sizes"
  end

  @doc """
  Whether a term is a well-formed sketch.

  Every function here returns valid sketches when given valid ones, and
  `Probably.Codec.decode/1` never returns an invalid one.
  """
  @spec valid?(term()) :: boolean()
  def valid?(%Reservoir{size: size, total: total, count: count, entries: entries})
      when is_size(size) and is_integer(total) and total <= @max_total and is_integer(count) and
             count <= size and count <= total,
      do: descending?(entries, count)

  def valid?(_), do: false

  # Whether there are `count` entries, each lower than the one before.
  defp descending?([{random, item} = entry | entries], count)
       when count > 0 and is_random(random) and is_item(item),
       do: below?(entries, entry) and descending?(entries, count - 1)

  defp descending?([], 0), do: true
  defp descending?(_, _count), do: false

  defp below?([next | _], entry), do: next < entry
  defp below?(_, _entry), do: true

  # The sketch as bytes, for `Probably.Codec`, which documents them.
  @doc false
  @spec to_bytes(t()) :: binary()
  def to_bytes(%Reservoir{size: size, total: total, entries: entries}),
    do: Item.write(numbered(entries), <<size::16, total::64>>)

  defp numbered([{random, item} | entries]), do: [{item, random} | numbered(entries)]
  defp numbered([]), do: []

  # The sketch that `to_bytes/1` wrote, or `:error`.
  @doc false
  @spec from_bytes(binary()) :: {:ok, t()} | :error
  def from_bytes(<<size::16, total::64, entries::binary>>) do
    case Item.read(entries, []) do
      :error -> :error
      entries -> checked(size, total, drawn(entries, []))
    end
  end

  def from_bytes(_), do: :error

  # `Item.read/2` returns them in reverse, and so does this.
  defp drawn([{item, random} | entries], drawn), do: drawn(entries, [{random, item} | drawn])
  defp drawn([], drawn), do: drawn

  defp checked(size, total, entries) do
    sketch = %Reservoir{size: size, total: total, count: length(entries), entries: entries}
    if valid?(sketch), do: {:ok, sketch}, else: :error
  end

  defimpl Collectable do
    def into(sketch) do
      {sketch,
       fn
         sketch, {:cont, item} -> Probably.Reservoir.add(sketch, item)
         sketch, :done -> sketch
         _sketch, :halt -> :ok
       end}
    end
  end

  defimpl Inspect do
    def inspect(sketch, _opts),
      do: "#Probably.Reservoir<size: #{sketch.size}, total: #{sketch.total}>"
  end
end
