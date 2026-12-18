defmodule Probably.KLL do
  @moduledoc """
  KLL: estimates medians, percentiles and other quantiles.

      iex> sketch = Probably.KLL.new() |> Probably.KLL.add_all([120, 80, 95, 310, 88])
      iex> Probably.KLL.quantile(sketch, 0.5)
      95
      iex> Probably.KLL.at_most(sketch, 100)
      3

  The median of five response times is 95 ms, and three of them took at most 100 ms.
  While there are few items, as here, every answer is exact. After that, the sketch
  keeps some of them, and each stands for more and more others.

  ## How far off it is

  Errors are in ranks, not in values: instead of the 99th percentile you may get
  the 98.8th. With the default size, that is typically off by 0.3 points. How far
  apart the values at those ranks are depends on your data.

  `error/1` gives a hard limit, as a number of items. That no rank from `at_most/2`
  is ever off by more is proven for every input in `test/laws/kll_test.exs`, through
  any adding and merging, and that the total is exact. For a sketch made from one
  list it is also proven that quantiles are that close, that every quantile is an
  item that was added, and that the lowest and the highest are exact. How much closer
  the estimates typically are is *not* proven. It relies on chance and is covered by
  statistical tests. Which half of a level moves up depends on a hash of the items, so
  someone who chooses all of them can make the typical error larger, though never
  more than `error/1`.

  | Size | Typical error | Limit at a million items | Encoded |
  |---|---|---|---|
  | 64 (smallest) | 0.8% | 18% | 2.9 KB |
  | 100 | 0.5% | 11% | 4 KB |
  | 200 (default) | 0.3% | 5% | 8 KB |
  | 400 | 0.13% | 2% | 16 KB |
  | 800 | 0.07% | 1% | 29 KB |

  ## Items

  An item is a float, or an integer of at most 64 bits. They can be mixed, and
  compare as `<` does. Quantiles are items that were added, so they are integers when
  all of those are.

  ## Merging counts everything again

  As with `Probably.CountMin`, merging a sketch twice counts its items twice. Make
  sure that a job that is retried does not merge what it already merged.

  ## Representation

  Items are in levels. One in the first level counts once, one in the second twice,
  and so on. When there is no room left, the lowest level with enough items is
  compacted: its items are sorted, and either the first or the second of every two
  moves up, to count for both. That is off by at most one of the items, whatever rank
  you ask for, and adding up those mistakes gives `error/1`.

  Which of the two moves is decided by a hash of the items, so the same items in the
  same order always give the same sketch. Upper levels, where a mistake counts for
  more, have more room. With the textbook, the lower ones shrink to a few items. Here
  they keep at least a quarter of the size, which lowers the limit on the error.
  """

  import Bitwise

  alias __MODULE__

  @enforce_keys [:size, :total, :lowest, :highest, :over, :under, :room, :levels]
  defstruct [:size, :total, :lowest, :highest, :over, :under, :room, :levels]

  @typedoc "A float, or an integer of at most 64 bits."
  @type item :: number()

  # Estimates are too high by at most `over`, and too low by at most `under`. The
  # `room` is how many items can be added before a level must be compacted, plus one.
  @typedoc """
  A sketch of `size`, which keeps a few times as many items. `size` can be read from it.
  The rest is internal and can change in any release.
  """
  @type t :: %KLL{
          size: pos_integer(),
          total: non_neg_integer(),
          lowest: item() | nil,
          highest: item() | nil,
          over: non_neg_integer(),
          under: non_neg_integer(),
          room: pos_integer(),
          levels: [[item()], ...]
        }

  @min_size 64
  @max_size 65_535
  # As high as the counters of other sketches go, which is over 72 quadrillion.
  @max_total bsl(1, 56) - 1
  @offset bsl(1, 63)

  defguardp is_count(number) when is_integer(number) and number >= 0

  defguardp is_total(total) when is_integer(total) and total > 0 and total <= @max_total

  defguardp is_size(size) when is_integer(size) and size >= @min_size and size <= @max_size

  defguardp is_item(item)
            when is_float(item) or (is_integer(item) and item >= -@offset and item < @offset)

  defguardp is_share(share) when is_number(share) and share >= 0 and share <= 1

  @doc """
  An empty sketch.

  The size is from 64 to 65,535, and the error halves when it doubles. A sketch keeps
  a few times as many items. Only sketches of the same size can be merged. Below 64,
  the limit that `error/1` gives could be more than the total.
  """
  @spec new(pos_integer()) :: t()
  def new(size \\ 200) when is_size(size) do
    %KLL{
      size: size,
      total: 0,
      lowest: nil,
      highest: nil,
      over: 0,
      under: 0,
      room: size,
      levels: [[]]
    }
  end

  @doc """
  Adds one item.

  Raises `ArgumentError` when the item is not a float or a 64-bit integer, and when
  the total gets over `2 ** 56 - 1`.
  """
  @spec add(t(), item()) :: t()
  def add(
        %KLL{
          size: size,
          total: total,
          lowest: lowest,
          highest: highest,
          over: over,
          under: under,
          room: room,
          levels: [level | levels]
        },
        item
      )
      when is_size(size) and is_item(item) do
    total = add_up(total, 1)
    lowest = lower(lowest, item)
    highest = higher(highest, item)
    levels = [[item | level] | levels]

    if room > 1 do
      %KLL{
        size: size,
        total: total,
        lowest: lowest,
        highest: highest,
        over: over,
        under: under,
        room: room - 1,
        levels: levels
      }
    else
      fit(size, total, lowest, highest, over, under, levels)
    end
  end

  def add(%KLL{}, _item) do
    raise ArgumentError,
          "expected an item of a KLL sketch to be a float or an integer of at most 64 bits"
  end

  @doc """
  Adds every item of a list.

  For other enumerables use `Enum.into(stream, sketch)`.
  """
  @spec add_all(t(), [item()]) :: t()
  def add_all(%KLL{} = sketch, []), do: sketch
  def add_all(%KLL{} = sketch, [item | items]), do: add_all(add(sketch, item), items)

  defp add_up(total, amount) when total + amount <= @max_total, do: total + amount

  defp add_up(_total, _amount),
    do: raise(ArgumentError, "a KLL sketch counts up to 2 ** 56 - 1 in total")

  defp lower(nil, item), do: item
  defp lower(lowest, nil), do: lowest
  defp lower(lowest, item) when item < lowest, do: item
  defp lower(lowest, _item), do: lowest

  defp higher(nil, item), do: item
  defp higher(highest, nil), do: highest
  defp higher(highest, item) when item > highest, do: item
  defp higher(highest, _item), do: highest

  # The sketch with these levels, after compacting them until there is room.
  defp fit(size, total, lowest, highest, over, under, levels) do
    capacities = capacities(size, levels)

    case sum(capacities) - held(levels) do
      room when room > 0 ->
        %KLL{
          size: size,
          total: total,
          lowest: lowest,
          highest: highest,
          over: over,
          under: under,
          room: room,
          levels: levels
        }

      _ ->
        case compact(levels, capacities, 1, total) do
          {levels, 0, weight} ->
            fit(size, total, lowest, highest, over + weight, under, levels)

          {levels, 1, weight} ->
            fit(size, total, lowest, highest, over, under + weight, levels)
        end
    end
  end

  # How many items each level is meant for. The last one has the whole size, and
  # each one before it two thirds of the next, but no less than `least/1`.
  defp capacities(size, levels), do: shrink(levels, size, least(size), [])

  defp shrink([_level | levels], capacity, least, capacities) do
    shrink(levels, max(div(2 * capacity, 3), least), least, [capacity | capacities])
  end

  defp shrink([], _capacity, _least, capacities), do: capacities

  # A quarter of the size, as an even number.
  defp least(size), do: 2 * div(size, 8)

  defp sum([number | numbers]), do: number + sum(numbers)
  defp sum([]), do: 0

  defp held([level | levels]), do: length(level) + held(levels)
  defp held([]), do: 0

  # Compacts the first level that has as many items as it is meant for. When no more
  # fit, there is one. Returns whether ranks got too high (0) or too low (1), and by
  # how much.
  defp compact([level | levels], [capacity | capacities], weight, total) do
    if length(level) < capacity do
      {levels, side, off} = compact(levels, capacities, 2 * weight, total)
      {[level | levels], side, off}
    else
      {left, pairs} = even(:lists.sort(level), rem(length(level), 2))
      side = :erlang.phash2({total, weight, pairs}, 2)
      {[left | above(halve(pairs, side), levels)], side, weight}
    end
  end

  defp even([item | items], 1), do: {[item], items}
  defp even(items, 0), do: {[], items}

  defp halve([first, _second | items], 0), do: [first | halve(items, 0)]
  defp halve([_first, second | items], 1), do: [second | halve(items, 1)]
  defp halve([], _side), do: []

  defp above(items, [level | levels]), do: [items ++ level | levels]
  defp above(items, []), do: [items]

  @doc """
  The item at a share of all items in order, from 0 to 1, or an item close to it.

  So 0.5 gives the median, 0.99 the 99th percentile, 0 the lowest and 1 the highest.
  It is always an item that was added, and `nil` when there are none. Use
  `quantiles/2` for more than one at a time, which is faster.

      iex> sketch = Probably.KLL.add_all(Probably.KLL.new(), Enum.to_list(1..100))
      iex> Probably.KLL.quantile(sketch, 0.9)
      90
  """
  @spec quantile(t(), number()) :: item() | nil
  def quantile(%KLL{} = sketch, share), do: at(sketch, in_order(sketch), share)

  @doc """
  The quantiles at a list of shares.

      iex> sketch = Probably.KLL.add_all(Probably.KLL.new(), Enum.to_list(1..100))
      iex> Probably.KLL.quantiles(sketch, [0, 0.5, 0.95, 1])
      [1, 50, 95, 100]
  """
  @spec quantiles(t(), [number()]) :: [item() | nil]
  def quantiles(%KLL{} = sketch, shares) when is_list(shares) do
    items = in_order(sketch)
    for share <- shares, do: at(sketch, items, share)
  end

  # Items with how often each counts, from low to high.
  defp in_order(%KLL{levels: levels}), do: :lists.sort(weighted(levels, 1))

  defp weighted([level | levels], weight), do: weigh(level, weight, weighted(levels, 2 * weight))
  defp weighted([], _weight), do: []

  defp weigh([item | items], weight, rest), do: [{item, weight} | weigh(items, weight, rest)]
  defp weigh([], _weight, rest), do: rest

  defp at(%KLL{total: 0}, _items, share) when is_share(share), do: nil

  defp at(%KLL{highest: highest}, _items, share) when is_number(share) and share == 1, do: highest

  defp at(%KLL{total: total, lowest: lowest, highest: highest}, items, share)
       when is_share(share) do
    case ceil(share * total) do
      rank when rank <= 1 -> lowest
      rank when rank >= total -> highest
      rank -> walk(items, rank)
    end
  end

  defp walk([{_item, weight} | items], rank) when rank > weight, do: walk(items, rank - weight)
  defp walk([{item, _weight} | _items], _rank), do: item

  @doc """
  Estimates how many items were at most `value`.

  It is off by at most `error/1`. Divide it by `total/1` to get a share, such as that
  of the requests that took at most 200 ms.
  """
  @spec at_most(t(), number()) :: non_neg_integer()
  def at_most(%KLL{levels: levels}, value) when is_number(value), do: count(levels, value, 1)

  defp count([level | levels], value, weight),
    do: weight * below(level, value) + count(levels, value, 2 * weight)

  defp count([], _value, _weight), do: 0

  defp below([item | items], value) when item <= value, do: 1 + below(items, value)
  defp below([_item | items], value), do: below(items, value)
  defp below([], _value), do: 0

  @doc """
  The most that any rank is off by, as a number of items.

  Divide it by `total/1` to get a share. It is 0 while every item is still there, and
  a limit: estimates are typically many times closer.
  """
  @spec error(t()) :: non_neg_integer()
  def error(%KLL{over: over, under: under}), do: max(over, under)

  @doc "How many items were added, in total. It is exact."
  @spec total(t()) :: non_neg_integer()
  def total(%KLL{total: total}), do: total

  @doc """
  Merges two sketches of the same size.

  The result has the same guarantee for everything added to either. The order in
  which shards are merged can change the estimates a little, but not the guarantee.
  Merging is *not* idempotent: merging the same sketch again counts its items again.

  Raises `ArgumentError` when the sizes differ, and when the total gets over
  `2 ** 56 - 1`.
  """
  @spec merge(t(), t()) :: t()
  def merge(
        %KLL{
          size: size,
          total: left_total,
          lowest: left_lowest,
          highest: left_highest,
          over: left_over,
          under: left_under,
          levels: left
        },
        %KLL{
          size: size,
          total: right_total,
          lowest: right_lowest,
          highest: right_highest,
          over: right_over,
          under: right_under,
          levels: right
        }
      )
      when is_size(size) do
    fit(
      size,
      add_up(left_total, right_total),
      lower(left_lowest, right_lowest),
      higher(left_highest, right_highest),
      left_over + right_over,
      left_under + right_under,
      join(left, right)
    )
  end

  def merge(%KLL{}, %KLL{}) do
    raise ArgumentError, "cannot merge KLL sketches of different sizes"
  end

  defp join([left | lefts], [right | rights]), do: [left ++ right | join(lefts, rights)]
  defp join(lefts, []), do: lefts
  defp join([], rights), do: rights

  @doc """
  Whether a term is a well-formed sketch.

  Every function here returns valid sketches when given valid ones, and
  `Probably.Codec.decode/1` never returns an invalid one.
  """
  @spec valid?(term()) :: boolean()
  def valid?(%KLL{
        size: size,
        total: 0,
        lowest: nil,
        highest: nil,
        over: 0,
        under: 0,
        room: size,
        levels: [[]]
      })
      when is_size(size),
      do: true

  def valid?(%KLL{
        size: size,
        total: total,
        lowest: lowest,
        highest: highest,
        over: over,
        under: under,
        room: room,
        levels: levels
      })
      when is_size(size) and is_total(total) and is_item(lowest) and is_item(highest) and
             is_count(over) and is_count(under) and is_integer(room) and room > 0 do
    levels?(levels, lowest, highest) and weight(levels, 1) == total and
      (over + under) * least(size) <= moved(levels, 1, 0) and
      room == sum(capacities(size, levels)) - held(levels)
  end

  def valid?(_), do: false

  # Whether all items are between the lowest and the highest, and there are any in
  # the last level.
  defp levels?([[_ | _] = level], lowest, highest), do: items?(level, lowest, highest)

  defp levels?([level | levels], lowest, highest),
    do: items?(level, lowest, highest) and levels?(levels, lowest, highest)

  defp levels?(_, _lowest, _highest), do: false

  defp items?([item | items], lowest, highest)
       when is_item(item) and item >= lowest and item <= highest,
       do: items?(items, lowest, highest)

  defp items?([], _lowest, _highest), do: true
  defp items?(_, _lowest, _highest), do: false

  # What all items count for together, and the same times how often they moved up.
  # Compacting a level adds at least `least/1` times its weight to the second, which
  # is what limits the error.
  defp weight([level | levels], weight), do: weight * length(level) + weight(levels, 2 * weight)
  defp weight([], _weight), do: 0

  defp moved([level | levels], weight, times),
    do: times * weight * length(level) + moved(levels, 2 * weight, times + 1)

  defp moved([], _weight, _times), do: 0

  # The sketch as bytes, for `Probably.Codec`, which documents them.
  @doc false
  @spec to_bytes(t()) :: binary()
  def to_bytes(%KLL{
        size: size,
        total: total,
        lowest: lowest,
        highest: highest,
        over: over,
        under: under,
        levels: levels
      }) do
    header = <<size::16, total::64, over::64, under::64>>
    write([bounds(lowest, highest) | levels], header)
  end

  defp bounds(nil, nil), do: []
  defp bounds(lowest, highest), do: [lowest, highest]

  defp write([items | lists], bytes),
    do: write(lists, write_items(items, <<bytes::binary, length(items)::32>>))

  defp write([], bytes), do: bytes

  defp write_items([item | items], bytes) when is_integer(item),
    do: write_items(items, <<bytes::binary, 0, item + @offset::64>>)

  defp write_items([item | items], bytes),
    do: write_items(items, <<bytes::binary, 1, item::float>>)

  defp write_items([], bytes), do: bytes

  # The sketch that `to_bytes/1` wrote, or `:error`.
  @doc false
  @spec from_bytes(binary()) :: {:ok, t()} | :error
  def from_bytes(<<size::16, total::64, over::64, under::64, lists::binary>>) do
    case read(lists) do
      [[], level | levels] ->
        checked(size, total, nil, nil, over, under, [level | levels])

      [[lowest, highest], level | levels] ->
        checked(size, total, lowest, highest, over, under, [level | levels])

      _ ->
        :error
    end
  end

  def from_bytes(_), do: :error

  defp checked(size, total, lowest, highest, over, under, levels) do
    sketch = %KLL{
      size: size,
      total: total,
      lowest: lowest,
      highest: highest,
      over: over,
      under: under,
      room: sum(capacities(size, levels)) - held(levels),
      levels: levels
    }

    if valid?(sketch), do: {:ok, sketch}, else: :error
  end

  defp read(<<length::32, bytes::binary>>) do
    case read_items(bytes, length) do
      :error -> :error
      {items, rest} -> before(items, read(rest))
    end
  end

  defp read(<<>>), do: []
  defp read(_), do: :error

  defp before(_items, :error), do: :error
  defp before(items, lists), do: [items | lists]

  defp read_items(bytes, 0), do: {[], bytes}

  defp read_items(<<0, item::64, bytes::binary>>, length),
    do: prepend(item - @offset, read_items(bytes, length - 1))

  defp read_items(<<1, item::float, bytes::binary>>, length),
    do: prepend(item, read_items(bytes, length - 1))

  defp read_items(_, _length), do: :error

  defp prepend(item, {items, rest}), do: {[item | items], rest}
  defp prepend(_item, :error), do: :error

  defimpl Collectable do
    def into(sketch) do
      {sketch,
       fn
         sketch, {:cont, item} -> Probably.KLL.add(sketch, item)
         sketch, :done -> sketch
         _sketch, :halt -> :ok
       end}
    end
  end

  defimpl Inspect do
    def inspect(sketch, _opts) do
      error = Probably.KLL.error(sketch)
      "#Probably.KLL<size: #{sketch.size}, total: #{sketch.total}, error: #{error}>"
    end
  end
end
