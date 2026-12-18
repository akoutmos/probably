defmodule Probably.IBLT do
  @moduledoc """
  IBLT, an invertible Bloom lookup table: finds what differs between two sets.

      iex> left = Probably.IBLT.new(10) |> Probably.IBLT.add_all(["ann", "bob", "cat"])
      iex> right = Probably.IBLT.new(10) |> Probably.IBLT.add_all(["bob", "cat", "dan"])
      iex> Probably.IBLT.difference(left, right)
      {:ok, {["ann"], ["dan"]}}

  Its size depends on the number of *differences*, and not on that of the items. Two
  systems with a million ids each, of which up to 100 are only in one of them, can
  find those by sending a table of 7 KB instead of all ids. Both make a table of
  their own ids, one sends it to the other, and `difference/2` does the rest.

  ## When there are too many differences

  Then `difference/2` returns `{:error, :too_many}`, and larger tables are needed. With
  as many differences as a table is made for, that happens less than once in a
  thousand times. With twice as many it always does, unless the table is small. Both
  tables must be made for the same number.

  ## What is proven

  `test/laws/iblt_test.exs` proves for every input that items in both sets have no
  influence at all, however many there are. Also proven is that the answer accounts
  for the whole difference: when both are sets, a table of only the items it lists is
  *exactly* the difference between the two. With items added more than once, the
  same holds for `entries/1` and its counts. A wrong answer would take several items of which the
  32-bit hashes, added up, happen to fit. How often there is an answer is a statement
  about random hashes, so it is tested.

  ## Items

  An item is an integer of at most 64 bits, or a binary of at most 255 bytes, such as
  a string. Each place in the table takes as much space as the longest item in it, so
  use ids rather than whole records. Add every item once: one that is in there twice
  is different from one that is in there once.

  ## Representation

  Every item goes to four cells. A cell adds up the items in it as numbers, their
  hashes, and how many there are. Subtracting two tables leaves nothing of the items
  in both. A cell with one item left tells which one that is. Taking it out of its
  other cells leaves more of those with one item, until nothing is left.
  """

  import Bitwise

  alias __MODULE__
  alias Probably.Hash

  @enforce_keys [:width, :cells]
  defstruct [:width, :cells]

  @typedoc "An integer of at most 64 bits, or a binary of at most 255 bytes."
  @type item :: integer() | binary()

  # There are four rows of `width` cells, and an item has one cell in each. Cells
  # without anything in them are left out, so equal tables are equal terms.
  @typedoc """
  A table of four rows of `width` cells. `width` can be read from it.
  The rest is internal and can change in any release.
  """
  @type t :: %IBLT{
          width: pos_integer(),
          cells: %{non_neg_integer() => {integer(), integer(), integer()}}
        }

  @rows 4
  @max_differences 1_000_000
  @max_width 375_016

  # The two halves of a hash seed a generator that picks a cell in each row, as in
  # `Probably.CountMin`. Its lowest 32 bits are what cells add up. Never change these,
  # or stored tables lose their items. `Probably.Codec` would need a new number for
  # such a table.
  @seed_bits 29
  @seed_mask bsl(1, @seed_bits) - 1
  @multiplier 331_804_573
  @check_mask bsl(1, 32) - 1

  # Numbers in cells wrap around, so adding can be undone whatever happens. The items
  # in a cell add up to at most 256 bytes for each, so that takes 2 ** 55 of them.
  @half bsl(1, 55)
  @half_sum bsl(1, 2111)

  @max_bytes 255
  @offset bsl(1, 63)
  # Integers come after the strings of 8 bytes, and before those of 9.
  @integers bsl(1, 65)

  defguardp is_width(width) when is_integer(width) and width >= 1 and width <= @max_width

  defguardp is_item(item)
            when (is_integer(item) and item >= -@offset and item < @offset) or
                   (is_binary(item) and byte_size(item) <= @max_bytes)

  @doc """
  An empty table, for up to that many differences between two sets.

  That counts the items that are only in the first and those that are only in the
  second. It is at most 1,000,000. Only tables for the same number of differences can
  be merged or compared.
  """
  @spec new(pos_integer()) :: t()
  def new(differences \\ 100)
      when is_integer(differences) and differences >= 1 and differences <= @max_differences do
    # Measured, with some room: 1.5 cells for each difference, and 64 more.
    %IBLT{width: div(3 * differences + 7, 8) + 16, cells: %{}}
  end

  @doc """
  Adds one item.

  Raises `ArgumentError` when the item is not a 64-bit integer or a binary of at most
  255 bytes.
  """
  @spec add(t(), item()) :: t()
  def add(%IBLT{} = table, item), do: change(table, item, 1)

  @doc """
  Takes out one item, which undoes adding it.

  Taking out an item that is not in there is fine too. The table then has one less
  than none of it, which adding it makes up for.

  Raises `ArgumentError` for the same items as `add/2`.
  """
  @spec remove(t(), item()) :: t()
  def remove(%IBLT{} = table, item), do: change(table, item, -1)

  @doc """
  Adds every item of a list.

  For other enumerables use `Enum.into(stream, table)`.
  """
  @spec add_all(t(), [item()]) :: t()
  def add_all(%IBLT{} = table, []), do: table
  def add_all(%IBLT{} = table, [item | items]), do: add_all(change(table, item, 1), items)

  # Adds an item any number of times, also less than none.
  @doc false
  @spec change(t(), item(), integer()) :: t()
  def change(%IBLT{width: width, cells: cells}, item, count)
      when is_width(width) and is_item(item) and is_integer(count) do
    hash = Hash.hash(item)
    cell = {count, count * band(hash, @check_mask), count * number(item)}
    %IBLT{width: width, cells: put(cells, places(hash, width), cell)}
  end

  def change(%IBLT{}, _item, count) when is_integer(count) do
    raise ArgumentError,
          "expected an item of an IBLT to be an integer of at most 64 bits " <>
            "or a binary of at most 255 bytes"
  end

  # One place in each row.
  defp places(hash, width) do
    step = bsr(hash, @seed_bits)
    first = band(hash, @seed_mask)
    second = next(first, step)
    third = next(second, step)

    [
      column(first, width),
      width + column(second, width),
      2 * width + column(third, width),
      3 * width + column(next(third, step), width)
    ]
  end

  # The high bits of a seed are its most random ones.
  defp column(seed, width), do: bsr(seed * width, @seed_bits)
  defp next(seed, step), do: band(seed * @multiplier + step, @seed_mask)

  defp put(cells, [place | places], cell), do: put(blend(cells, place, cell), places, cell)
  defp put(cells, [], _cell), do: cells

  defp blend(cells, place, {count, check, sum}) do
    case cells do
      %{^place => {old_count, old_check, old_sum}} ->
        store(cells, place, old_count + count, old_check + check, old_sum + sum)

      %{} ->
        store(cells, place, count, check, sum)
    end
  end

  defp store(cells, place, count, check, sum) do
    case {wrap(count, @half), wrap(check, @half), wrap(sum, @half_sum)} do
      {0, 0, 0} -> :maps.remove(place, cells)
      cell -> :maps.put(place, cell, cells)
    end
  end

  # The number from `-half` to `half - 1` that is a multiple of `2 * half` away.
  defp wrap(number, half) when number >= -half and number < half, do: number

  defp wrap(number, half) do
    case rem(number + half, 2 * half) do
      rest when rest < 0 -> rest + half
      rest -> rest - half
    end
  end

  # Every item as another number. A string is the number its bytes make, with a 1 in
  # front, which tells those that start with zeros apart.
  defp number(item) when is_integer(item), do: item + @offset + @integers

  defp number(item) do
    <<bytes::16, number::size(bytes)-unit(8)>> = <<byte_size(item) + 1::16, 1, item::binary>>
    number
  end

  # The item of a number, or `:error`.
  defp item(number) when number >= @integers and number < @integers + 2 * @offset,
    do: {:ok, number - @integers - @offset}

  defp item(number) when number > 0 do
    bytes = bytes(number)

    case <<number::size(bytes)-unit(8)>> do
      <<1, item::binary>> when bytes <= @max_bytes + 1 -> {:ok, item}
      _ -> :error
    end
  end

  defp item(_number), do: :error

  defp bytes(0), do: 0
  defp bytes(number), do: 1 + bytes(bsr(number, 8))

  @doc """
  Merges two tables for the same number of differences.

  The result has everything that is in either. Merging is commutative and
  associative, so shards can be merged in any order. It is *not* idempotent: merging
  the same table again adds its items again.

  To take items out of a stored table, merge one that they were taken out of with
  `remove/2`.

  Raises `ArgumentError` when the sizes differ.
  """
  @spec merge(t(), t()) :: t()
  def merge(%IBLT{width: width, cells: left}, %IBLT{width: width, cells: right})
      when is_width(width),
      do: %IBLT{width: width, cells: blend_all(left, :maps.to_list(right), 1)}

  def merge(%IBLT{}, %IBLT{}) do
    raise ArgumentError, "cannot merge IBLTs for different numbers of differences"
  end

  defp blend_all(cells, [{place, {count, check, sum}} | entries], times) do
    cells = blend(cells, place, {times * count, times * check, times * sum})
    blend_all(cells, entries, times)
  end

  defp blend_all(cells, [], _times), do: cells

  @doc """
  The items that are only in the first table, and those that are only in the second.

  Both lists are in term order. Returns `{:error, :too_many}` when the sets differ in
  more items than can be found.

  If items were added more than once, the first list has those that the first table has
  more of.

  Raises `ArgumentError` when the sizes differ.
  """
  @spec difference(t(), t()) :: {:ok, {[item()], [item()]}} | {:error, :too_many}
  def difference(%IBLT{} = left, %IBLT{} = right) do
    case entries(subtract(left, right)) do
      {:ok, entries} -> {:ok, {more(entries), less(entries)}}
      {:error, :too_many} -> {:error, :too_many}
    end
  end

  defp more([{item, count} | entries]) when count > 0, do: [item | more(entries)]
  defp more([_ | entries]), do: more(entries)
  defp more([]), do: []

  defp less([{item, count} | entries]) when count < 0, do: [item | less(entries)]
  defp less([_ | entries]), do: less(entries)
  defp less([]), do: []

  @doc """
  The first table without what is in the second.

  Items that are only in the second are in there less than none times, as with
  `remove/2`. `entries/1` lists all of them.

  Raises `ArgumentError` when the sizes differ.
  """
  @spec subtract(t(), t()) :: t()
  def subtract(%IBLT{width: width, cells: left}, %IBLT{width: width, cells: right})
      when is_width(width),
      do: %IBLT{width: width, cells: blend_all(left, :maps.to_list(right), -1)}

  def subtract(%IBLT{}, %IBLT{}) do
    raise ArgumentError, "cannot compare IBLTs for different numbers of differences"
  end

  @doc """
  What is in a table, with how many of each, in term order.

  Returns `{:error, :too_many}` when there are more items than can be found, which is
  about as many as the number of differences the table was made for.

      iex> table = Probably.IBLT.new(10) |> Probably.IBLT.add_all(["a", "b"])
      iex> table |> Probably.IBLT.remove("c") |> Probably.IBLT.entries()
      {:ok, [{"a", 1}, {"b", 1}, {"c", -1}]}
  """
  @spec entries(t()) :: {:ok, [{item(), integer()}]} | {:error, :too_many}
  def entries(%IBLT{width: width, cells: cells}) when is_width(width),
    do: peel(:maps.keys(cells), cells, width, map_size(cells), [])

  # Looks for cells with one item, takes it out of all its cells, and looks at those
  # again. Every time leaves a cell empty for good, unless the table was not made from
  # items, so it stops after as many times as there were cells.
  defp peel([place | places], cells, width, left, found) do
    case single(cells, place, width) do
      {item, count, cell, more} when left > 0 ->
        peel(more ++ places, put(cells, more, cell), width, left - 1, [{item, count} | found])

      _ ->
        peel(places, cells, width, left, found)
    end
  end

  defp peel([], cells, _width, _left, found) when map_size(cells) == 0,
    do: {:ok, :lists.sort(found)}

  defp peel([], _cells, _width, _left, _found), do: {:error, :too_many}

  # The only item in a cell, with how many there are, what takes it out of a cell, and
  # where its cells are.
  defp single(cells, place, width) do
    case cells do
      %{^place => {count, check, sum}} when count != 0 and rem(sum, count) == 0 ->
        case item(div(sum, count)) do
          {:ok, item} -> fits(item, count, check, place, width)
          :error -> :error
        end

      %{} ->
        :error
    end
  end

  defp fits(item, count, check, place, width) do
    hash = Hash.hash(item)
    places = places(hash, width)
    item_check = band(hash, @check_mask)

    if wrap(count * item_check, @half) == check and :lists.member(place, places),
      do: {item, count, {-count, -count * item_check, -count * number(item)}, places},
      else: :error
  end

  @doc """
  Whether a term is a well-formed table.

  Every function here returns valid tables when given valid ones, and
  `Probably.Codec.decode/1` never returns an invalid one.
  """
  @spec valid?(term()) :: boolean()
  def valid?(%IBLT{width: width, cells: cells}) when is_width(width) and is_map(cells),
    do: cells?(:maps.to_list(cells), @rows * width)

  def valid?(_), do: false

  defp cells?([{_place, {0, 0, 0}} | _], _size), do: false

  defp cells?([{place, {count, check, sum}} | cells], size)
       when is_integer(place) and place >= 0 and place < size and
              is_integer(count) and count >= -@half and count < @half and
              is_integer(check) and check >= -@half and check < @half and
              is_integer(sum) and sum >= -@half_sum and sum < @half_sum,
       do: cells?(cells, size)

  defp cells?([], _size), do: true
  defp cells?(_, _size), do: false

  # The table as bytes, for `Probably.Codec`, which documents them. Cells are sorted, so
  # equal tables have equal bytes.
  @doc false
  @spec to_bytes(t()) :: binary()
  def to_bytes(%IBLT{width: width, cells: cells}),
    do: write(:lists.sort(:maps.to_list(cells)), <<width::32>>)

  defp write([{place, {count, check, sum}} | cells], bytes) do
    size = bytes(abs(sum))
    sign = if sum < 0, do: 1, else: 0

    write(
      cells,
      <<bytes::binary, place::32, count + @half::56, check + @half::56, sign, size::16,
        abs(sum)::size(size)-unit(8)>>
    )
  end

  defp write([], bytes), do: bytes

  # The table that `to_bytes/1` wrote, or `:error`.
  @doc false
  @spec from_bytes(binary()) :: {:ok, t()} | :error
  def from_bytes(<<width::32, cells::binary>>) do
    case read(cells, []) do
      :error -> :error
      cells -> checked(%IBLT{width: width, cells: :maps.from_list(cells)})
    end
  end

  def from_bytes(_), do: :error

  defp checked(table), do: if(valid?(table), do: {:ok, table}, else: :error)

  defp read(
         <<place::32, count::56, check::56, sign, size::16, sum::size(size)-unit(8),
           rest::binary>>,
         cells
       )
       when sign <= 1 do
    cell = {count - @half, check - @half, (1 - 2 * sign) * sum}
    read(rest, [{place, cell} | cells])
  end

  defp read(<<>>, cells), do: cells
  defp read(_, _cells), do: :error

  defimpl Collectable do
    def into(table) do
      {table,
       fn
         table, {:cont, item} -> Probably.IBLT.add(table, item)
         table, :done -> table
         _table, :halt -> :ok
       end}
    end
  end

  defimpl Inspect do
    def inspect(table, _opts),
      do: "#Probably.IBLT<width: #{table.width}, cells in use: #{map_size(table.cells)}>"
  end
end
