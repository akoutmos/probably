defmodule Probably.BinaryFuse do
  @moduledoc """
  Binary fuse filter: tells whether an item is in a set that does not change.

      iex> filter = Probably.BinaryFuse.new(["ann", "bob"])
      iex> Probably.BinaryFuse.member?(filter, "ann")
      true
      iex> Probably.BinaryFuse.member?(filter, "cat")
      false

  Like a `Probably.Bloom` filter it never misses an item, and sometimes says yes to one
  that is not in the set. It takes about a quarter less space. In return all items must be
  there when it is made: nothing can be added later, and two filters cannot be merged.
  Use it for lists that are made once and then read, such as leaked passwords, blocked
  addresses or the keys in a file.

  | Bits | Wrong yes | Space for an item | The same with `Probably.Bloom` |
  |---|---|---|---|
  | 8 (default) | 1 in 256 | 9 bits | 12 bits |
  | 16 | 1 in 65,536 | 18 bits | 26 bits |

  That is for a million items. Small sets take more space for each: 10 bits instead of 9
  for 100,000 items, 12 for 1,000, and 15 for 100.

  That it never misses an item is proven for every list of items in
  `test/laws/binary_fuse_test.exs`, as is that only the items matter, and not their
  order or how often they are in the list. How often it wrongly says yes is a statement
  about random hashes, so it is tested.

  ## Representation

  Every item has one cell in each of three neighboring segments of a table, and a
  fingerprint of 8 or 16 bits. The table is filled so that the three cells of an item,
  combined with exclusive or, give its fingerprint. That works by finding a cell that
  only one item has, setting that item aside, and going on with the others. Items are
  then filled in the other way around, so that nothing that comes later changes the
  cells of those before it.

  Once in a while that gets stuck, and the filter starts over with other hashes. To be
  sure of every item whatever happens, all of them are looked up at the end. If the last
  attempt still misses any, they are kept in a list. Expect never to see that.
  """

  import Bitwise

  alias __MODULE__
  alias Probably.Hash

  @enforce_keys [:bits, :seed, :segment_bits, :segments, :fingerprints, :rest]
  defstruct [:bits, :seed, :segment_bits, :segments, :fingerprints, :rest]

  # The table has `segments + 2` segments of `2 ** segment_bits` cells. The hashes in
  # `rest` are of items that the table misses.
  @typedoc """
  A filter with fingerprints of 8 or 16 bits. `bits` can be read from it.
  The rest is internal and can change in any release.
  """
  @type t :: %BinaryFuse{
          bits: 8 | 16,
          seed: non_neg_integer(),
          segment_bits: pos_integer(),
          segments: pos_integer(),
          fingerprints: binary(),
          rest: [non_neg_integer()]
        }

  @hash_bits Hash.bits()
  @hash_range bsl(1, @hash_bits)
  @range 4_294_967_296
  @seeds 32
  @min_segment_bits 2
  @max_segment_bits 16
  @max_segments 65_536

  # How large segments are, and how many cells there are for each 1,000 items, from a
  # number of items on. They come from the formulas of the paper, rounded up: from
  # `3.33 ** (bits - 2.25)` items on, segments of `2 ** bits` cells, and
  # `1_000 * max(1.125, 0.875 + 0.25 * ln(1_000_000) / ln(items + 2))` cells for each
  # 1,000 items. They are written out because logarithms can differ in the last bit
  # between machines, and every machine should make the same filter of the same items.
  # They only decide how large a filter gets, so they can change at any time.
  @sizes [
    {15_261_887, 16, 1125},
    {4_583_150, 15, 1125},
    {1_376_322, 14, 1125},
    {413_310, 13, 1143},
    {124_118, 12, 1170},
    {37_273, 11, 1204},
    {11_193, 10, 1246},
    {3362, 9, 1301},
    {1010, 8, 1375},
    {304, 7, 1479},
    {92, 6, 1636},
    {28, 5, 1891},
    {9, 4, 2316},
    {3, 3, 3022},
    {0, 2, 5858}
  ]

  defguardp is_bits(bits) when bits === 8 or bits === 16

  @doc """
  The filter of a list, or any other enumerable, with fingerprints of 8 or 16 bits.

  An item can be any term. Making a filter takes about 4 µs and 1 KB of memory for each
  item. For a million items that is 4 seconds and 1 GB, for a filter of 1.2 MB, so make
  large ones where there is room for that.
  """
  @spec new(Enumerable.t(), 8 | 16) :: t()
  def new(items, bits \\ 8)

  def new(items, bits) when is_list(items) and is_bits(bits),
    do: build(:lists.usort(hashes(items)), bits)

  def new(items, bits) when is_bits(bits),
    do: build(:lists.usort(hashes(Enum.to_list(items))), bits)

  defp hashes([item | items]), do: [Hash.hash(item) | hashes(items)]
  defp hashes([]), do: []

  defp build(hashes, bits) do
    count = length(hashes)
    {segment_bits, per_thousand} = sizes(@sizes, count)
    cells = div(count * per_thousand, 1_000) + spare(segment_bits)
    segments = bsr(cells, segment_bits) - 1
    attempt(hashes, count, bits, segment_bits, min(max(segments, 1), @max_segments), 0)
  end

  defp sizes([{items, segment_bits, per_thousand} | _], count) when count >= items,
    do: {segment_bits, per_thousand}

  defp sizes([_ | sizes], count), do: sizes(sizes, count)

  # Just after segments get twice as long there are few of them, and the sizes of the
  # paper then often fail: at 11,500 items 1 attempt in 25 worked, and 32 were not
  # always enough. With segments of 512 cells or more, a filter gets one segment more.
  # That costs at most 11% at 3,400 items, and less than 2% from 130,000 on.
  defp spare(segment_bits) when segment_bits >= 9, do: bsl(1, segment_bits)
  defp spare(_segment_bits), do: 1

  defp attempt(hashes, count, bits, segment_bits, segments, seed) do
    shape = {seed, segment_bits, segments}
    cells = count_in(hashes, shape, %{})
    order = peel(alone(:maps.to_list(cells)), cells, shape, count, [])
    values = assign(order, shape, bits, %{})
    fingerprints = fill(values, 0, bsl(segments + 2, segment_bits), bits, <<>>)

    case missing(hashes, fingerprints, bits, shape) do
      rest when rest === [] or seed === @seeds - 1 ->
        %BinaryFuse{
          bits: bits,
          seed: seed,
          segment_bits: segment_bits,
          segments: segments,
          fingerprints: fingerprints,
          rest: rest
        }

      _ ->
        attempt(hashes, count, bits, segment_bits, segments, seed + 1)
    end
  end

  # A cell in each of three neighboring segments. Never change this, or stored filters
  # lose their items. `Probably.Codec` would need a new number for such a filter.
  defp places(hash, {seed, segment_bits, segments}) do
    one = :erlang.phash2({seed, hash}, @range)
    other = :erlang.phash2({hash, seed}, @range)
    mask = bsl(1, segment_bits) - 1
    segment = bsr(one * segments, 32)

    {
      bsl(segment, segment_bits) + band(one, mask),
      bsl(segment + 1, segment_bits) + band(other, mask),
      bsl(segment + 2, segment_bits) + band(bsr(other, 16), mask)
    }
  end

  defp fingerprint(hash, bits), do: bsr(hash, @hash_bits - bits)

  # For every cell, how many items have it, and their hashes combined. That is the hash
  # itself once there is one left.
  defp count_in([hash | hashes], shape, cells) do
    {first, second, third} = places(hash, shape)
    cells = put_in_cell(put_in_cell(put_in_cell(cells, first, hash), second, hash), third, hash)
    count_in(hashes, shape, cells)
  end

  defp count_in([], _shape, cells), do: cells

  defp put_in_cell(cells, place, hash) do
    case cells do
      %{^place => {count, combined}} -> %{cells | place => {count + 1, bxor(combined, hash)}}
      %{} -> :maps.put(place, {1, hash}, cells)
    end
  end

  defp alone([{place, {1, _hash}} | cells]), do: [place | alone(cells)]
  defp alone([_ | cells]), do: alone(cells)
  defp alone([]), do: []

  # Sets items aside that are alone in a cell, and looks at the cells where that leaves
  # one other. Returns them with that cell, the last one first.
  defp peel([place | places], cells, shape, left, order) do
    case cells do
      %{^place => {1, hash}} when left > 0 ->
        {first, second, third} = places(hash, shape)
        {cells, places} = take_out(cells, places, first, hash)
        {cells, places} = take_out(cells, places, second, hash)
        {cells, places} = take_out(cells, places, third, hash)
        peel(places, cells, shape, left - 1, [{hash, place} | order])

      %{} ->
        peel(places, cells, shape, left, order)
    end
  end

  defp peel([], _cells, _shape, _left, order), do: order

  defp take_out(cells, places, place, hash) do
    case cells do
      %{^place => {2, combined}} ->
        {%{cells | place => {1, bxor(combined, hash)}}, [place | places]}

      %{^place => {count, combined}} ->
        {%{cells | place => {count - 1, bxor(combined, hash)}}, places}

      %{} ->
        {cells, places}
    end
  end

  # Gives every item its fingerprint, with the value of the cell that it was alone in.
  defp assign([{hash, place} | order], shape, bits, values) do
    {first, second, third} = places(hash, shape)
    others = bxor(value(values, first), bxor(value(values, second), value(values, third)))
    assign(order, shape, bits, :maps.put(place, bxor(fingerprint(hash, bits), others), values))
  end

  defp assign([], _shape, _bits, values), do: values

  defp value(values, place) do
    case values do
      %{^place => value} -> value
      %{} -> 0
    end
  end

  defp fill(_values, _place, 0, _bits, bytes), do: bytes

  defp fill(values, place, left, bits, bytes),
    do:
      fill(values, place + 1, left - 1, bits, <<bytes::binary, value(values, place)::size(bits)>>)

  defp missing([hash | hashes], fingerprints, bits, shape) do
    if in_table?(hash, fingerprints, bits, shape),
      do: missing(hashes, fingerprints, bits, shape),
      else: [hash | missing(hashes, fingerprints, bits, shape)]
  end

  defp missing([], _fingerprints, _bits, _shape), do: []

  defp in_table?(hash, fingerprints, bits, shape) do
    {first, second, third} = places(hash, shape)

    bxor(
      at(fingerprints, first, bits),
      bxor(at(fingerprints, second, bits), at(fingerprints, third, bits))
    ) === fingerprint(hash, bits)
  end

  defp at(fingerprints, place, 8), do: :binary.at(fingerprints, place)

  defp at(fingerprints, place, 16),
    do: 256 * :binary.at(fingerprints, 2 * place) + :binary.at(fingerprints, 2 * place + 1)

  @doc """
  Whether an item is in the set.

  `true` for every item that is, and for a small part of those that are not: 1 in 256
  with 8 bits, and 1 in 65,536 with 16.
  """
  @spec member?(t(), term()) :: boolean()
  def member?(
        %BinaryFuse{
          bits: bits,
          seed: seed,
          segment_bits: segment_bits,
          segments: segments,
          fingerprints: fingerprints,
          rest: rest
        },
        item
      ) do
    hash = Hash.hash(item)

    in_table?(hash, fingerprints, bits, {seed, segment_bits, segments}) or
      :lists.member(hash, rest)
  end

  @doc """
  Whether a term is a well-formed filter.

  `new/2` returns valid filters, and `Probably.Codec.decode/1` never returns an invalid
  one.
  """
  @spec valid?(term()) :: boolean()
  def valid?(%BinaryFuse{
        bits: bits,
        seed: seed,
        segment_bits: segment_bits,
        segments: segments,
        fingerprints: fingerprints,
        rest: rest
      })
      when is_bits(bits) and is_integer(seed) and seed >= 0 and seed < @seeds and
             is_integer(segment_bits) and segment_bits >= @min_segment_bits and
             segment_bits <= @max_segment_bits and is_integer(segments) and segments >= 1 and
             segments <= @max_segments and is_binary(fingerprints) and
             8 * byte_size(fingerprints) === bits * bsl(segments + 2, segment_bits),
      do: ascending?(rest, -1)

  def valid?(_), do: false

  defp ascending?([hash | hashes], lowest)
       when is_integer(hash) and hash > lowest and hash < @hash_range,
       do: ascending?(hashes, hash)

  defp ascending?([], _lowest), do: true
  defp ascending?(_, _lowest), do: false

  # The filter as bytes, for `Probably.Codec`, which documents them.
  @doc false
  @spec to_bytes(t()) :: binary()
  def to_bytes(%BinaryFuse{
        bits: bits,
        seed: seed,
        segment_bits: segment_bits,
        segments: segments,
        fingerprints: fingerprints,
        rest: rest
      }) do
    write(rest, <<bits, seed, segment_bits, segments::32, fingerprints::binary>>)
  end

  defp write([hash | hashes], bytes), do: write(hashes, <<bytes::binary, hash::64>>)
  defp write([], bytes), do: bytes

  # The filter that `to_bytes/1` wrote, or `:error`.
  @doc false
  @spec from_bytes(binary()) :: {:ok, t()} | :error
  def from_bytes(<<bits, seed, segment_bits, segments::32, bytes::binary>>)
      when is_bits(bits) and segment_bits <= @max_segment_bits and segments <= @max_segments and
             byte_size(bytes) >= div(bits, 8) * bsl(segments + 2, segment_bits) do
    size = div(bits, 8) * bsl(segments + 2, segment_bits)

    case read(binary_part(bytes, size, byte_size(bytes) - size)) do
      :error ->
        :error

      rest ->
        checked(%BinaryFuse{
          bits: bits,
          seed: seed,
          segment_bits: segment_bits,
          segments: segments,
          fingerprints: binary_part(bytes, 0, size),
          rest: rest
        })
    end
  end

  def from_bytes(_), do: :error

  defp checked(filter), do: if(valid?(filter), do: {:ok, filter}, else: :error)

  defp read(<<hash::64, bytes::binary>>) do
    case read(bytes) do
      :error -> :error
      hashes -> [hash | hashes]
    end
  end

  defp read(<<>>), do: []
  defp read(_), do: :error

  defimpl Inspect do
    def inspect(filter, _opts) do
      "#Probably.BinaryFuse<bits: #{filter.bits}, bytes: #{byte_size(filter.fingerprints)}>"
    end
  end
end
