defmodule Probably.Bloom do
  @moduledoc """
  Bloom filter: remembers which items were added, in a fraction of the space.

      iex> filter = Probably.Bloom.new(1_000) |> Probably.Bloom.add_all(["ann", "bob"])
      iex> Probably.Bloom.member?(filter, "ann")
      true
      iex> Probably.Bloom.member?(filter, "cat")
      false

  A `false` is always right: an item that was added is never reported missing.
  A `true` may be wrong, at the error rate the filter was made for. Items cannot
  be listed or removed.

  That there are no false negatives is proven for every input in
  `test/laws/bloom_test.exs`, as is that merging two filters gives *exactly* the
  filter of all their items. The error rate is *not* proven. It is a statement
  about random hashes and is covered by statistical tests.

  ## Size

  `new/2` takes the number of items to expect and the error rate to have once
  they are all in. Adding more items than that never loses any, but raises the
  error rate. At the default rate of 1% a filter takes about 10 bits per item,
  whatever the items are: 1.2 MB for a million, plus a quarter in memory.

  ## Representation

  The bits are split in blocks of 896, and an item only touches one of them. A
  block is a tuple of 16 integers of 56 bits, which is what the BEAM holds
  without allocating. Blocks are the leaves of a tree of tuples at most 32 wide,
  so adding an item copies a few small tuples and never the whole filter.

  Keeping an item to one block costs accuracy, as some blocks fill up more than
  others. `new/2` makes up for it: 2% more bits at an error rate of 1%, and 8%
  more at 0.01%.
  """

  import Bitwise
  alias __MODULE__

  @enforce_keys [:blocks, :hashes, :tree]
  defstruct [:blocks, :hashes, :tree]

  @typedoc """
  A filter of `blocks` times 896 bits, where every item sets `hashes` of them.
  """
  @type t :: %Bloom{blocks: pos_integer(), hashes: 1..32, tree: tuple()}

  @word_bits 56
  @block_words 16
  @block_bits @word_bits * @block_words
  @empty_block Tuple.duplicate(0, @block_words)

  # The tree has up to 32 = 2 ** 5 branches per node and 5 levels.
  @fanout_bits 5
  @fanout_mask bsl(1, @fanout_bits) - 1
  @max_blocks bsl(1, 5 * @fanout_bits)
  @max_hashes 32

  @hash_range bsl(1, Probably.Hash.bits())

  # Half of the hash seeds a generator that picks the bits within a block:
  # x -> x * multiplier + 1, modulo 2 ** 29. All products stay small integers.
  # Never change these, or stored filters lose their items. `Probably.Codec` would
  # need a new number for such a sketch.
  @seed_bits 29
  @seed_mask bsl(1, @seed_bits) - 1
  @multiplier 331_804_573

  defguardp is_size(blocks, hashes)
            when is_integer(blocks) and blocks >= 1 and blocks <= @max_blocks and
                   is_integer(hashes) and hashes >= 1 and hashes <= @max_hashes

  @doc """
  An empty filter for up to `items` items.

  Once that many were added, `member?/2` is wrongly `true` for a fraction
  `error_rate` of the items that were not. It must be between 0.000001 and 0.5.

  Filters only merge when they have the same size, so make the ones you intend
  to merge with the same arguments, and expect as many items as they will have
  together.
  """
  @spec new(pos_integer(), float()) :: t()
  def new(items, error_rate \\ 0.01)
      when is_integer(items) and items >= 1 and is_number(error_rate) and error_rate >= 1.0e-6 and
             error_rate <= 0.5 do
    {load, hashes} = best_load(error_rate)
    blocks = ceil(items / load)

    if blocks > @max_blocks do
      raise ArgumentError,
            "a Bloom filter for #{items} items at an error rate of #{error_rate} is too large"
    end

    sized(blocks, hashes)
  end

  @doc """
  An empty filter of `blocks` times 896 bits, where every item sets `hashes` of
  them. Use `new/2` to have them computed.
  """
  @spec sized(pos_integer(), 1..32) :: t()
  def sized(blocks, hashes) when is_size(blocks, hashes) do
    %Bloom{blocks: blocks, hashes: hashes, tree: empty(blocks, shift(blocks))}
  end

  defp empty(blocks, 0), do: :erlang.make_tuple(blocks, @empty_block)

  defp empty(blocks, shift) do
    last = bsr(blocks - 1, shift)
    below = shift - @fanout_bits
    tree = :erlang.make_tuple(last + 1, empty(bsl(1, shift), below))
    put_elem(tree, last, empty(blocks - bsl(last, shift), below))
  end

  # How many bits of a block's number are left to the levels below the root.
  defp shift(blocks) when blocks <= bsl(1, @fanout_bits), do: 0
  defp shift(blocks) when blocks <= bsl(1, 2 * @fanout_bits), do: @fanout_bits
  defp shift(blocks) when blocks <= bsl(1, 3 * @fanout_bits), do: 2 * @fanout_bits
  defp shift(blocks) when blocks <= bsl(1, 4 * @fanout_bits), do: 3 * @fanout_bits
  defp shift(_blocks), do: 4 * @fanout_bits

  @doc "Adds one item."
  @spec add(t(), term()) :: t()
  def add(%Bloom{} = bloom, item), do: add_hash(bloom, Probably.Hash.hash(item))

  @doc """
  Adds every item of a list.

  For other enumerables use `Enum.into(stream, filter)`.
  """
  @spec add_all(t(), list()) :: t()
  def add_all(%Bloom{} = bloom, []), do: bloom
  def add_all(%Bloom{} = bloom, [item | items]), do: add_all(add(bloom, item), items)

  @doc """
  Adds an item that is already hashed to an integer in `0..2**58 - 1`.

  Look it up with `member_hash?/2`, using the same hash.
  """
  @spec add_hash(t(), non_neg_integer()) :: t()
  def add_hash(%Bloom{blocks: blocks, hashes: hashes, tree: tree} = bloom, hash)
      when is_size(blocks, hashes) and is_integer(hash) and hash >= 0 and hash < @hash_range do
    index = rem(hash, blocks)
    seed = bsr(hash, @seed_bits)
    shift = shift(blocks)
    block = fetch(tree, shift, index)

    if all_set?(block, seed, hashes) do
      bloom
    else
      block = set_all(block, seed, hashes)
      %Bloom{blocks: blocks, hashes: hashes, tree: store(tree, shift, index, block)}
    end
  end

  @doc """
  Whether an item was added.

  `false` is always right. `true` is wrong at the error rate of the filter.
  """
  @spec member?(t(), term()) :: boolean()
  def member?(%Bloom{} = bloom, item), do: member_hash?(bloom, Probably.Hash.hash(item))

  @doc "Whether an item was added with `add_hash/2`."
  @spec member_hash?(t(), non_neg_integer()) :: boolean()
  def member_hash?(%Bloom{blocks: blocks, hashes: hashes, tree: tree}, hash)
      when is_size(blocks, hashes) and is_integer(hash) and hash >= 0 and hash < @hash_range do
    tree
    |> fetch(shift(blocks), rem(hash, blocks))
    |> all_set?(bsr(hash, @seed_bits), hashes)
  end

  defp fetch(node, 0, index), do: elem(node, band(index, @fanout_mask))

  defp fetch(node, shift, index) do
    node
    |> elem(band(bsr(index, shift), @fanout_mask))
    |> fetch(shift - @fanout_bits, index)
  end

  defp store(node, 0, index, block), do: put_elem(node, band(index, @fanout_mask), block)

  defp store(node, shift, index, block) do
    at = band(bsr(index, shift), @fanout_mask)
    put_elem(node, at, store(elem(node, at), shift - @fanout_bits, index, block))
  end

  defp all_set?(_block, _seed, 0), do: true

  defp all_set?(block, seed, left) do
    bit = bit(seed)
    word = elem(block, div(bit, @word_bits))

    if band(bsr(word, rem(bit, @word_bits)), 1) == 1,
      do: all_set?(block, next(seed), left - 1),
      else: false
  end

  defp set_all(block, _seed, 0), do: block

  defp set_all(block, seed, left) do
    bit = bit(seed)
    at = div(bit, @word_bits)
    word = bor(elem(block, at), bsl(1, rem(bit, @word_bits)))
    set_all(put_elem(block, at, word), next(seed), left - 1)
  end

  # The high bits of a seed are its most random ones.
  defp bit(seed), do: bsr(seed * @block_bits, @seed_bits)
  defp next(seed), do: band(seed * @multiplier + 1, @seed_mask)

  @doc """
  Merges two filters of the same size.

  The result is the filter of both sets of items. Merging is commutative,
  associative and idempotent, so shards can be merged in any order and retrying
  a merge is harmless. The error rate is that of a filter all the items were
  added to.

  Raises `ArgumentError` when the sizes differ.
  """
  @spec merge(t(), t()) :: t()
  def merge(
        %Bloom{blocks: blocks, hashes: hashes, tree: left},
        %Bloom{blocks: blocks, hashes: hashes, tree: right}
      )
      when is_size(blocks, hashes) do
    %Bloom{blocks: blocks, hashes: hashes, tree: merge_node(left, right, shift(blocks))}
  end

  def merge(%Bloom{}, %Bloom{}) do
    raise ArgumentError, "cannot merge Bloom filters of different sizes"
  end

  defp merge_node(left, right, shift),
    do: List.to_tuple(merge_nodes(Tuple.to_list(left), Tuple.to_list(right), shift))

  defp merge_nodes([left | lefts], [right | rights], 0),
    do: [merge_block(left, right) | merge_nodes(lefts, rights, 0)]

  defp merge_nodes([left | lefts], [right | rights], shift),
    do: [merge_node(left, right, shift - @fanout_bits) | merge_nodes(lefts, rights, shift)]

  defp merge_nodes([], [], _shift), do: []

  defp merge_block(left, right),
    do: List.to_tuple(merge_words(Tuple.to_list(left), Tuple.to_list(right)))

  defp merge_words([left | lefts], [right | rights]),
    do: [bor(left, right) | merge_words(lefts, rights)]

  defp merge_words([], []), do: []

  @doc """
  Whether a term is a well-formed filter.

  Every function here returns valid filters when given valid ones, and
  `Probably.Codec.decode/1` never returns an invalid one.
  """
  @spec valid?(term()) :: boolean()
  def valid?(%Bloom{blocks: blocks, hashes: hashes, tree: tree}) when is_size(blocks, hashes),
    do: valid_node?(tree, blocks, shift(blocks))

  def valid?(_), do: false

  # A node over `blocks` blocks.
  defp valid_node?(node, blocks, 0) when is_tuple(node) and tuple_size(node) == blocks,
    do: valid_blocks?(Tuple.to_list(node))

  defp valid_node?(node, blocks, shift)
       when is_tuple(node) and shift > 0 and tuple_size(node) == bsr(blocks - 1, shift) + 1,
       do: valid_nodes?(Tuple.to_list(node), blocks, shift)

  defp valid_node?(_node, _blocks, _shift), do: false

  defp valid_nodes?([node], blocks, shift), do: valid_node?(node, blocks, shift - @fanout_bits)

  defp valid_nodes?([node | nodes], blocks, shift) do
    full = bsl(1, shift)

    valid_node?(node, full, shift - @fanout_bits) and
      valid_nodes?(nodes, blocks - full, shift)
  end

  defp valid_blocks?([block | blocks]) when is_tuple(block) and tuple_size(block) == @block_words,
    do: valid_words?(Tuple.to_list(block)) and valid_blocks?(blocks)

  defp valid_blocks?([]), do: true
  defp valid_blocks?(_), do: false

  defp valid_words?([word | words])
       when is_integer(word) and word >= 0 and word < bsl(1, @word_bits),
       do: valid_words?(words)

  defp valid_words?([]), do: true
  defp valid_words?(_), do: false

  # The bits of a filter, block by block, for `Probably.Codec`. A word is 7 bytes,
  # so a block is 112.
  @doc false
  def to_bytes(%Bloom{blocks: blocks, tree: tree}) when is_integer(blocks),
    do: write_node(tree, shift(blocks), <<>>)

  defp write_node(node, 0, bytes), do: write_blocks(Tuple.to_list(node), bytes)
  defp write_node(node, shift, bytes), do: write_nodes(Tuple.to_list(node), shift, bytes)

  defp write_nodes([node | nodes], shift, bytes),
    do: write_nodes(nodes, shift, write_node(node, shift - @fanout_bits, bytes))

  defp write_nodes([], _shift, bytes), do: bytes

  defp write_blocks([block | blocks], bytes),
    do: write_blocks(blocks, write_words(Tuple.to_list(block), bytes))

  defp write_blocks([], bytes), do: bytes

  defp write_words([word | words], bytes),
    do: write_words(words, <<bytes::binary, word::@word_bits>>)

  defp write_words([], bytes), do: bytes

  # The filter that `to_bytes/1` wrote. There must be 112 bytes for each block.
  @doc false
  def from_bytes(blocks, hashes, bytes) when is_size(blocks, hashes) do
    {tree, _rest} = read_node(bytes, blocks, shift(blocks))
    %Bloom{blocks: blocks, hashes: hashes, tree: tree}
  end

  defp read_node(bytes, blocks, 0) do
    {nodes, rest} = read_blocks(bytes, blocks)
    {List.to_tuple(nodes), rest}
  end

  defp read_node(bytes, blocks, shift) do
    {nodes, rest} = read_nodes(bytes, blocks, shift)
    {List.to_tuple(nodes), rest}
  end

  defp read_nodes(bytes, blocks, shift) when blocks <= bsl(1, shift) do
    {node, rest} = read_node(bytes, blocks, shift - @fanout_bits)
    {[node], rest}
  end

  defp read_nodes(bytes, blocks, shift) do
    full = bsl(1, shift)
    {node, rest} = read_node(bytes, full, shift - @fanout_bits)
    {nodes, rest} = read_nodes(rest, blocks - full, shift)
    {[node | nodes], rest}
  end

  defp read_blocks(bytes, 0), do: {[], bytes}

  defp read_blocks(bytes, left) do
    {words, rest} = read_words(bytes, @block_words)
    {blocks, rest} = read_blocks(rest, left - 1)
    {[List.to_tuple(words) | blocks], rest}
  end

  defp read_words(bytes, 0), do: {[], bytes}

  defp read_words(<<word::@word_bits, bytes::binary>>, left) do
    {words, rest} = read_words(bytes, left - 1)
    {[word | words], rest}
  end

  # The most items a block can hold on average at an error rate, and the number
  # of bits per item that allows it.
  defp best_load(error_rate) do
    # Without blocks, the best number is the first of these.
    hashes = round(-:math.log2(error_rate))

    Enum.max(
      for hashes <- max(hashes - 4, 1)..(hashes + 1),
          do: {load(0.0, 2.0 * @block_bits, error_rate, hashes, 50), hashes}
    )
  end

  defp load(low, _high, _error_rate, _hashes, 0), do: low

  defp load(low, high, error_rate, hashes, left) do
    middle = (low + high) / 2

    if error_rate(middle, hashes) <= error_rate,
      do: load(middle, high, error_rate, hashes, left - 1),
      else: load(low, middle, error_rate, hashes, left - 1)
  end

  # The expected error rate when a block holds `load` items on average. Items
  # fall into blocks at random, so how many one holds has a Poisson distribution.
  defp error_rate(load, hashes) do
    most = ceil(load + 12 * :math.sqrt(load) + 12)

    {sum, _, _} =
      Enum.reduce(0..most, {0.0, -load, 1.0}, fn items, {sum, log_chance, unset} ->
        wrong = :math.pow(1 - unset, hashes)

        {sum + :math.exp(log_chance) * wrong, log_chance + :math.log(load / (items + 1)),
         unset * :math.pow(1 - 1 / @block_bits, hashes)}
      end)

    sum
  end

  defimpl Collectable do
    def into(bloom) do
      {bloom,
       fn
         bloom, {:cont, item} -> Probably.Bloom.add(bloom, item)
         bloom, :done -> bloom
         _bloom, :halt -> :ok
       end}
    end
  end

  defimpl Inspect do
    def inspect(bloom, _opts) do
      "#Probably.Bloom<bits: #{bloom.blocks * 896}, hashes: #{bloom.hashes}>"
    end
  end
end
