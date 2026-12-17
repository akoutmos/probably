defmodule Probably.Blocks do
  # What Bloom filters, Count-Min and MinHash sketches keep their contents in: a
  # fixed number of blocks, each a tuple of 16 integers of 56 bits, called words.
  #
  # A word is what the BEAM holds without allocating, in whole bytes. Blocks are
  # the leaves of a tree of tuples at most 32 wide, so replacing one copies a few
  # small tuples and never the whole contents.
  #
  # The number of blocks is not part of the tree. Callers keep it and pass it in.
  @moduledoc false

  import Bitwise

  @type tree :: tuple()
  @type block :: tuple()

  @word_bits 56
  @block_words 16
  @max_word bsl(1, @word_bits) - 1
  @empty_block Tuple.duplicate(0, @block_words)

  # The tree has up to 32 = 2 ** 5 branches per node and 5 levels.
  @fanout_bits 5
  @fanout_mask bsl(1, @fanout_bits) - 1
  @max_blocks bsl(1, 5 * @fanout_bits)

  defguard is_blocks(blocks) when is_integer(blocks) and blocks >= 1 and blocks <= @max_blocks

  @doc "The number of bits in a word."
  @spec word_bits() :: pos_integer()
  def word_bits, do: @word_bits

  @doc "The number of words in a block."
  @spec block_words() :: pos_integer()
  def block_words, do: @block_words

  @doc "The largest word."
  @spec max_word() :: pos_integer()
  def max_word, do: @max_word

  @doc "The most blocks a tree can have."
  @spec max_blocks() :: pos_integer()
  def max_blocks, do: @max_blocks

  @doc "Blocks of zeros."
  @spec new(pos_integer()) :: tree()
  def new(blocks) when is_blocks(blocks), do: empty(blocks, shift(blocks))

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

  @doc "The block with a number from 0 to `blocks - 1`."
  @spec fetch(tree(), pos_integer(), non_neg_integer()) :: block()
  def fetch(tree, blocks, index), do: fetch_node(tree, shift(blocks), index)

  defp fetch_node(node, 0, index), do: elem(node, band(index, @fanout_mask))

  defp fetch_node(node, shift, index) do
    node
    |> elem(band(bsr(index, shift), @fanout_mask))
    |> fetch_node(shift - @fanout_bits, index)
  end

  @doc "Replaces a block."
  @spec store(tree(), pos_integer(), non_neg_integer(), block()) :: tree()
  def store(tree, blocks, index, block), do: store_node(tree, shift(blocks), index, block)

  defp store_node(node, 0, index, block), do: put_elem(node, band(index, @fanout_mask), block)

  defp store_node(node, shift, index, block) do
    at = band(bsr(index, shift), @fanout_mask)
    put_elem(node, at, store_node(elem(node, at), shift - @fanout_bits, index, block))
  end

  @doc "Adds to a word, which stops at the largest one."
  @spec add(non_neg_integer(), non_neg_integer()) :: non_neg_integer()
  def add(word, amount), do: min(word + amount, @max_word)

  @doc """
  Combines every word of two trees: with a bitwise `:or`, with `add/2`, or by
  taking the highest.
  """
  @spec merge(tree(), tree(), pos_integer(), :or | :add | :max) :: tree()
  def merge(left, right, blocks, how), do: merge_node(left, right, shift(blocks), how)

  defp merge_node(left, right, shift, how),
    do: List.to_tuple(merge_nodes(Tuple.to_list(left), Tuple.to_list(right), shift, how))

  defp merge_nodes([left | lefts], [right | rights], 0, how),
    do: [merge_block(left, right, how) | merge_nodes(lefts, rights, 0, how)]

  defp merge_nodes([left | lefts], [right | rights], shift, how) do
    [
      merge_node(left, right, shift - @fanout_bits, how)
      | merge_nodes(lefts, rights, shift, how)
    ]
  end

  defp merge_nodes([], [], _shift, _how), do: []

  defp merge_block(left, right, :or),
    do: List.to_tuple(or_words(Tuple.to_list(left), Tuple.to_list(right)))

  defp merge_block(left, right, :add),
    do: List.to_tuple(add_words(Tuple.to_list(left), Tuple.to_list(right)))

  defp merge_block(left, right, :max),
    do: List.to_tuple(max_words(Tuple.to_list(left), Tuple.to_list(right)))

  defp or_words([left | lefts], [right | rights]),
    do: [bor(left, right) | or_words(lefts, rights)]

  defp or_words([], []), do: []

  defp add_words([left | lefts], [right | rights]),
    do: [add(left, right) | add_words(lefts, rights)]

  defp add_words([], []), do: []

  defp max_words([left | lefts], [right | rights]),
    do: [max(left, right) | max_words(lefts, rights)]

  defp max_words([], []), do: []

  @doc """
  Compares two trees word by word.

  Returns how many words are the same in both, and how many there are. Words that
  are zero in both count for neither.
  """
  @spec compare(tree(), tree(), pos_integer()) :: {non_neg_integer(), non_neg_integer()}
  def compare(left, right, blocks), do: compare_node(left, right, shift(blocks), {0, 0})

  defp compare_node(left, right, 0, counts),
    do: compare_blocks(Tuple.to_list(left), Tuple.to_list(right), counts)

  defp compare_node(left, right, shift, counts),
    do: compare_nodes(Tuple.to_list(left), Tuple.to_list(right), shift, counts)

  defp compare_nodes([left | lefts], [right | rights], shift, counts) do
    counts = compare_node(left, right, shift - @fanout_bits, counts)
    compare_nodes(lefts, rights, shift, counts)
  end

  defp compare_nodes([], [], _shift, counts), do: counts

  defp compare_blocks([left | lefts], [right | rights], {same, all}) do
    counts = compare_words(Tuple.to_list(left), Tuple.to_list(right), same, all)
    compare_blocks(lefts, rights, counts)
  end

  defp compare_blocks([], [], counts), do: counts

  defp compare_words([0 | lefts], [0 | rights], same, all),
    do: compare_words(lefts, rights, same, all)

  defp compare_words([word | lefts], [word | rights], same, all),
    do: compare_words(lefts, rights, same + 1, all + 1)

  defp compare_words([_ | lefts], [_ | rights], same, all),
    do: compare_words(lefts, rights, same, all + 1)

  defp compare_words([], [], same, all), do: {same, all}

  @doc "Whether a term is a tree of that many blocks."
  @spec valid?(term(), pos_integer()) :: boolean()
  def valid?(tree, blocks) when is_blocks(blocks), do: valid_node?(tree, blocks, shift(blocks))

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

  @doc "All words in order, 7 big-endian bytes each, so 112 for a block."
  @spec to_bytes(tree(), pos_integer()) :: binary()
  def to_bytes(tree, blocks), do: write_node(tree, shift(blocks), <<>>)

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

  @doc "The tree that `to_bytes/2` wrote. There must be 112 bytes for each block."
  @spec from_bytes(binary(), pos_integer()) :: tree()
  def from_bytes(bytes, blocks) when is_blocks(blocks) do
    {tree, _rest} = read_node(bytes, blocks, shift(blocks))
    tree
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
end
