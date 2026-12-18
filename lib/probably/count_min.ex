defmodule Probably.CountMin do
  @moduledoc """
  Count-Min sketch: estimates how often each item was added.

      iex> sketch = Probably.CountMin.new() |> Probably.CountMin.add_all(["a", "b", "a"])
      iex> Probably.CountMin.estimate(sketch, "a")
      2
      iex> Probably.CountMin.estimate(sketch, "c")
      0

  An estimate is never too low. It may be too high, because items share
  counters. Items cannot be listed, so keep the ones you care about yourself.

  That estimates are never too low is proven for every input in
  `test/laws/count_min_test.exs`, as is that merging two sketches gives *exactly*
  the sketch of all their items. How much too high an estimate gets is *not*
  proven. It is a statement about random hashes and is covered by statistical
  tests.

  ## Size

  `new/2` takes the error to allow, as a fraction of *everything* that was added,
  and how sure to be of it. With the defaults and a million items added,
  99% of estimates are at most 1,000 too high. That suits items that make up a
  noticeable part of the total. Estimates of rare ones are mostly noise.

  The size depends on these two only, not on how much is added: 95 KB with the
  defaults, in proportion to `1 / error`.

  ## Merging counts everything again

  Unlike with `Probably.HLL`, `Probably.Bloom` and `Probably.MinHash`, merging a
  sketch twice counts its items twice. Make sure that a job that is retried does not
  merge what it already merged.

  ## Representation

  A sketch has `depth` rows of `width` counters. An item adds to one counter of
  each row, and its estimate is the lowest of them. Counters are integers of 56
  bits that stop at their maximum, over 72 quadrillion. Only an item counted more
  often than that is estimated too low.
  """

  import Bitwise
  import Probably.Blocks, only: [is_blocks: 1]

  alias __MODULE__
  alias Probably.Blocks

  @enforce_keys [:width, :depth, :tree]
  defstruct [:width, :depth, :tree]

  @typedoc """
  A sketch of `depth` rows of `width` counters. `width` and `depth` can be read from it.
  The rest is internal and can change in any release.
  """
  @type t :: %CountMin{width: pos_integer(), depth: 1..32, tree: tuple()}

  # Rows are whole blocks, so a width is a multiple of this.
  @block_words Blocks.block_words()
  @max_depth 32

  @hash_range bsl(1, Probably.Hash.bits())

  # The two halves of a hash seed a generator that picks a counter in each row:
  # x -> x * multiplier + step, modulo 2 ** 29. All products stay small integers.
  # Never change these, or stored sketches lose their counts. `Probably.Codec`
  # would need a new number for such a sketch.
  @seed_bits 29
  @seed_mask bsl(1, @seed_bits) - 1
  @multiplier 331_804_573

  defguardp is_size(width, depth)
            when is_integer(width) and width >= 1 and rem(width, @block_words) == 0 and
                   is_integer(depth) and depth >= 1 and depth <= @max_depth and
                   is_blocks(div(width, @block_words) * depth)

  @e 2.718281828459045
  @inverse_e 0.36787944117144233

  @doc """
  An empty sketch.

  An estimate is too high by at most `error` times the sum of all counts, with a
  probability of at least `confidence`. The error must be between 0.000001 and
  0.5, and the confidence between 0.5 and 0.999999.

  Sketches only merge when they have the same size, so make the ones you intend
  to merge with the same arguments.
  """
  @spec new(float(), float()) :: t()
  def new(error \\ 0.001, confidence \\ 0.99)
      when is_number(error) and error >= 1.0e-6 and error <= 0.5 and is_number(confidence) and
             confidence >= 0.5 and confidence <= 0.999999 do
    sized(ceil(@e / error), depth(1 - confidence, 1, @inverse_e))
  end

  # Each row is off by more than the error with a chance of at most 1 / e.
  defp depth(allowed, depth, chance) when chance > allowed,
    do: depth(allowed, depth + 1, chance * @inverse_e)

  defp depth(_allowed, depth, _chance), do: depth

  @doc """
  An empty sketch of `depth` rows of `width` counters. Use `new/2` to have them
  computed.

  The width is rounded up to a multiple of 16.
  """
  @spec sized(pos_integer(), 1..32) :: t()
  def sized(width, depth)
      when is_integer(width) and width >= 1 and is_integer(depth) and depth >= 1 and
             depth <= @max_depth and
             is_blocks(div(width + @block_words - 1, @block_words) * depth) do
    across = div(width + @block_words - 1, @block_words)
    %CountMin{width: across * @block_words, depth: depth, tree: Blocks.new(across * depth)}
  end

  @doc """
  Adds an item, `amount` times.

  The amount is a non-negative integer, so it can also be something to sum up,
  such as bytes or cents.
  """
  @spec add(t(), term(), non_neg_integer()) :: t()
  def add(%CountMin{} = sketch, item, amount \\ 1),
    do: add_hash(sketch, Probably.Hash.hash(item), amount)

  @doc """
  Adds every item of a list, once for each time it is in there.

  For other enumerables use `Enum.into(stream, sketch)`.
  """
  @spec add_all(t(), list()) :: t()
  def add_all(%CountMin{} = sketch, []), do: sketch
  def add_all(%CountMin{} = sketch, [item | items]), do: add_all(add(sketch, item, 1), items)

  @doc """
  Adds an item that is already hashed to an integer in `0..2**58 - 1`.

  Look it up with `estimate_hash/2`, using the same hash.
  """
  @spec add_hash(t(), non_neg_integer(), non_neg_integer()) :: t()
  def add_hash(%CountMin{width: width, depth: depth, tree: tree}, hash, amount \\ 1)
      when is_size(width, depth) and is_integer(hash) and hash >= 0 and hash < @hash_range and
             is_integer(amount) and amount >= 0 do
    blocks = div(width, @block_words) * depth
    seed = band(hash, @seed_mask)
    step = bsr(hash, @seed_bits)

    %CountMin{
      width: width,
      depth: depth,
      tree: raise_rows(tree, blocks, width, depth, seed, step, amount)
    }
  end

  @doc """
  How often an item was added, or somewhat more.

  It is never less, unless the item was counted more than `2 ** 56 - 1` times.
  See `new/2` for how much more to expect.
  """
  @spec estimate(t(), term()) :: non_neg_integer()
  def estimate(%CountMin{} = sketch, item), do: estimate_hash(sketch, Probably.Hash.hash(item))

  @doc "The estimate for an item added with `add_hash/3`."
  @spec estimate_hash(t(), non_neg_integer()) :: non_neg_integer()
  def estimate_hash(%CountMin{width: width, depth: depth, tree: tree}, hash)
      when is_size(width, depth) and is_integer(hash) and hash >= 0 and hash < @hash_range do
    blocks = div(width, @block_words) * depth
    seed = band(hash, @seed_mask)
    step = bsr(hash, @seed_bits)
    lowest(tree, blocks, width, depth, seed, step, Blocks.max_word())
  end

  # From the last row to the first, which is row 0.
  defp raise_rows(tree, _blocks, _width, 0, _seed, _step, _amount), do: tree

  defp raise_rows(tree, blocks, width, rows, seed, step, amount) do
    column = column(seed, width)
    index = (rows - 1) * div(width, @block_words) + div(column, @block_words)
    at = rem(column, @block_words)
    block = Blocks.fetch(tree, blocks, index)
    block = put_elem(block, at, Blocks.add(elem(block, at), amount))
    tree = Blocks.store(tree, blocks, index, block)
    raise_rows(tree, blocks, width, rows - 1, next(seed, step), step, amount)
  end

  defp lowest(_tree, _blocks, _width, 0, _seed, _step, lowest), do: lowest

  defp lowest(tree, blocks, width, rows, seed, step, lowest) do
    column = column(seed, width)
    index = (rows - 1) * div(width, @block_words) + div(column, @block_words)
    counter = elem(Blocks.fetch(tree, blocks, index), rem(column, @block_words))
    lowest(tree, blocks, width, rows - 1, next(seed, step), step, min(counter, lowest))
  end

  # The high bits of a seed are its most random ones.
  defp column(seed, width), do: bsr(seed * width, @seed_bits)
  defp next(seed, step), do: band(seed * @multiplier + step, @seed_mask)

  @doc """
  Merges two sketches of the same size.

  The result is the sketch of everything added to either. Merging is commutative
  and associative, so shards can be merged in any order. It is *not* idempotent:
  merging the same sketch again counts its items again.

  Raises `ArgumentError` when the sizes differ.
  """
  @spec merge(t(), t()) :: t()
  def merge(
        %CountMin{width: width, depth: depth, tree: left},
        %CountMin{width: width, depth: depth, tree: right}
      )
      when is_size(width, depth) do
    blocks = div(width, @block_words) * depth
    %CountMin{width: width, depth: depth, tree: Blocks.merge(left, right, blocks, :add)}
  end

  def merge(%CountMin{}, %CountMin{}) do
    raise ArgumentError, "cannot merge Count-Min sketches of different sizes"
  end

  @doc """
  Whether a term is a well-formed sketch.

  Every function here returns valid sketches when given valid ones, and
  `Probably.Codec.decode/1` never returns an invalid one.
  """
  @spec valid?(term()) :: boolean()
  def valid?(%CountMin{width: width, depth: depth, tree: tree}) when is_size(width, depth),
    do: Blocks.valid?(tree, div(width, @block_words) * depth)

  def valid?(_), do: false

  # The counters of a sketch, row by row, for `Probably.Codec`.
  @doc false
  @spec to_bytes(t()) :: binary()
  def to_bytes(%CountMin{width: width, depth: depth, tree: tree}) when is_size(width, depth),
    do: Blocks.to_bytes(tree, div(width, @block_words) * depth)

  # The sketch that `to_bytes/1` wrote, where `across` is the number of blocks in
  # a row. There must be 112 bytes for each block.
  @doc false
  @spec from_bytes(pos_integer(), 1..32, binary()) :: t()
  def from_bytes(across, depth, bytes) do
    %CountMin{
      width: across * @block_words,
      depth: depth,
      tree: Blocks.from_bytes(bytes, across * depth)
    }
  end

  defimpl Collectable do
    def into(sketch) do
      {sketch,
       fn
         sketch, {:cont, item} -> Probably.CountMin.add(sketch, item)
         sketch, :done -> sketch
         _sketch, :halt -> :ok
       end}
    end
  end

  defimpl Inspect do
    def inspect(sketch, _opts) do
      "#Probably.CountMin<width: #{sketch.width}, depth: #{sketch.depth}>"
    end
  end
end
