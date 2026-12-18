defmodule Probably.MinHash do
  @moduledoc """
  MinHash: estimates how similar two sets are.

      iex> a = Probably.MinHash.new() |> Probably.MinHash.add_all(["ann", "bob", "cat"])
      iex> b = Probably.MinHash.new() |> Probably.MinHash.add_all(["bob", "cat", "dan"])
      iex> Probably.MinHash.similarity(a, b)
      0.5

  The similarity is that of Jaccard: the number of items in both sets, divided
  by the number of items in either. It is 0.0 for sets with nothing in common, and
  1.0 for equal ones. Above, two out of four names are in both.

  Adding an item twice changes nothing, and neither does the order items arrive
  in. That sets with the same items always have the same sketch, and so a
  similarity of exactly 1.0, is proven for every input in
  `test/laws/min_hash_test.exs`. So is that merging two sketches gives *exactly*
  the sketch of both sets together.

  What is *not* proven is how accurate the similarity is. That is a statement
  about random hashes and is covered by statistical tests.

  ## Size

  The typical error is highest for sets that are half similar, where it is about
  `0.5 / sqrt(slots)`. It does not grow with the sets, and is lower for small ones:

  | Slots | Highest typical error | Encoded |
  |---|---|---|
  | 256 | 3.1% | 1.8 KB |
  | 1,024 (default) | 1.6% | 7 KB |
  | 4,096 | 0.8% | 29 KB |
  | 16,384 | 0.4% | 115 KB |

  These are points, not a share of the similarity. Less similar sets have smaller
  errors: with the default, 1% typically comes out between 0.7% and 1.3%. Sets of
  very different sizes are never very similar, even if one contains the other.

  ## Representation

  Every item belongs to one slot, which keeps the highest hash of its items. Two
  sets share the highest item of a slot about as often as they share any item, so
  the similarity is the share of slots that are equal. Slots that are empty in
  both do not count.

  This is known as one permutation hashing. The textbook version gives every item
  to every slot, which makes adding slower by the number of slots. It also keeps
  the lowest hash, hence the name. The highest one works the same, and leaves zero
  to mean that a slot is empty.
  """

  import Bitwise

  alias __MODULE__
  alias Probably.Blocks

  @enforce_keys [:slots, :tree]
  defstruct [:slots, :tree]

  @typedoc """
  A sketch with a number of slots, a multiple of 16. `slots` can be read from it.
  The rest is internal and can change in any release.
  """
  @type t :: %MinHash{slots: pos_integer(), tree: tuple()}

  # Slots come in whole blocks, so their number is a multiple of this.
  @block_words Blocks.block_words()
  @max_slots 65_536

  # The remainder of a hash picks a slot, and the rest is its value there, which
  # takes at most 54 bits. Never change this, or stored sketches stop being
  # comparable. `Probably.Codec` would need a new number for such a sketch.
  @hash_range bsl(1, Probably.Hash.bits())

  defguardp is_slots(slots)
            when is_integer(slots) and slots >= @block_words and slots <= @max_slots and
                   rem(slots, @block_words) == 0

  @doc """
  An empty sketch.

  The number of slots is at most 65,536, and is rounded up to a multiple of 16.
  Only sketches with the same number can be compared or merged.
  """
  @spec new(pos_integer()) :: t()
  def new(slots \\ 1_024) when is_integer(slots) and slots >= 1 and slots <= @max_slots do
    blocks = div(slots + @block_words - 1, @block_words)
    %MinHash{slots: blocks * @block_words, tree: Blocks.new(blocks)}
  end

  @doc "Adds one item."
  @spec add(t(), term()) :: t()
  def add(%MinHash{} = sketch, item), do: add_hash(sketch, Probably.Hash.hash(item))

  @doc """
  Adds every item of a list.

  For other enumerables use `Enum.into(stream, sketch)`.
  """
  @spec add_all(t(), list()) :: t()
  def add_all(%MinHash{} = sketch, []), do: sketch
  def add_all(%MinHash{} = sketch, [item | items]), do: add_all(add(sketch, item), items)

  @doc """
  Adds an item that is already hashed to an integer in `0..2**58 - 1`.

  Sketches are only comparable when their items were hashed the same way.
  """
  @spec add_hash(t(), non_neg_integer()) :: t()
  def add_hash(%MinHash{slots: slots, tree: tree} = sketch, hash)
      when is_slots(slots) and is_integer(hash) and hash >= 0 and hash < @hash_range do
    blocks = div(slots, @block_words)
    slot = rem(hash, slots)
    # One more, as zero means empty.
    value = div(hash, slots) + 1
    index = div(slot, @block_words)
    at = rem(slot, @block_words)
    block = Blocks.fetch(tree, blocks, index)

    if elem(block, at) >= value do
      sketch
    else
      %MinHash{slots: slots, tree: Blocks.store(tree, blocks, index, put_elem(block, at, value))}
    end
  end

  @doc """
  Estimates how similar the sets of two sketches are, from 0.0 to 1.0.

  This is the number of items in both sets divided by the number of items in
  either. Two empty sets are equal, so their similarity is 1.0.

  Raises `ArgumentError` when the sketches have different numbers of slots.
  """
  @spec similarity(t(), t()) :: float()
  def similarity(%MinHash{slots: slots, tree: left}, %MinHash{slots: slots, tree: right})
      when is_slots(slots) do
    case Blocks.compare(left, right, div(slots, @block_words)) do
      # All slots in use are the same, or none is in use.
      {same, same} -> 1.0
      {same, used} -> same / used
    end
  end

  def similarity(%MinHash{}, %MinHash{}) do
    raise ArgumentError, "cannot compare MinHash sketches with different numbers of slots"
  end

  @doc """
  Merges two sketches with the same number of slots.

  The result is the sketch of both sets together. Merging is commutative,
  associative and idempotent, so shards can be merged in any order and retrying
  a merge is harmless.

  Raises `ArgumentError` when the numbers of slots differ.
  """
  @spec merge(t(), t()) :: t()
  def merge(%MinHash{slots: slots, tree: left}, %MinHash{slots: slots, tree: right})
      when is_slots(slots) do
    blocks = div(slots, @block_words)
    %MinHash{slots: slots, tree: Blocks.merge(left, right, blocks, :max)}
  end

  def merge(%MinHash{}, %MinHash{}) do
    raise ArgumentError, "cannot merge MinHash sketches with different numbers of slots"
  end

  @doc """
  Whether a term is a well-formed sketch.

  Every function here returns valid sketches when given valid ones, and
  `Probably.Codec.decode/1` never returns an invalid one.
  """
  @spec valid?(term()) :: boolean()
  def valid?(%MinHash{slots: slots, tree: tree}) when is_slots(slots),
    do: Blocks.valid?(tree, div(slots, @block_words))

  def valid?(_), do: false

  # The slots of a sketch in order, for `Probably.Codec`.
  @doc false
  @spec to_bytes(t()) :: binary()
  def to_bytes(%MinHash{slots: slots, tree: tree}) when is_slots(slots),
    do: Blocks.to_bytes(tree, div(slots, @block_words))

  # The sketch that `to_bytes/1` wrote. There must be 112 bytes for each block.
  @doc false
  @spec from_bytes(pos_integer(), binary()) :: t()
  def from_bytes(blocks, bytes),
    do: %MinHash{slots: blocks * @block_words, tree: Blocks.from_bytes(bytes, blocks)}

  defimpl Collectable do
    def into(sketch) do
      {sketch,
       fn
         sketch, {:cont, item} -> Probably.MinHash.add(sketch, item)
         sketch, :done -> sketch
         _sketch, :halt -> :ok
       end}
    end
  end

  defimpl Inspect do
    def inspect(sketch, _opts), do: "#Probably.MinHash<slots: #{sketch.slots}>"
  end
end
