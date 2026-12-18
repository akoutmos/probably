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

  The size is the same on every machine, so a filter made on a laptop merges with
  one made on a server with the same arguments.

  ## Representation

  The bits are split in blocks of 896, and an item only touches one of them. A
  block is a tuple of 16 integers of 56 bits, which is what the BEAM holds
  without allocating. Blocks are the leaves of a tree of tuples at most 32 wide,
  so adding an item copies a few small tuples and never the whole filter.

  Keeping an item to one block costs accuracy, as some blocks fill up more than
  others. `new/2` makes up for it: 2% more bits at an error rate of 1%, and 9%
  more at 0.01%. It works out the error rate of such a filter exactly, rather than
  from how full blocks are on average, which gives a rate up to 5% too low.
  """

  import Bitwise
  import Probably.Blocks, only: [is_blocks: 1]

  alias __MODULE__
  alias Probably.Blocks

  @enforce_keys [:blocks, :hashes, :tree]
  defstruct [:blocks, :hashes, :tree]

  @typedoc """
  A filter of `blocks` times 896 bits, where every item sets `hashes` of them.
  `blocks` and `hashes` can be read from it. The rest is internal and can change in
  any release.
  """
  @type t :: %Bloom{blocks: pos_integer(), hashes: 1..32, tree: tuple()}

  @word_bits Blocks.word_bits()
  @block_bits @word_bits * Blocks.block_words()
  @max_blocks Blocks.max_blocks()
  @max_hashes 32

  # How many items a block holds on average at most, for `new/2`, and how many it
  # can then hold.
  @most_load 2.0 * @block_bits
  @most_items ceil(@most_load + 12 * :math.sqrt(@most_load) + 12)

  @hash_range bsl(1, Probably.Hash.bits())

  # Half of the hash seeds a generator that picks the bits within a block:
  # x -> x * multiplier + 1, modulo 2 ** 29. All products stay small integers.
  # Never change these, or stored filters lose their items. `Probably.Codec` would
  # need a new number for such a sketch.
  @seed_bits 29
  @seed_mask bsl(1, @seed_bits) - 1
  @multiplier 331_804_573

  defguardp is_size(blocks, hashes)
            when is_blocks(blocks) and is_integer(hashes) and hashes >= 1 and
                   hashes <= @max_hashes

  @doc """
  An empty filter for up to `items` items.

  Once that many were added, `member?/2` is wrongly `true` for a fraction
  `error_rate` of the items that were not. It must be between 0.000001 and 0.5.

  Filters only merge when they have the same size, so make the ones you intend
  to merge with the same arguments, and expect as many items as they will have
  together.

  Raises `ArgumentError` when the filter would have more than `2 ** 25` blocks, or
  3.7 GB, which is about 3 billion items at an error rate of 1%.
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
  them. Use `new/2` to have them computed. There are at most `2 ** 25` blocks.
  """
  @spec sized(pos_integer(), 1..32) :: t()
  def sized(blocks, hashes) when is_size(blocks, hashes) do
    %Bloom{blocks: blocks, hashes: hashes, tree: Blocks.new(blocks)}
  end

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
    block = Blocks.fetch(tree, blocks, index)

    if all_set?(block, seed, hashes) do
      bloom
    else
      block = set_all(block, seed, hashes)
      %Bloom{blocks: blocks, hashes: hashes, tree: Blocks.store(tree, blocks, index, block)}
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
    |> Blocks.fetch(blocks, rem(hash, blocks))
    |> all_set?(bsr(hash, @seed_bits), hashes)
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
    %Bloom{blocks: blocks, hashes: hashes, tree: Blocks.merge(left, right, blocks, :or)}
  end

  def merge(%Bloom{}, %Bloom{}) do
    raise ArgumentError, "cannot merge Bloom filters of different sizes"
  end

  @doc """
  Whether a term is a well-formed filter.

  Every function here returns valid filters when given valid ones, and
  `Probably.Codec.decode/1` never returns an invalid one.
  """
  @spec valid?(term()) :: boolean()
  def valid?(%Bloom{blocks: blocks, hashes: hashes, tree: tree}) when is_size(blocks, hashes),
    do: Blocks.valid?(tree, blocks)

  def valid?(_), do: false

  # The bits of a filter, block by block, for `Probably.Codec`.
  @doc false
  @spec to_bytes(t()) :: binary()
  def to_bytes(%Bloom{blocks: blocks, tree: tree}) when is_integer(blocks),
    do: Blocks.to_bytes(tree, blocks)

  # The filter that `to_bytes/1` wrote. There must be 112 bytes for each block.
  @doc false
  @spec from_bytes(pos_integer(), 1..32, binary()) :: t()
  def from_bytes(blocks, hashes, bytes) when is_size(blocks, hashes) do
    %Bloom{blocks: blocks, hashes: hashes, tree: Blocks.from_bytes(bytes, blocks)}
  end

  # The most items a block can hold on average at an error rate, and the number
  # of bits per item that allows it. Filters only merge when they have the same size,
  # so this only adds, subtracts, multiplies, divides and takes square roots. IEEE 754
  # rounds those the same way on every machine, while logarithms and powers can
  # differ in the last bit, and with them the size of a filter made elsewhere.
  defp best_load(error_rate) do
    # Without blocks, the best number is the first of these.
    hashes = rounded_log2(error_rate * error_rate, 0, 2.0)

    Enum.max(
      for hashes <- max(hashes - 4, 1)..(hashes + 1), do: {load_at(error_rate, hashes), hashes}
    )
  end

  # -log2(error_rate), rounded: the n with 2 ** (1 - 2n) >= error_rate ** 2 > 2 ** (-1 - 2n).
  defp rounded_log2(square, n, bound) when square <= bound / 4,
    do: rounded_log2(square, n + 1, bound / 4)

  defp rounded_log2(_square, n, _bound), do: n

  # How full a block is on average gives an error rate quickly, but one that is too
  # low, as fuller blocks add more errors than emptier ones save. The load it allows
  # is then too high, and bounds the search for the exact one, which only needs the
  # exact rates of blocks that hold up to that many items.
  defp load_at(error_rate, hashes) do
    highest = load(0.0, @most_load, error_rate, average_rates(hashes), 50)
    exact = exact_rates(hashes, min(ceil(highest + spread(highest)), @most_items))
    load(0.0, highest, error_rate, exact, 50)
  end

  # The chance that an item that was not added is reported, for a block that holds
  # 0, 1, 2... items, if each bit of the block were set as often as on average.
  defp average_rates(hashes) do
    kept = power(1 - 1 / @block_bits, hashes)

    {rates, _unset} =
      Enum.map_reduce(0..@most_items, 1.0, fn _items, unset ->
        {power(1 - unset, hashes), unset * kept}
      end)

    List.to_tuple(rates)
  end

  # The same chance, exactly, for a block that holds 0, 1, 2... `most` items. Each
  # item sets `hashes` bits picked at random, sometimes the same ones, and the item
  # looked up checks as many. When those are q different bits, the chance that the
  # t bits set before include all of them is the sum over j of
  # (-1) ** j * binomial(q, j) * (1 - j / 896) ** t. As t is items * hashes, the
  # rate is a sum of `hashes + 1` powers of the number of items.
  defp exact_rates(hashes, most) do
    weights = weights(hashes)
    ratios = for j <- 0..hashes, do: power(1 - j / @block_bits, hashes)

    {rates, _powers} =
      Enum.map_reduce(0..most, List.duplicate(1.0, hashes + 1), fn _items, powers ->
        rate = Enum.zip_reduce(weights, powers, 0.0, &(&3 + &1 * &2))
        {min(max(rate, 0.0), 1.0), Enum.zip_with(powers, ratios, &(&1 * &2))}
      end)

    List.to_tuple(rates)
  end

  # (-1) ** j times the sum over q of binomial(q, j) times the chance that the bits
  # an item checks are q different ones.
  defp weights(hashes) do
    distinct = distinct(hashes)

    for j <- 0..hashes do
      sum =
        distinct
        |> Enum.drop(j)
        |> Enum.with_index(j)
        |> Enum.reduce(0.0, fn {chance, q}, sum -> sum + chance * binomial(q, j) end)

      if rem(j, 2) == 0, do: sum, else: -sum
    end
  end

  # The chances that `hashes` bits picked at random are 0, 1, 2... different ones.
  defp distinct(hashes) do
    Enum.reduce(1..hashes, [1.0], fn _bit, chances ->
      Enum.zip_with([chances ++ [0.0], [0.0 | chances], 0..length(chances)], fn [same, new, q] ->
        same * q / @block_bits + new * (@block_bits - q + 1) / @block_bits
      end)
    end)
  end

  defp binomial(_n, 0), do: 1
  defp binomial(n, k), do: div(binomial(n, k - 1) * (n - k + 1), k)

  defp power(_x, 0), do: 1.0
  defp power(x, n) when rem(n, 2) == 0, do: power(x * x, div(n, 2))
  defp power(x, n), do: x * power(x * x, div(n, 2))

  defp load(low, _high, _error_rate, _wrong, 0), do: low

  defp load(low, high, error_rate, wrong, left) do
    middle = (low + high) / 2

    if error_rate(middle, wrong) <= error_rate,
      do: load(middle, high, error_rate, wrong, left - 1),
      else: load(low, middle, error_rate, wrong, left - 1)
  end

  # The expected error rate when a block holds `load` items on average. Items fall
  # into blocks at random, so how many one holds has a Poisson distribution. Its
  # chances are taken from the likeliest number outward, each from the one before,
  # and divided by their total, which needs no e ** -load.
  defp error_rate(load, wrong) do
    spread = spread(load)
    likeliest = trunc(load)
    last = min(ceil(load + spread), tuple_size(wrong) - 1)
    first = max(trunc(load - spread), 0)
    {total, sum} = upward(likeliest, last, load, wrong, 1.0, 0.0, 0.0)
    {total, sum} = downward(likeliest - 1, first, load, wrong, likeliest / load, total, sum)
    sum / total
  end

  defp spread(load), do: 12 * :math.sqrt(load) + 12

  defp upward(items, last, _load, _wrong, _chance, total, sum) when items > last,
    do: {total, sum}

  defp upward(items, last, load, wrong, chance, total, sum) do
    upward(
      items + 1,
      last,
      load,
      wrong,
      chance * load / (items + 1),
      total + chance,
      sum + chance * elem(wrong, items)
    )
  end

  defp downward(items, first, _load, _wrong, _chance, total, sum) when items < first,
    do: {total, sum}

  defp downward(items, first, load, wrong, chance, total, sum) do
    downward(
      items - 1,
      first,
      load,
      wrong,
      chance * items / load,
      total + chance,
      sum + chance * elem(wrong, items)
    )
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
