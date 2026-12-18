defmodule Probably.HLL do
  @moduledoc """
  HyperLogLog: estimates how many distinct items were added.

      iex> sketch = Probably.HLL.new() |> Probably.HLL.add_all(["a", "b", "a"])
      iex> Probably.HLL.estimate(sketch)
      2

  Adding an item twice changes nothing, and neither does the order items arrive
  in. Sketches built separately can be merged, and the result is *exactly* the
  sketch you would have built from all the items in one place. That is proven
  for every input in `test/laws/hll_test.exs`, not only tested.

  What is *not* proven is how accurate the estimate is. That is a statement
  about random hashes and is covered by statistical tests. Expect a typical
  error of `1.04 / sqrt(2 ** precision)`: 0.8% at the default precision of 14.

  ## Representation

  A sketch holds `2 ** precision` registers, one byte each, in a binary. Reading
  a register is constant time. Raising one copies the binary, which happens less
  and less often as the sketch fills.
  """

  import Bitwise
  alias __MODULE__

  @enforce_keys [:precision, :registers]
  defstruct [:precision, :registers]

  @typedoc """
  A sketch with `2 ** precision` registers. `precision` can be read from it.
  The rest is internal and can change in any release.
  """
  @type t :: %HLL{precision: 4..16, registers: binary()}

  @hash_bits Probably.Hash.bits()
  @hash_range bsl(1, @hash_bits)

  defguardp is_precision(p) when is_integer(p) and p >= 4 and p <= 16

  @doc "An empty sketch with `2 ** precision` registers. Precision is 4 to 16."
  @spec new(4..16) :: t()
  def new(precision \\ 14) when is_precision(precision) do
    %HLL{precision: precision, registers: :binary.copy(<<0>>, bsl(1, precision))}
  end

  @doc "Adds one item."
  @spec add(t(), term()) :: t()
  def add(%HLL{} = hll, item), do: add_hash(hll, Probably.Hash.hash(item))

  @doc """
  Adds every item of a list.

  For other enumerables use `Enum.into(stream, sketch)`.
  """
  @spec add_all(t(), list()) :: t()
  def add_all(%HLL{} = hll, []), do: hll
  def add_all(%HLL{} = hll, [item | items]), do: add_all(add(hll, item), items)

  @doc """
  Adds an item that is already hashed to an integer in `0..2**58 - 1`.

  Sketches are only comparable when their items were hashed the same way.
  """
  @spec add_hash(t(), non_neg_integer()) :: t()
  def add_hash(%HLL{precision: p, registers: registers}, hash)
      when is_precision(p) and is_integer(hash) and hash >= 0 and hash < @hash_range do
    # The low bits choose a register. It keeps the longest run of zeros seen in
    # the remaining bits, plus one.
    index = band(hash, bsl(1, p) - 1)
    rank = rank(bsr(hash, p), @hash_bits - p, 1)
    %HLL{precision: p, registers: raise_register(registers, index, rank)}
  end

  defp rank(bits, left, rank) when left > 0 do
    if band(bits, 1) == 1, do: rank, else: rank(bsr(bits, 1), left - 1, rank + 1)
  end

  defp rank(_bits, _left, rank), do: rank

  defp raise_register(registers, index, rank) do
    if :binary.at(registers, index) < rank do
      after_index = index + 1

      <<binary_part(registers, 0, index)::binary, rank,
        binary_part(registers, after_index, byte_size(registers) - after_index)::binary>>
    else
      registers
    end
  end

  @doc """
  Merges two sketches of the same precision.

  The result is the sketch of both sets of items. Merging is commutative,
  associative and idempotent, so shards can be merged in any order and retrying
  a merge is harmless.

  Raises `ArgumentError` when the precisions differ.
  """
  @spec merge(t(), t()) :: t()
  def merge(%HLL{precision: p, registers: left}, %HLL{precision: p, registers: right}) do
    %HLL{precision: p, registers: max_bytes(left, right, <<>>)}
  end

  def merge(%HLL{}, %HLL{}) do
    raise ArgumentError, "cannot merge HyperLogLog sketches of different precisions"
  end

  # Taking 16 registers at a time is about seven times as fast as one by one. None are
  # left over, as the lowest precision has 16 and every higher one doubles that.
  defp max_bytes(
         <<a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, left::binary>>,
         <<b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, right::binary>>,
         acc
       ) do
    max_bytes(
      left,
      right,
      <<acc::binary, max(a0, b0), max(a1, b1), max(a2, b2), max(a3, b3), max(a4, b4), max(a5, b5),
        max(a6, b6), max(a7, b7), max(a8, b8), max(a9, b9), max(a10, b10), max(a11, b11),
        max(a12, b12), max(a13, b13), max(a14, b14), max(a15, b15)>>
    )
  end

  defp max_bytes(<<>>, <<>>, acc), do: acc

  @doc """
  Whether a term is a well-formed sketch.

  Every function here returns valid sketches when given valid ones, and
  `Probably.Codec.decode/1` never returns an invalid one.
  """
  @spec valid?(term()) :: boolean()
  def valid?(%HLL{precision: p, registers: registers})
      when is_precision(p) and is_binary(registers) and byte_size(registers) == bsl(1, p),
      do: ranks_within?(registers, @hash_bits + 1 - p)

  def valid?(_), do: false

  defp ranks_within?(<<rank, rest::binary>>, highest),
    do: rank <= highest and ranks_within?(rest, highest)

  defp ranks_within?(<<>>, _highest), do: true

  @doc """
  Estimates the number of distinct items added.

  Uses Ertl's improved estimator ("New cardinality estimation algorithms for
  HyperLogLog sketches", 2017), which needs no bias tables and no switch between
  small and large counts.
  """
  @spec estimate(t()) :: non_neg_integer()
  def estimate(%HLL{precision: p, registers: registers}) do
    m = bsl(1, p)
    highest = @hash_bits + 1 - p
    counts = count_ranks(registers, :erlang.make_tuple(highest + 1, 0))

    case {elem(counts, 0), elem(counts, highest)} do
      {^m, _} ->
        0

      # It cannot get fuller, as if every possible hash was added.
      {_, ^m} ->
        @hash_range

      {zeros, full} ->
        z = m * tau(1 - full / m)
        z = halve(counts, highest - 1, z) + m * sigma(zeros / m)
        # 1 / (2 * ln 2)
        round(0.7213475204444817 * m * m / z)
    end
  end

  defp count_ranks(<<rank, rest::binary>>, counts),
    do: count_ranks(rest, put_elem(counts, rank, elem(counts, rank) + 1))

  defp count_ranks(<<>>, counts), do: counts

  defp halve(_counts, 0, z), do: z
  defp halve(counts, k, z), do: halve(counts, k - 1, 0.5 * (z + elem(counts, k)))

  # Corrects for registers still at zero.
  defp sigma(x), do: sigma(x, 1, x)

  defp sigma(x, y, z) do
    x = x * x

    case z + x * y do
      ^z -> z
      next -> sigma(x, y + y, next)
    end
  end

  # Corrects for registers at their highest value.
  defp tau(x) when x == 0 or x == 1, do: 0.0
  defp tau(x), do: tau(x, 1.0, 1 - x)

  defp tau(x, y, z) do
    x = :math.sqrt(x)
    y = 0.5 * y

    case z - (1 - x) * (1 - x) * y do
      ^z -> z / 3
      next -> tau(x, y, next)
    end
  end

  defimpl Collectable do
    def into(hll) do
      {hll,
       fn
         hll, {:cont, item} -> Probably.HLL.add(hll, item)
         hll, :done -> hll
         _hll, :halt -> :ok
       end}
    end
  end

  defimpl Inspect do
    def inspect(hll, _opts) do
      "#Probably.HLL<precision: #{hll.precision}, estimate: #{Probably.HLL.estimate(hll)}>"
    end
  end
end
