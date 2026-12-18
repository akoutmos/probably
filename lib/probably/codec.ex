defmodule Probably.Codec do
  @moduledoc """
  The binary format sketches are stored and sent in.

  | Bytes | Content |
  |---|---|
  | 4 | `"PRBL"` |
  | 1 | format version, currently 1 |
  | 1 | sketch, as numbered below |
  | 1 | hash: 1 is `Probably.Hash`, 0 is none |
  | 1 | parameter of the sketch |
  | 4 | checksum, big-endian |
  | rest | content of the sketch |

  | Sketch | Number | Parameter | Content |
  |---|---|---|---|
  | `Probably.HLL` | 1 | precision | registers, one byte each |
  | `Probably.Bloom` | 2 | hashes, the number of bits each item sets | blocks of 112 bytes, as 16 big-endian words of 56 bits |
  | `Probably.CountMin` | 3 | depth | counters row by row, as big-endian words of 56 bits |
  | `Probably.MinHash` | 4 | none, so 0 | slots, as big-endian words of 56 bits |
  | `Probably.MisraGries` | 5 | none, so 0 | size in 2 bytes, total and error in 8 bytes each, and then the items in order, with their counts |
  | `Probably.Reservoir` | 6 | none, so 0 | size in 2 bytes, total in 8 bytes, and then the items with the random numbers they drew, from high to low |
  | `Probably.KLL` | 7 | none, so 0 | size in 2 bytes, total, over and under in 8 bytes each, and then lists of items: the lowest and the highest, and one for each level |
  | `Probably.IBLT` | 8 | none, so 0 | width in 4 bytes, and then the cells in use, in order |
  | `Probably.BinaryFuse` | 9 | none, so 0 | bits, seed and segment bits in 1 byte each, the number of segments less two in 4 bytes, the fingerprints cell by cell, and then the hashes that are not among them in 8 bytes each, from low to high |

  All numbers are big-endian. An item is a byte 0 and the integer plus `2 ** 63` in 8
  bytes, or a byte 1, the number of bytes of a binary in 2 bytes, and the binary. The
  number that belongs to it follows in 8 bytes.

  The lists of `Probably.KLL` start with the number of items in 4 bytes. An item in
  them is a byte 0 and an integer as above, or a byte 1 and a float in 8 bytes. The
  first list is empty when the sketch is.

  A cell of `Probably.IBLT` is its place in 4 bytes, the count and the sum of the lowest
  32 bits of the hashes in 7 bytes each, both plus `2 ** 55`, and the sum of the items:
  a byte that is 1 when it is below zero, its number of bytes in 2 bytes, and the number
  without its sign. In that sum an integer counts as itself plus `2 ** 63 + 2 ** 65`,
  and a binary as the number its bytes make with a byte 1 in front.

  The checksum is `:erlang.phash2({{sketch, parameter}, content}, 2 ** 32)`, with the
  number of the sketch. It must include that, as the contents of several look alike.

  Two properties are proven for every input in `test/laws/codec_test.exs`:
  decoding an encoded sketch returns the same sketch, and decoding any term at
  all returns either a valid sketch or an error, without ever raising.

  A stored sketch outlives the code that wrote it. Never change what a version
  means: add a new one and keep decoding the old.
  """

  import Bitwise
  alias Probably.{BinaryFuse, Bloom, CountMin, HLL, IBLT, KLL, MinHash, MisraGries, Reservoir}

  @version 1
  @hll 1
  @bloom 2
  @count_min 3
  @min_hash 4
  @misra_gries 5
  @reservoir 6
  @kll 7
  @iblt 8
  @binary_fuse 9
  @phash2x2 1
  @no_hash 0
  @range 4_294_967_296

  @block_bytes 112
  @max_blocks 33_554_432
  @max_hashes 32
  @max_depth 32
  @max_slots 65_536

  @typedoc "Any of the nine sketches."
  @type sketch ::
          HLL.t()
          | Bloom.t()
          | CountMin.t()
          | MinHash.t()
          | MisraGries.t()
          | Reservoir.t()
          | KLL.t()
          | IBLT.t()
          | BinaryFuse.t()
  @typedoc "Why `decode/1` failed. It explains each."
  @type reason :: :invalid | :corrupt | :unsupported_version

  @doc "Encodes a sketch."
  @spec encode(sketch()) :: binary()
  def encode(%HLL{precision: p, registers: registers}) do
    sum = checksum({@hll, p}, registers)
    <<"PRBL", @version, @hll, @phash2x2, p, sum::32, registers::binary>>
  end

  def encode(%Bloom{hashes: hashes} = bloom) do
    words = Bloom.to_bytes(bloom)
    sum = checksum({@bloom, hashes}, words)
    <<"PRBL", @version, @bloom, @phash2x2, hashes, sum::32, words::binary>>
  end

  def encode(%CountMin{depth: depth} = sketch) do
    words = CountMin.to_bytes(sketch)
    sum = checksum({@count_min, depth}, words)
    <<"PRBL", @version, @count_min, @phash2x2, depth, sum::32, words::binary>>
  end

  def encode(%MinHash{} = sketch) do
    words = MinHash.to_bytes(sketch)
    sum = checksum({@min_hash, 0}, words)
    <<"PRBL", @version, @min_hash, @phash2x2, 0, sum::32, words::binary>>
  end

  def encode(%MisraGries{} = sketch) do
    content = MisraGries.to_bytes(sketch)
    sum = checksum({@misra_gries, 0}, content)
    <<"PRBL", @version, @misra_gries, @no_hash, 0, sum::32, content::binary>>
  end

  def encode(%Reservoir{} = sketch) do
    content = Reservoir.to_bytes(sketch)
    sum = checksum({@reservoir, 0}, content)
    <<"PRBL", @version, @reservoir, @no_hash, 0, sum::32, content::binary>>
  end

  def encode(%KLL{} = sketch) do
    content = KLL.to_bytes(sketch)
    sum = checksum({@kll, 0}, content)
    <<"PRBL", @version, @kll, @no_hash, 0, sum::32, content::binary>>
  end

  def encode(%IBLT{} = table) do
    content = IBLT.to_bytes(table)
    sum = checksum({@iblt, 0}, content)
    <<"PRBL", @version, @iblt, @phash2x2, 0, sum::32, content::binary>>
  end

  def encode(%BinaryFuse{} = filter) do
    content = BinaryFuse.to_bytes(filter)
    sum = checksum({@binary_fuse, 0}, content)
    <<"PRBL", @version, @binary_fuse, @phash2x2, 0, sum::32, content::binary>>
  end

  @doc """
  Decodes a sketch. Never raises.

  Errors are `:unsupported_version` for a format this release does not know,
  `:corrupt` when the content does not match its checksum or is not a valid
  sketch, and `:invalid` for anything else.
  """
  @spec decode(term()) :: {:ok, sketch()} | {:error, reason()}
  def decode(<<"PRBL", @version, @hll, @phash2x2, p, sum::32, registers::binary>>)
      when p >= 4 and p <= 16 and byte_size(registers) == bsl(1, p) do
    hll = %HLL{precision: p, registers: registers}

    if checksum({@hll, p}, registers) == sum and HLL.valid?(hll),
      do: {:ok, hll},
      else: {:error, :corrupt}
  end

  def decode(<<"PRBL", @version, @bloom, @phash2x2, hashes, sum::32, words::binary>>)
      when hashes >= 1 and hashes <= @max_hashes and byte_size(words) >= @block_bytes and
             byte_size(words) <= @max_blocks * @block_bytes and
             rem(byte_size(words), @block_bytes) == 0 do
    if checksum({@bloom, hashes}, words) == sum,
      do: {:ok, Bloom.from_bytes(div(byte_size(words), @block_bytes), hashes, words)},
      else: {:error, :corrupt}
  end

  def decode(<<"PRBL", @version, @count_min, @phash2x2, depth, sum::32, words::binary>>)
      when depth >= 1 and depth <= @max_depth and byte_size(words) >= @block_bytes and
             byte_size(words) <= @max_blocks * @block_bytes and
             rem(byte_size(words), @block_bytes * depth) == 0 do
    if checksum({@count_min, depth}, words) == sum,
      do: {:ok, CountMin.from_bytes(div(byte_size(words), @block_bytes * depth), depth, words)},
      else: {:error, :corrupt}
  end

  def decode(<<"PRBL", @version, @min_hash, @phash2x2, 0, sum::32, words::binary>>)
      when byte_size(words) >= @block_bytes and
             byte_size(words) <= div(@max_slots, 16) * @block_bytes and
             rem(byte_size(words), @block_bytes) == 0 do
    if checksum({@min_hash, 0}, words) == sum,
      do: {:ok, MinHash.from_bytes(div(byte_size(words), @block_bytes), words)},
      else: {:error, :corrupt}
  end

  def decode(<<"PRBL", @version, @misra_gries, @no_hash, 0, sum::32, content::binary>>) do
    if checksum({@misra_gries, 0}, content) == sum,
      do: sketch_or_corrupt(MisraGries.from_bytes(content)),
      else: {:error, :corrupt}
  end

  def decode(<<"PRBL", @version, @reservoir, @no_hash, 0, sum::32, content::binary>>) do
    if checksum({@reservoir, 0}, content) == sum,
      do: sketch_or_corrupt(Reservoir.from_bytes(content)),
      else: {:error, :corrupt}
  end

  def decode(<<"PRBL", @version, @kll, @no_hash, 0, sum::32, content::binary>>) do
    if checksum({@kll, 0}, content) == sum,
      do: sketch_or_corrupt(KLL.from_bytes(content)),
      else: {:error, :corrupt}
  end

  def decode(<<"PRBL", @version, @iblt, @phash2x2, 0, sum::32, content::binary>>) do
    if checksum({@iblt, 0}, content) == sum,
      do: sketch_or_corrupt(IBLT.from_bytes(content)),
      else: {:error, :corrupt}
  end

  def decode(<<"PRBL", @version, @binary_fuse, @phash2x2, 0, sum::32, content::binary>>) do
    if checksum({@binary_fuse, 0}, content) == sum,
      do: sketch_or_corrupt(BinaryFuse.from_bytes(content)),
      else: {:error, :corrupt}
  end

  def decode(<<"PRBL", version, _::binary>>) when version != @version,
    do: {:error, :unsupported_version}

  def decode(<<"PRBL", _::binary>>), do: {:error, :corrupt}
  def decode(_), do: {:error, :invalid}

  defp sketch_or_corrupt({:ok, sketch}), do: {:ok, sketch}
  defp sketch_or_corrupt(:error), do: {:error, :corrupt}

  defp checksum(sketch, content), do: :erlang.phash2({sketch, content}, @range)
end
