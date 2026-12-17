defmodule Probably.Codec do
  @moduledoc """
  The binary format sketches are stored and sent in.

  | Bytes | Content |
  |---|---|
  | 4 | `"PRBL"` |
  | 1 | format version, currently 1 |
  | 1 | sketch: 1 is `Probably.HLL`, 2 `Probably.Bloom`, 3 `Probably.CountMin`, 4 `Probably.MinHash` |
  | 1 | hash: 1 is `Probably.Hash` |
  | 1 | parameter of the sketch |
  | 4 | checksum, big-endian |
  | rest | content of the sketch |

  | Sketch | Parameter | Content |
  |---|---|---|
  | `Probably.HLL` | precision | registers, one byte each |
  | `Probably.Bloom` | bits per item | blocks of 112 bytes, as 16 big-endian words of 56 bits |
  | `Probably.CountMin` | depth | counters row by row, as big-endian words of 56 bits |
  | `Probably.MinHash` | none, so 0 | slots, as big-endian words of 56 bits |

  The checksum is of the parameter and the content. From `Probably.CountMin` on it
  is of the number of the sketch too, as their contents look alike. Give any
  further sketch the same.

  Two properties are proven for every input in `test/laws/codec_test.exs`:
  decoding an encoded sketch returns the same sketch, and decoding any term at
  all returns either a valid sketch or an error, without ever raising.

  A stored sketch outlives the code that wrote it. Never change what a version
  means: add a new one and keep decoding the old.
  """

  import Bitwise
  alias Probably.{Bloom, CountMin, HLL, MinHash}

  @version 1
  @hll 1
  @bloom 2
  @count_min 3
  @min_hash 4
  @phash2x2 1
  @range 4_294_967_296

  @block_bytes 112
  @max_blocks 33_554_432
  @max_hashes 32
  @max_depth 32
  @max_slots 65_536

  @type sketch :: HLL.t() | Bloom.t() | CountMin.t() | MinHash.t()
  @type reason :: :invalid | :corrupt | :unsupported_version

  @doc "Encodes a sketch."
  @spec encode(sketch()) :: binary()
  def encode(%HLL{precision: p, registers: registers}) do
    <<"PRBL", @version, @hll, @phash2x2, p, checksum(p, registers)::32, registers::binary>>
  end

  def encode(%Bloom{hashes: hashes} = bloom) do
    words = Bloom.to_bytes(bloom)
    <<"PRBL", @version, @bloom, @phash2x2, hashes, checksum(hashes, words)::32, words::binary>>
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

    if checksum(p, registers) == sum and HLL.valid?(hll),
      do: {:ok, hll},
      else: {:error, :corrupt}
  end

  def decode(<<"PRBL", @version, @bloom, @phash2x2, hashes, sum::32, words::binary>>)
      when hashes >= 1 and hashes <= @max_hashes and byte_size(words) >= @block_bytes and
             byte_size(words) <= @max_blocks * @block_bytes and
             rem(byte_size(words), @block_bytes) == 0 do
    if checksum(hashes, words) == sum,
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

  def decode(<<"PRBL", version, _::binary>>) when version != @version,
    do: {:error, :unsupported_version}

  def decode(<<"PRBL", _::binary>>), do: {:error, :corrupt}
  def decode(_), do: {:error, :invalid}

  defp checksum(parameter, content), do: :erlang.phash2({parameter, content}, @range)
end
