defmodule Probably.Codec do
  @moduledoc """
  The binary format sketches are stored and sent in.

  | Bytes | Content |
  |---|---|
  | 4 | `"PRBL"` |
  | 1 | format version, currently 1 |
  | 1 | sketch: 1 is `Probably.HLL` |
  | 1 | hash: 1 is `Probably.Hash` |
  | 1 | precision |
  | 4 | checksum of the precision and registers, big-endian |
  | rest | registers, one byte each |

  Two properties are proven for every input in `test/laws/hll_test.exs`:
  decoding an encoded sketch returns the same sketch, and decoding any term at
  all returns either a valid sketch or an error, without ever raising.

  A stored sketch outlives the code that wrote it. Never change what a version
  means: add a new one and keep decoding the old.
  """

  import Bitwise
  alias Probably.HLL

  @version 1
  @hll 1
  @phash2x2 1
  @range 4_294_967_296

  @type reason :: :invalid | :corrupt | :unsupported_version

  @doc "Encodes a sketch."
  @spec encode(HLL.t()) :: binary()
  def encode(%HLL{precision: p, registers: registers}) do
    <<"PRBL", @version, @hll, @phash2x2, p, checksum(p, registers)::32, registers::binary>>
  end

  @doc """
  Decodes a sketch. Never raises.

  Errors are `:unsupported_version` for a format this release does not know,
  `:corrupt` when the content does not match its checksum or is not a valid
  sketch, and `:invalid` for anything else.
  """
  @spec decode(term()) :: {:ok, HLL.t()} | {:error, reason()}
  def decode(<<"PRBL", @version, @hll, @phash2x2, p, sum::32, registers::binary>>)
      when p >= 4 and p <= 16 and byte_size(registers) == bsl(1, p) do
    hll = %HLL{precision: p, registers: registers}

    if checksum(p, registers) == sum and HLL.valid?(hll),
      do: {:ok, hll},
      else: {:error, :corrupt}
  end

  def decode(<<"PRBL", version, _::binary>>) when version != @version,
    do: {:error, :unsupported_version}

  def decode(<<"PRBL", _::binary>>), do: {:error, :corrupt}
  def decode(_), do: {:error, :invalid}

  defp checksum(precision, registers), do: :erlang.phash2({precision, registers}, @range)
end
