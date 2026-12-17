defmodule Probably.Item do
  # Items of the sketches that keep the items themselves, rather than a hash: an
  # integer of at most 64 bits, or a binary of at most 65,535 bytes.
  #
  # Only these can be read back safely. Decoding arbitrary terms would let a stored
  # value create atoms.
  @moduledoc false

  @typedoc "An integer of at most 64 bits, or a binary of at most 65,535 bytes."
  @type t :: integer() | binary()

  @max_bytes 65_535
  @offset 2 ** 63

  defguard is_item(item)
           when (is_integer(item) and item >= -@offset and item < @offset) or
                  (is_binary(item) and byte_size(item) <= @max_bytes)

  @doc """
  Appends items to a binary, each with a number of at most 64 bits.

  An item is a byte 0 and the integer plus `2 ** 63` in 8 bytes, or a byte 1, the
  number of bytes of a binary in 2 bytes, and the binary. Its number follows in 8
  bytes.
  """
  @spec write([{t(), non_neg_integer()}], binary()) :: binary()
  def write([{item, number} | entries], bytes) when is_integer(item),
    do: write(entries, <<bytes::binary, 0, item + @offset::64, number::64>>)

  def write([{item, number} | entries], bytes) when is_binary(item),
    do: write(entries, <<bytes::binary, 1, byte_size(item)::16, item::binary, number::64>>)

  def write([], bytes), do: bytes

  @doc """
  Reads what `write/2` wrote, in reverse order and before `entries`.

  Returns `:error` when the bytes are anything else.
  """
  @spec read(binary(), [{t(), non_neg_integer()}]) :: [{t(), non_neg_integer()}] | :error
  def read(<<0, item::64, number::64, rest::binary>>, entries),
    do: read(rest, [{item - @offset, number} | entries])

  def read(<<1, bytes::16, item::binary-size(bytes), number::64, rest::binary>>, entries),
    do: read(rest, [{item, number} | entries])

  def read(<<>>, entries), do: entries
  def read(_, _entries), do: :error
end
