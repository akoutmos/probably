defmodule Probably.Hash do
  @moduledoc """
  Turns any term into the 58-bit hash that sketches consume.

  Hashing is the only place a sketch sees your data. Everything after it works
  on integers, so the laws proven about a sketch do not depend on which hash
  function is used here.

  The hash joins two `:erlang.phash2/2` calls, the second one salted. A single
  call gives at most 32 bits, which starts to collide after tens of thousands of
  items. 58 bits is the most that stays a small integer on the 64-bit BEAM, so
  hashing never allocates a bignum.

  `phash2` gives the same result on every node, architecture and OTP release,
  which is what makes it safe to store sketches and merge them later.
  """

  import Bitwise

  @bits 58
  @range 4_294_967_296

  @doc "The number of bits in a hash."
  def bits, do: @bits

  @doc """
  Hashes a term to an integer in `0..2**58 - 1`.

  Terms are told apart as `===` does, so `1` and `1.0` are different items.
  """
  @spec hash(term()) :: non_neg_integer()
  def hash(term) do
    bor(
      bsl(:erlang.phash2(term, @range), 26),
      bsr(:erlang.phash2({:probably, term}, @range), 6)
    )
  end
end
