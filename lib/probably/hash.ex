defmodule Probably.Hash do
  @moduledoc """
  Turns any term into the 58-bit hash that sketches consume.

  For most sketches this is the only place they see your data. Everything after it
  works on integers, so the laws proven about them do not depend on which hash
  function is used here. Sketches that keep the items themselves say so.

  The hash joins two `:erlang.phash2/2` calls: 32 bits of one, and the lowest 26
  bits of a second one that is salted. A single call gives at most 32 bits, which
  starts to collide after tens of thousands of items. 58 bits still fit in a small
  integer on the 64-bit BEAM, so hashing never allocates a bignum.

  For strings that differ in a few bytes, such as `"1797209"` and `"2797309"`, both
  calls can give values that are close together, and only their lowest bits tell
  them apart. Those are the bits the second call gives.

  `phash2` gives the same result on every node, architecture and OTP release,
  which is what makes it safe to store sketches and merge them later.

  ## Atoms

  `phash2` does not mix the hash of an atom, so similar atoms get similar hashes,
  which sketches cannot cope with. Atoms are therefore hashed by their name, as a
  string. They still differ from the string itself.

  That does not reach atoms inside other terms, such as `{:event, :login}`. Those
  are mixed, but two atoms can have the same hash to begin with: it happens to
  about 1 in 700 of 20,000 short English words. If items differ only in such an
  atom and there are thousands of them, use strings.
  """

  import Bitwise

  @bits 58
  @range 4_294_967_296
  @low_range 67_108_864

  @doc "The number of bits in a hash."
  @spec bits() :: pos_integer()
  def bits, do: @bits

  @doc """
  Hashes a term to an integer in `0..2**58 - 1`.

  Terms are told apart as `===` does, so `1` and `1.0` are different items. There
  are two exceptions: `0.0` and `-0.0` hash the same, and so do an atom and
  `{:probably_atom, name}`, which is how atoms are hashed.
  """
  @spec hash(term()) :: non_neg_integer()
  def hash(atom) when is_atom(atom), do: mix({:probably_atom, Atom.to_string(atom)})
  def hash(term), do: mix(term)

  defp mix(term) do
    bor(
      bsl(:erlang.phash2(term, @range), 26),
      :erlang.phash2({:probably, term}, @low_range)
    )
  end
end
