defmodule Probably.HashTest do
  use ExUnit.Case, async: true
  import Bitwise

  alias Probably.{Bloom, Hash, HLL, MinHash}

  # Sketches take slots, ranks and seeds from different bits, so all must be random.
  test "every bit is set half of the time, whatever the items are" do
    for {kind, item} <- [
          integers: & &1,
          floats: &(&1 / 8),
          strings: &"user-#{&1}",
          atoms: &:"user_#{&1}",
          short_atoms: &:"#{Integer.to_string(&1, 36)}",
          tuples: &{:user, &1},
          maps: &%{id: &1}
        ] do
      hashes = for i <- 1..20_000, do: Hash.hash(item.(i))

      for bit <- 0..(Hash.bits() - 1) do
        share = Enum.count(hashes, &((&1 >>> bit &&& 1) == 1)) / 20_000
        assert_in_delta share, 0.5, 0.02, "bit #{bit} of #{kind}"
      end
    end
  end

  # phash2 can give nearly the same value for strings that differ in a few bytes, and
  # it did for both calls, so that once its lowest bits were shifted away these pairs
  # had the same hash. A random 58-bit hash has none among millions of items.
  test "strings that phash2 nearly confuses get different hashes" do
    for {a, b} <- [
          {"1797209", "2797309"},
          {"1709604", "2709704"},
          {"1909624", "2909724"},
          {"1997229", "2997329"},
          {"1798209", "2798309"},
          {"1998229", "2998329"},
          {"509F6", "609F7"}
        ] do
      assert Hash.hash(a) != Hash.hash(b), "#{a} and #{b} have the same hash"
    end

    hashes = for n <- 1_700_000..2_999_999, do: Hash.hash(Integer.to_string(n))
    assert length(Enum.uniq(hashes)) == length(hashes)
  end

  test "an atom is not the string of its name" do
    for name <- ["a", "nil", "Elixir.Probably"] do
      assert Hash.hash(String.to_atom(name)) != Hash.hash(name)
    end
  end

  # Hashed like any other term, the filter was wrong for 10%, and the similarity was 0.08.
  test "sketches of atoms are as accurate as others" do
    :rand.seed(:exsss, {1, 2, 3})
    letters = fn length -> for(_ <- 1..length, into: "", do: <<Enum.random(?a..?z)>>) end
    short = for _ <- 1..15_000, uniq: true, do: String.to_atom(letters.(4))
    long = for _ <- 1..10_000, uniq: true, do: String.to_atom(letters.(12))

    {added, others} = Enum.split(short, 10_000)
    filter = Bloom.add_all(Bloom.new(10_000, 0.01), added)
    assert Enum.count(others, &Bloom.member?(filter, &1)) / length(others) < 0.015

    assert_in_delta HLL.estimate(HLL.add_all(HLL.new(), short)) / length(short), 1, 0.03

    {mine, yours} = Enum.split(long, 5_000)
    left = MinHash.add_all(MinHash.new(4_096), added ++ mine)
    right = MinHash.add_all(MinHash.new(4_096), added ++ yours)
    assert_in_delta MinHash.similarity(left, right), 0.5, 0.04
  end
end
