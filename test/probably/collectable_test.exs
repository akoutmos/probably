defmodule Probably.CollectableTest do
  use ExUnit.Case, async: true

  alias Probably.{Bloom, CountMin, HLL, IBLT, KLL, MinHash, MisraGries, Reservoir}

  # When the enumerable raises, Enum.into tells the sketch to halt, and then raises
  # the error again. A sketch that could not halt would raise another one instead.
  test "an error while collecting is raised as it was" do
    items = Stream.map([1, 2, 3], fn n -> if n == 3, do: raise("stopped"), else: n end)

    for empty <- [
          HLL.new(4),
          Bloom.new(10),
          CountMin.new(),
          MinHash.new(16),
          MisraGries.new(8),
          Reservoir.new(8),
          KLL.new(64),
          IBLT.new(4)
        ] do
      assert_raise RuntimeError, "stopped", fn -> Enum.into(items, empty) end
    end
  end
end
