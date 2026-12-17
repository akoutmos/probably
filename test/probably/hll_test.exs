defmodule Probably.HLLTest do
  use ExUnit.Case, async: true
  doctest Probably.HLL

  alias Probably.{Codec, Hash, HLL}

  test "an empty sketch estimates zero" do
    assert HLL.estimate(HLL.new()) === 0
  end

  test "small counts are close to exact" do
    for n <- [1, 2, 10, 100] do
      assert_in_delta HLL.estimate(HLL.add_all(HLL.new(), Enum.to_list(1..n))),
                      n,
                      max(1, n * 0.03)
    end
  end

  # The estimate is a statement about random hashes, so it is measured rather
  # than proven: the root mean square error over many sketches of different
  # items, for several kinds of items, against the published 1.04 / sqrt(m).
  test "the error matches the theory across sizes" do
    kinds = [& &1, &"user-#{&1}", &{:user, &1}]

    for precision <- [8, 12], n <- [100, 3_000, 30_000] do
      errors =
        for trial <- 1..60 do
          kind = Enum.at(kinds, rem(trial, 3))
          first = trial * 1_000_000
          sketch = Enum.into(Stream.map(first..(first + n - 1), kind), HLL.new(precision))
          (HLL.estimate(sketch) - n) / n
        end

      expected = 1.04 / :math.sqrt(2 ** precision)
      rms = :math.sqrt(Enum.sum(Enum.map(errors, &(&1 * &1))) / 60)
      bias = Enum.sum(errors) / 60

      assert rms < expected * 1.35, "rms #{rms} for p=#{precision} n=#{n}, expected #{expected}"
      assert abs(bias) < expected * 0.5, "bias #{bias} for p=#{precision} n=#{n}"
    end
  end

  test "a sketch that cannot get fuller still has an estimate" do
    for precision <- 4..16 do
      full = %HLL{
        precision: precision,
        registers: :binary.copy(<<59 - precision>>, 2 ** precision)
      }

      assert HLL.valid?(full)
      assert HLL.estimate(full) == 2 ** 58
      assert inspect(full) =~ "estimate: "
    end
  end

  test "merging different precisions raises" do
    assert_raise ArgumentError, ~r/different precisions/, fn ->
      HLL.merge(HLL.new(4), HLL.new(5))
    end
  end

  test "inspect stays short" do
    assert inspect(Enum.into(["a", "b"], HLL.new())) ==
             "#Probably.HLL<precision: 14, estimate: 2>"
  end

  # Stored sketches depend on these exact values. If this test fails, existing
  # databases can no longer be read or merged: add a new format version instead.
  test "hashes and the binary format never change" do
    assert Enum.map([0, "a", :a, {1, [2.0]}, %{k: nil}], &Hash.hash/1) == [
             213_119_731_279_832_859,
             106_649_235_924_259_004,
             135_640_029_987_304_946,
             95_698_762_738_140_638,
             211_712_551_906_958_645
           ]

    assert Base.encode16(Codec.encode(HLL.add_all(HLL.new(4), ["a", "b", "c"]))) ==
             "5052424C01010104DAEB74FE00000000000000000000040001000400"
  end

  test "decode tells apart what went wrong" do
    <<magic::binary-size(4), _version, rest::binary>> = encoded = Codec.encode(HLL.new(4))
    assert Codec.decode(<<magic::binary, 2, rest::binary>>) == {:error, :unsupported_version}
    assert Codec.decode(binary_part(encoded, 0, 20)) == {:error, :corrupt}
    assert Codec.decode("nonsense") == {:error, :invalid}
    assert Codec.decode(nil) == {:error, :invalid}
  end

  test "any single corrupted byte is noticed" do
    encoded = Codec.encode(HLL.add_all(HLL.new(6), Enum.to_list(1..100)))

    for i <- 0..(byte_size(encoded) - 1) do
      corrupted = Bitwise.bxor(:binary.at(encoded, i), 1)
      rest = binary_part(encoded, i + 1, byte_size(encoded) - i - 1)
      assert {:error, _} = Codec.decode(binary_part(encoded, 0, i) <> <<corrupted>> <> rest)
    end
  end
end
