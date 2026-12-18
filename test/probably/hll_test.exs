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

  # Hashes have 58 bits, so a register goes up to 59 - precision, and near 2 ** 58
  # items many registers are there, which the estimate must allow for. No test can
  # add that many items, so registers are drawn as they would be: at most k when none
  # of the items in a register, `n / m` on average, got a rank above k, which happens
  # with a chance of exp(-n / m / 2 ** k).
  test "the error stays as small near the top of the hash range" do
    :rand.seed(:exsss, {1, 2, 3})
    precision = 12
    m = 2 ** precision
    highest = 59 - precision

    for n <- [2 ** 56, 2 ** 58] do
      errors =
        for _ <- 1..100 do
          registers =
            for _ <- 1..m, into: <<>> do
              most = n / m / -:math.log(:rand.uniform_real())
              <<if(most <= 1, do: 0, else: min(ceil(:math.log2(most)), highest))>>
            end

          sketch = %HLL{precision: precision, registers: registers}
          assert HLL.valid?(sketch)
          (HLL.estimate(sketch) - n) / n
        end

      expected = 1.04 / :math.sqrt(m)
      rms = :math.sqrt(Enum.sum(Enum.map(errors, &(&1 * &1))) / 100)
      bias = Enum.sum(errors) / 100

      assert rms < expected * 1.35, "rms #{rms} for n=#{n}, expected #{expected}"
      assert abs(bias) < expected * 0.5, "bias #{bias} for n=#{n}"
    end
  end

  test "add_hash takes hashes in 0..2**58 - 1, as add makes them" do
    for item <- [0, "a", {:user, 1}] do
      assert HLL.add_hash(HLL.new(), Hash.hash(item)) === HLL.add(HLL.new(), item)
    end

    # The low bits pick the register. It keeps the number of zeros that the rest of
    # the hash starts with, plus one.
    sketch = HLL.new(4)
    last = HLL.add_hash(sketch, 2 ** 58 - 1)
    assert last.registers == :binary.copy(<<0>>, 15) <> <<1>>
    assert :binary.at(HLL.add_hash(sketch, 2 ** 57).registers, 0) == 54

    # When the rest is all zeros, the register gets the highest rank there is.
    top = HLL.add_hash(sketch, 0)
    assert top.registers == <<55>> <> :binary.copy(<<0>>, 15)
    assert HLL.valid?(top)
    assert HLL.estimate(top) == 1
    assert Codec.decode(Codec.encode(top)) == {:ok, top}

    for hash <- [-1, 2 ** 58, 1.0, "1"] do
      assert_raise FunctionClauseError, fn -> HLL.add_hash(sketch, Enum.at([hash], 0)) end
    end
  end

  test "precisions are checked" do
    for precision <- [3, 17, 14.0, nil] do
      assert_raise FunctionClauseError, fn -> HLL.new(Enum.at([precision], 0)) end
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
