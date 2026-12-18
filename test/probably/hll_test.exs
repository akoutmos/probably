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
      assert inspect(full) == "#Probably.HLL<precision: #{precision}, estimate: #{2 ** 58}>"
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

  # The low bits of a hash choose the register, which keeps one more than the number of
  # zeros at the end of the other bits. With none of them set, that is 59 - precision.
  test "registers keep the rank of a hash" do
    for {precision, hash, index, rank} <- [
          {4, 0b1_0011, 0b0011, 1},
          {4, 0b1000_0101, 0b0101, 4},
          {4, 2, 2, 55},
          {4, 2 ** 58 - 1, 15, 1},
          {16, 2 ** 57, 0, 42},
          {16, 7, 7, 43}
        ] do
      registers = HLL.add_hash(HLL.new(precision), hash).registers

      expected =
        for i <- 0..(2 ** precision - 1), into: "", do: <<if(i == index, do: rank, else: 0)>>

      assert registers == expected, "hash #{hash} at precision #{precision}"
    end
  end

  # Ertl's estimator, written as the sum in the paper: m * sigma(C_0 / m), plus C_k / 2 ** k
  # for every rank k up to q = 58 - precision, plus m * tau(1 - C_(q + 1) / m) / 2 ** q.
  # Registers at the highest ranks only happen with hashes chosen to get there.
  test "the estimate is the one of the paper, for registers of any rank" do
    sigma = fn x -> x + Enum.sum(for k <- 1..80, do: x ** (2 ** k) * 2 ** (k - 1)) end

    tau = fn x ->
      (1 - x - Enum.sum(for k <- 1..80, do: (1 - x ** (2 ** -k)) ** 2 * 2 ** -k)) / 3
    end

    for precision <- [4, 10, 16],
        top = 59 - precision,
        pattern <- [
          <<0, 0, 0, 0, 0, 0, 0, 1>>,
          <<0, 3>>,
          <<5>>,
          <<top - 1>>,
          <<top, top - 1>>,
          <<top, top, top, 0>>,
          <<1, 2, 3, 4, 7, 9, 20, top>>
        ] do
      m = 2 ** precision
      registers = :binary.copy(pattern, div(m, byte_size(pattern)))
      counts = Enum.frequencies(:binary.bin_to_list(registers))
      count = &Map.get(counts, &1, 0)

      z =
        m * sigma.(count.(0) / m) + Enum.sum(for k <- 1..(top - 1), do: count.(k) * 2 ** -k) +
          m * tau.(1 - count.(top) / m) * 2 ** -(top - 1)

      expected = m * m / (2 * :math.log(2) * z)
      estimate = HLL.estimate(%HLL{precision: precision, registers: registers})
      assert abs(estimate - expected) <= 0.5 + 1.0e-9 * expected, "#{inspect(pattern)} at #{m}"
    end
  end

  test "sizes and hashes are checked" do
    for precision <- [3, 17, 14.0, nil] do
      assert_raise FunctionClauseError, fn -> HLL.new(Enum.at([precision], 0)) end
    end

    assert byte_size(HLL.new(4).registers) == 16
    assert byte_size(HLL.new(16).registers) == 65_536

    for hash <- [-1, 2 ** 58, 1.0, nil] do
      assert_raise FunctionClauseError, fn -> HLL.add_hash(HLL.new(4), Enum.at([hash], 0)) end
    end
  end

  test "malformed sketches are not valid" do
    sketch = HLL.add_all(HLL.new(4), Enum.to_list(1..10))
    assert HLL.valid?(sketch)
    assert HLL.valid?(%{sketch | registers: :binary.copy(<<55>>, 16)})

    for change <- [
          %{precision: 3},
          %{precision: 5},
          %{precision: 17},
          %{precision: 4.0},
          %{registers: nil},
          %{registers: :binary.copy(<<0>>, 15)},
          %{registers: :binary.copy(<<0>>, 17)},
          %{registers: :binary.copy(<<0>>, 15) <> <<56>>},
          %{registers: <<56>> <> :binary.copy(<<0>>, 15)},
          %{registers: Enum.to_list(1..16)}
        ] do
      refute HLL.valid?(Map.merge(sketch, change)), inspect(change)
    end

    refute HLL.valid?(nil)
    refute HLL.valid?(Map.from_struct(sketch))
  end

  # Merging is proven, but only for what Elixir 1.20 compiles.
  test "merging keeps the higher of two registers, for every precision" do
    :rand.seed(:exsss, {1, 2, 3})

    for precision <- 4..16 do
      ranks = fn -> for _ <- 1..(2 ** precision), do: :rand.uniform(60 - precision) - 1 end
      sketch = &%HLL{precision: precision, registers: :binary.list_to_bin(&1)}
      {left, right} = {ranks.(), ranks.()}

      merged = HLL.merge(sketch.(left), sketch.(right))
      assert merged == sketch.(Enum.zip_with(left, right, &max/2))
      assert HLL.valid?(merged)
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
             213_119_731_319_293_648,
             106_649_235_897_986_818,
             135_640_030_006_574_251,
             95_698_762_711_791_551,
             211_712_551_891_193_205
           ]

    assert Base.encode16(Codec.encode(HLL.add_all(HLL.new(4), ["a", "b", "c"]))) ==
             "5052424C01010104D72E349500000500010000000000000100000000"
  end

  test "decode tells apart what went wrong" do
    <<magic::binary-size(4), _version, rest::binary>> = encoded = Codec.encode(HLL.new(4))
    assert Codec.decode(<<magic::binary, 2, rest::binary>>) == {:error, :unsupported_version}
    assert Codec.decode(binary_part(encoded, 0, 20)) == {:error, :corrupt}
    assert Codec.decode("nonsense") == {:error, :invalid}
    assert Codec.decode(nil) == {:error, :invalid}
  end

  # With a checksum that fits, so that it is the content that must be refused.
  test "content that is not a valid sketch is refused" do
    decode = fn precision, registers ->
      sum = :erlang.phash2({{1, precision}, registers}, 4_294_967_296)
      Codec.decode(<<"PRBL", 1, 1, 1, precision, sum::32, registers::binary>>)
    end

    assert decode.(4, :binary.copy(<<55>>, 16)) ==
             {:ok, %HLL{precision: 4, registers: :binary.copy(<<55>>, 16)}}

    for {precision, registers} <- [
          # a rank above the highest there can be
          {4, :binary.copy(<<0>>, 15) <> <<56>>},
          {16, <<44>> <> :binary.copy(<<0>>, 65_535)},
          # precisions there are not, and registers that do not fit the precision
          {3, :binary.copy(<<0>>, 8)},
          {17, :binary.copy(<<0>>, 131_072)},
          {4, :binary.copy(<<0>>, 15)},
          {4, :binary.copy(<<0>>, 17)}
        ] do
      assert decode.(precision, registers) == {:error, :corrupt}
    end
  end

  test "any single flipped bit is noticed" do
    encoded = Codec.encode(HLL.add_all(HLL.new(6), Enum.to_list(1..100)))

    for i <- 0..(byte_size(encoded) - 1), bit <- 0..7 do
      corrupted = Bitwise.bxor(:binary.at(encoded, i), Bitwise.bsl(1, bit))
      rest = binary_part(encoded, i + 1, byte_size(encoded) - i - 1)
      assert {:error, _} = Codec.decode(binary_part(encoded, 0, i) <> <<corrupted>> <> rest)
    end
  end
end
