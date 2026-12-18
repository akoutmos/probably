# Compares ways to hold the bits of a Bloom filter. Run with:
#
#     mix run bench/bloom_representations.exs
#
# Every candidate stores the same number of items at the same size. "spread"
# filters put an item's bits anywhere, "blocked" ones put them all in one block.
# Hashing is done up front and is not part of the timings.
#
#     ITEMS=100000 mix run bench/bloom_representations.exs
#     ONLY=error mix run bench/bloom_representations.exs

defmodule Bench.Positions do
  @moduledoc false
  import Bitwise

  @half bsl(1, 29) - 1

  # Double hashing over the whole filter: k positions from one 58-bit hash.
  def spread(hash, m, k), do: spread(rem(band(hash, @half), m), rem(bsr(hash, 29), m), m, k)

  defp spread(_a, _b, _m, 0), do: []
  defp spread(a, b, m, k), do: [a | spread(wrap(a + b, m), b, m, k - 1)]

  # One block, then double hashing inside it. The step also grows (enhanced
  # double hashing), as plain steps overlap too often in a range this small.
  def blocked(hash, blocks, bits, k) do
    rest = div(hash, blocks)
    {rem(hash, blocks), inside(rem(rest, bits), rem(div(rest, bits), bits), bits, 1, k)}
  end

  defp inside(_a, _b, _bits, _i, 0), do: []

  defp inside(a, b, bits, i, k),
    do: [a | inside(wrap(a + b, bits), wrap(b + i, bits), bits, i + 1, k - 1)]

  defp wrap(x, m) when x >= m, do: x - m
  defp wrap(x, _m), do: x
end

defmodule Bench.Bytes do
  @moduledoc false
  # Bits in a binary.
  import Bitwise

  def set(bin, bit) do
    i = bsr(bit, 3)
    old = :binary.at(bin, i)

    case bor(old, bsl(1, band(bit, 7))) do
      ^old ->
        bin

      new ->
        j = i + 1

        # The explicit size matters: without it the runtime appends to a copy,
        # which over-allocates and moves even small blocks off the heap.
        <<binary_part(bin, 0, i)::binary-size(i), new,
          binary_part(bin, j, byte_size(bin) - j)::binary>>
    end
  end

  def set?(bin, bit), do: band(:binary.at(bin, bsr(bit, 3)), bsl(1, band(bit, 7))) != 0

  def set_all(bin, []), do: bin
  def set_all(bin, [bit | bits]), do: set_all(set(bin, bit), bits)

  def all_set?(_bin, []), do: true
  def all_set?(bin, [bit | bits]), do: set?(bin, bit) and all_set?(bin, bits)

  # Through integers: whole blocks at once, or 512 bits at a time.
  def merge(<<a::512>>, <<b::512>>), do: <<bor(a, b)::512>>
  def merge(<<a::2048>>, <<b::2048>>), do: <<bor(a, b)::2048>>
  def merge(<<a::8192>>, <<b::8192>>), do: <<bor(a, b)::8192>>
  def merge(a, b), do: merge(a, b, <<>>)

  defp merge(<<a::512, as::binary>>, <<b::512, bs::binary>>, acc),
    do: merge(as, bs, <<acc::binary, bor(a, b)::512>>)

  defp merge(<<a, as::binary>>, <<b, bs::binary>>, acc),
    do: merge(as, bs, <<acc::binary, bor(a, b)>>)

  defp merge(<<>>, <<>>, acc), do: acc
end

defmodule Bench.Flat do
  @moduledoc false
  # One binary. Every insert copies all of it.
  alias Bench.{Bytes, Positions}

  def new(m, k), do: {m, k, :binary.copy(<<0>>, div(m + 7, 8))}
  def add({m, k, bin}, hash), do: {m, k, Bytes.set_all(bin, Positions.spread(hash, m, k))}
  def member?({m, k, bin}, hash), do: Bytes.all_set?(bin, Positions.spread(hash, m, k))
  def merge({m, k, a}, {m, k, b}), do: {m, k, Bytes.merge(a, b)}
  def encode({_, _, bin}), do: bin
  def decode(bin, {m, k, _}), do: {m, k, bin}
end

defmodule Bench.FlatBatch do
  @moduledoc false
  # One binary, written in a single pass per batch: sort the positions, then copy.
  import Bitwise
  alias Bench.Positions

  def add_all({m, k, bin}, hashes) do
    bits = hashes |> positions(m, k, []) |> :lists.usort()
    {m, k, IO.iodata_to_binary(write(bits, bin, 0))}
  end

  defp positions([], _m, _k, acc), do: acc

  defp positions([hash | hashes], m, k, acc),
    do: positions(hashes, m, k, Positions.spread(hash, m, k) ++ acc)

  defp write([], bin, from), do: [binary_part(bin, from, byte_size(bin) - from)]

  defp write([bit | bits], bin, from) do
    i = bsr(bit, 3)
    {byte, bits} = byte(bits, i, bor(:binary.at(bin, i), bsl(1, band(bit, 7))))
    [binary_part(bin, from, i - from), byte | write(bits, bin, i + 1)]
  end

  defp byte([bit | bits], i, byte) when bsr(bit, 3) == i,
    do: byte(bits, i, bor(byte, bsl(1, band(bit, 7))))

  defp byte(bits, _i, byte), do: {byte, bits}
end

# Blocks of bytes, in a map or in OTP's array. Missing blocks are all zeros.
for {name, container} <- [{MapBlocks, :map}, {ArrayBlocks, :array}],
    {suffix, bytes} <- [{"64", 64}, {"256", 256}, {"1024", 1024}] do
  defmodule Module.concat(Bench, "#{inspect(name)}#{suffix}") do
    @moduledoc false
    alias Bench.{Bytes, Positions}

    @bytes bytes
    @bits bytes * 8
    @zero :binary.copy(<<0>>, bytes)

    def new(m, k), do: {div(m + @bits - 1, @bits), k, empty()}

    def add({n, k, c}, hash), do: {n, k, put_all(c, Positions.spread(hash, n * @bits, k))}
    def member?({n, k, c}, hash), do: has_all?(c, Positions.spread(hash, n * @bits, k))

    def add_blocked({n, k, c} = filter, hash) do
      {block, bits} = Positions.blocked(hash, n, @bits, k)
      old = fetch(c, block)

      case Bytes.set_all(old, bits) do
        ^old -> filter
        new -> {n, k, store(c, block, new)}
      end
    end

    def member_blocked?({n, k, c}, hash) do
      {block, bits} = Positions.blocked(hash, n, @bits, k)
      Bytes.all_set?(fetch(c, block), bits)
    end

    defp put_all(c, []), do: c

    defp put_all(c, [bit | bits]) do
      block = div(bit, @bits)
      old = fetch(c, block)

      case Bytes.set(old, rem(bit, @bits)) do
        ^old -> put_all(c, bits)
        new -> put_all(store(c, block, new), bits)
      end
    end

    defp has_all?(_c, []), do: true

    defp has_all?(c, [bit | bits]),
      do: Bytes.set?(fetch(c, div(bit, @bits)), rem(bit, @bits)) and has_all?(c, bits)

    def encode({n, _, c}), do: for(i <- 0..(n - 1), into: <<>>, do: fetch(c, i))

    def decode(bin, {n, k, _}) do
      blocks = for <<block::binary-size(@bytes) <- bin>>, do: :binary.copy(block)
      {n, k, from_blocks(blocks)}
    end

    if container == :map do
      defp empty, do: %{}
      defp fetch(c, i), do: :maps.get(i, c, @zero)
      defp store(c, i, block), do: :maps.put(i, block, c)
      defp from_blocks(blocks), do: blocks |> Enum.with_index(&{&2, &1}) |> :maps.from_list()

      def merge({n, k, a}, {n, k, b}),
        do: {n, k, :maps.merge_with(fn _, x, y -> Bytes.merge(x, y) end, a, b)}
    else
      defp empty, do: :array.new(default: @zero)
      defp fetch(c, i), do: :array.get(i, c)
      defp store(c, i, block), do: :array.set(i, block, c)
      defp from_blocks(blocks), do: :array.from_list(blocks, @zero)

      def merge({n, k, a}, {n, k, b}) do
        c = :array.sparse_foldl(fn i, x, c -> store(c, i, Bytes.merge(x, fetch(c, i))) end, b, a)
        {n, k, c}
      end
    end
  end
end

# 56-bit words, held as small integers.
defmodule Bench.ArrayWords do
  @moduledoc false
  import Bitwise
  alias Bench.Positions

  def new(m, k), do: {div(m + 55, 56), k, :array.new(default: 0)}
  def add({n, k, c}, hash), do: {n, k, put_all(c, Positions.spread(hash, n * 56, k))}
  def member?({n, k, c}, hash), do: has_all?(c, Positions.spread(hash, n * 56, k))

  defp put_all(c, []), do: c

  defp put_all(c, [bit | bits]) do
    i = div(bit, 56)
    old = :array.get(i, c)

    case bor(old, bsl(1, rem(bit, 56))) do
      ^old -> put_all(c, bits)
      new -> put_all(:array.set(i, new, c), bits)
    end
  end

  defp has_all?(_c, []), do: true

  defp has_all?(c, [bit | bits]),
    do: band(bsr(:array.get(div(bit, 56), c), rem(bit, 56)), 1) == 1 and has_all?(c, bits)

  def merge({n, k, a}, {n, k, b}),
    do:
      {n, k,
       :array.sparse_foldl(fn i, x, c -> :array.set(i, bor(x, :array.get(i, c)), c) end, b, a)}

  def encode({n, _, c}), do: for(i <- 0..(n - 1), into: <<>>, do: <<:array.get(i, c)::56>>)

  def decode(bin, {n, k, _}),
    do: {n, k, :array.from_list(for(<<word::56 <- bin>>, do: word), 0)}
end

# The same words in a tree of tuples, at most 2 ** `r` wide, with every leaf
# at the same depth. The empty parts of a new filter are shared. A leaf is 16 words, which is
# also the block (896 bits) when blocked.
for r <- [4, 5, 6] do
  defmodule Module.concat(Bench, "Tree#{Bitwise.bsl(1, r)}") do
    @moduledoc false
    import Bitwise
    alias Bench.Positions

    @r r
    @mask bsl(1, r) - 1
    @leaf 16
    @bits 16 * 56

    def new(m, k) do
      blocks = div(m + @bits - 1, @bits)
      shift = shift(blocks, 0)
      {blocks, k, shift, node(blocks, shift, Tuple.duplicate(0, @leaf))}
    end

    defp shift(blocks, s) when bsl(1, s + @r) >= blocks, do: s
    defp shift(blocks, s), do: shift(blocks, s + @r)

    # A node over `n` leaves, as wide as it needs to be.
    defp node(n, 0, leaf), do: Tuple.duplicate(leaf, n)

    defp node(n, s, leaf) do
      whole = List.duplicate(node(bsl(1, s), s - @r, leaf), bsr(n, s))

      case band(n, bsl(1, s) - 1) do
        0 -> List.to_tuple(whole)
        rest -> List.to_tuple(whole ++ [node(rest, s - @r, leaf)])
      end
    end

    def add({n, k, s, t}, hash),
      do: {n, k, s, put_all(t, s, Positions.spread(hash, n * @bits, k))}

    def member?({n, k, s, t}, hash), do: has_all?(t, s, Positions.spread(hash, n * @bits, k))

    def add_blocked({n, k, s, t} = filter, hash) do
      {block, bits} = Positions.blocked(hash, n, @bits, k)
      old = fetch(t, s, block)

      case set_all(old, bits) do
        ^old -> filter
        new -> {n, k, s, store(t, s, block, new)}
      end
    end

    def member_blocked?({n, k, s, t}, hash) do
      {block, bits} = Positions.blocked(hash, n, @bits, k)
      all_set?(fetch(t, s, block), bits)
    end

    defp fetch(t, 0, i), do: elem(t, band(i, @mask))
    defp fetch(t, s, i), do: fetch(elem(t, band(bsr(i, s), @mask)), s - @r, i)

    defp store(t, 0, i, leaf), do: put_elem(t, band(i, @mask), leaf)

    defp store(t, s, i, leaf) do
      at = band(bsr(i, s), @mask)
      put_elem(t, at, store(elem(t, at), s - @r, i, leaf))
    end

    defp set(leaf, bit) do
      i = div(bit, 56)
      old = elem(leaf, i)

      case bor(old, bsl(1, rem(bit, 56))) do
        ^old -> leaf
        new -> put_elem(leaf, i, new)
      end
    end

    defp set?(leaf, bit), do: band(bsr(elem(leaf, div(bit, 56)), rem(bit, 56)), 1) == 1

    defp set_all(leaf, []), do: leaf
    defp set_all(leaf, [bit | bits]), do: set_all(set(leaf, bit), bits)

    defp all_set?(_leaf, []), do: true
    defp all_set?(leaf, [bit | bits]), do: set?(leaf, bit) and all_set?(leaf, bits)

    defp put_all(t, _s, []), do: t

    defp put_all(t, s, [bit | bits]) do
      block = div(bit, @bits)
      old = fetch(t, s, block)

      case set(old, rem(bit, @bits)) do
        ^old -> put_all(t, s, bits)
        new -> put_all(store(t, s, block, new), s, bits)
      end
    end

    defp has_all?(_t, _s, []), do: true

    defp has_all?(t, s, [bit | bits]),
      do: set?(fetch(t, s, div(bit, @bits)), rem(bit, @bits)) and has_all?(t, s, bits)

    def merge({n, k, s, a}, {n, k, s, b}), do: {n, k, s, merge_node(a, b)}

    defp merge_node(same, same) when is_integer(same), do: same
    defp merge_node(a, b) when is_integer(a), do: bor(a, b)

    defp merge_node(a, b),
      do: List.to_tuple(merge_lists(Tuple.to_list(a), Tuple.to_list(b)))

    defp merge_lists([a | as], [b | bs]), do: [merge_node(a, b) | merge_lists(as, bs)]
    defp merge_lists([], []), do: []

    def encode({n, _, s, t}),
      do: for(i <- 0..(n - 1), into: <<>>, do: leaf_bytes(Tuple.to_list(fetch(t, s, i)), <<>>))

    defp leaf_bytes([], acc), do: acc
    defp leaf_bytes([word | words], acc), do: leaf_bytes(words, <<acc::binary, word::56>>)

    def decode(bin, {n, k, s, _}) do
      leaves = for <<leaf::binary-size(@leaf * 7) <- bin>>, do: leaf_words(leaf)
      {n, k, s, build(leaves, s)}
    end

    defp leaf_words(leaf), do: List.to_tuple(for <<word::56 <- leaf>>, do: word)

    defp build(nodes, s) do
      parents = nodes |> Enum.chunk_every(@mask + 1) |> Enum.map(&List.to_tuple/1)
      if s == 0, do: hd(parents), else: build(parents, s - @r)
    end
  end
end

defmodule Bench.Run do
  @moduledoc false

  def candidates do
    trees = [Bench.Tree16, Bench.Tree32, Bench.Tree64]
    maps = [Bench.MapBlocks64, Bench.MapBlocks256, Bench.MapBlocks1024]
    arrays = [Bench.ArrayBlocks64, Bench.ArrayBlocks256, Bench.ArrayBlocks1024]

    [{"spread", Bench.Flat}] ++
      Enum.map(maps ++ arrays ++ [Bench.ArrayWords] ++ trees, &{"spread", &1}) ++
      Enum.map(
        [hd(maps), Enum.at(maps, 1), hd(arrays), Enum.at(arrays, 1)] ++ trees,
        &{"blocked", &1}
      )
  end

  def main(items) do
    k = 7
    m = ceil(-items * :math.log(0.01) / :math.pow(:math.log(2), 2))
    hashes = hashes(1, items)
    misses = hashes(items + 1, 2 * items)
    other = hashes(div(items, 2), div(items, 2) + items)

    IO.puts("#{items} items, #{m} bits (#{div(m, 8)} bytes), k = #{k}")
    IO.puts("OTP #{System.otp_release()}, Elixir #{System.version()}\n")

    header =
      ~w[candidate add(ns) hit(ns) miss(ns) merge(ms) enc(ms) dec(ms) copy(ms) full(KB) empty(KB) fpr(%)]

    row(["layout" | header])

    for {layout, module} <- candidates() do
      row([layout | measure(layout, module, m, k, hashes, misses, other)])
    end

    batches(m, k, hashes, misses)
  end

  defp hashes(from, to), do: Enum.map(from..to, &Probably.Hash.hash/1)

  defp measure(layout, module, m, k, hashes, misses, other) do
    add = if layout == "spread", do: &module.add/2, else: &module.add_blocked/2
    member = if layout == "spread", do: &module.member?/2, else: &module.member_blocked?/2
    count = length(hashes)

    # Copying the whole filter per insert is too slow to do for every item, so
    # the flat binary is filled in one pass and then timed on a few inserts.
    {add_ns, full, second} =
      if module == Bench.Flat do
        full = Bench.FlatBatch.add_all(module.new(m, k), hashes)
        some = Enum.take(misses, 300)

        {timed(fn -> fill(some, full, add) end) / 300, full,
         Bench.FlatBatch.add_all(module.new(m, k), other)}
      else
        ns = timed(fn -> fill(hashes, module.new(m, k), add) end) / count
        {ns, fill(hashes, module.new(m, k), add), fill(other, module.new(m, k), add)}
      end

    ^count = count_members(hashes, full, member, 0)
    false_positives = count_members(misses, full, member, 0)
    encoded = module.encode(full)
    ^encoded = module.encode(module.decode(encoded, full))

    [
      module |> inspect() |> String.replace("Bench.", ""),
      round(add_ns),
      round(timed(fn -> count_members(hashes, full, member, 0) end) / count),
      round(timed(fn -> count_members(misses, full, member, 0) end) / count),
      ms(timed(fn -> module.merge(full, second) end)),
      ms(timed(fn -> module.encode(full) end)),
      ms(timed(fn -> module.decode(encoded, full) end)),
      ms(timed(fn -> copy(full) end)),
      div(bytes(fn -> build(module, hashes, m, k, add) end), 1024),
      div(bytes(fn -> module.new(m, k) end), 1024),
      Float.round(100 * false_positives / count, 3)
    ]
  end

  # The flat binary again, when items arrive in batches.
  defp batches(m, k, hashes, misses) do
    IO.puts("\nFlat binary, one pass per batch, added to a full filter:")
    full = Bench.FlatBatch.add_all(Bench.Flat.new(m, k), hashes)

    for size <- [1, 10, 100, 1_000, 10_000, 100_000], size <= length(misses) do
      batch = Enum.take(misses, size)
      ns = timed(fn -> Bench.FlatBatch.add_all(full, batch) end)

      IO.puts(
        "  #{String.pad_leading("#{size}", 7)} items: #{ms(ns)} ms, #{round(ns / size)} ns per item"
      )
    end
  end

  def fill([], filter, _add), do: filter
  def fill([hash | hashes], filter, add), do: fill(hashes, add.(filter, hash), add)

  def count_members([], _filter, _member, n), do: n

  def count_members([hash | hashes], filter, member, n),
    do: count_members(hashes, filter, member, if(member.(filter, hash), do: n + 1, else: n))

  # What handing the filter to another process costs.
  defp copy(filter) do
    table = :ets.new(:copy, [])
    :ets.insert(table, {1, filter})
    :ets.delete(table)
  end

  # Memory on the heap, counting parts that are shared once, plus what the
  # runtime allocated for binaries off the heap.
  defp bytes(build) do
    Task.await(
      Task.async(fn ->
        before = binary_memory()
        term = build.()
        off_heap = binary_memory() - before
        :erts_debug.size(term) * :erlang.system_info(:wordsize) + off_heap
      end),
      :infinity
    )
  end

  defp binary_memory do
    Enum.each(Process.list(), &:erlang.garbage_collect/1)
    :erlang.memory(:binary)
  end

  defp build(Bench.Flat, hashes, m, k, _add),
    do: Bench.FlatBatch.add_all(Bench.Flat.new(m, k), hashes)

  defp build(module, hashes, m, k, add), do: fill(hashes, module.new(m, k), add)

  # The median of five runs, each in a process of its own.
  defp timed(fun) do
    for _ <- 1..5 do
      Task.await(
        Task.async(fn ->
          :erlang.garbage_collect()
          start = System.monotonic_time(:nanosecond)
          fun.()
          System.monotonic_time(:nanosecond) - start
        end),
        :infinity
      )
    end
    |> Enum.sort()
    |> Enum.at(2)
  end

  defp ms(ns), do: Float.round(ns / 1_000_000, 2)

  defp row([layout, name | values]) do
    IO.puts(
      String.pad_trailing(layout, 9) <>
        String.pad_trailing(name, 17) <>
        Enum.map_join(values, &String.pad_leading("#{&1}", 10))
    )
  end
end

defmodule Bench.Error do
  @moduledoc false
  # What confining an item to one block costs in accuracy, and how many more bits
  # make up for it. "theory" is for perfectly random positions.

  def main(items) do
    IO.puts("\nFalse positives in %, blocked filters of 896 bits a block, #{items} items:")
    cells(~w[target k spread blocked theory +2% +5% +10% +20% +30%])
    hashes = Enum.map(1..items, &Probably.Hash.hash/1)
    misses = Enum.map((items + 1)..(5 * items), &Probably.Hash.hash/1)

    for target <- [0.05, 0.01, 0.001, 0.0001] do
      m = ceil(-items * :math.log(target) / :math.pow(:math.log(2), 2))
      k = round(m / items * :math.log(2))

      blocked =
        &rate(&1, k, hashes, misses, fn f, h -> Bench.Tree32.add_blocked(f, h) end, fn f, h ->
          Bench.Tree32.member_blocked?(f, h)
        end)

      spread = rate(m, k, hashes, misses, &Bench.Tree32.add/2, &Bench.Tree32.member?/2)
      more = for extra <- [1.02, 1.05, 1.1, 1.2, 1.3], do: blocked.(ceil(m * extra))
      cells([100 * target, k, spread, blocked.(m), theory(items, m, k) | more])
    end
  end

  defp rate(m, k, hashes, misses, add, member) do
    filter = Bench.Run.fill(hashes, Bench.Tree32.new(m, k), add)
    percent(Bench.Run.count_members(misses, filter, member, 0) / length(misses))
  end

  # A block holds a Poisson number of items.
  defp theory(items, m, k) do
    mean = 896 * items / m

    0..400
    |> Enum.reduce({0.0, :math.exp(-mean)}, fn n, {sum, p} ->
      full = :math.pow(1 - :math.pow(1 - 1 / 896, k * n), k)
      {sum + p * full, p * mean / (n + 1)}
    end)
    |> elem(0)
    |> percent()
  end

  defp percent(x), do: Float.round(100 * x, 4)
  defp cells(values), do: IO.puts(Enum.map_join(values, &String.pad_leading("#{&1}", 9)))
end

items = String.to_integer(System.get_env("ITEMS", "1000000"))
if System.get_env("ONLY") != "error", do: Bench.Run.main(items)
Bench.Error.main(items)
