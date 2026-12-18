<p align="center">
  <img align="center" width="100%" src="images/probably_banner.png" alt="Probably hero banner">
</p>

<p align="center">
  <a href="https://hex.pm/packages/probably">
    <img alt="Hex.pm" src="https://img.shields.io/hexpm/v/probably?style=for-the-badge">
  </a>

  <a href="https://github.com/akoutmos/probably/actions">
    <img alt="GitHub Workflow Status (master)"
    src="https://img.shields.io/github/actions/workflow/status/akoutmos/probably/main.yml?label=Build&style=for-the-badge&branch=master">
  </a>

  <a href="https://coveralls.io/github/akoutmos/probably?branch=master">
    <img alt="Coveralls master branch" src="https://img.shields.io/coveralls/github/akoutmos/probably/master?style=for-the-badge">
  </a>

  <a href="https://github.com/sponsors/akoutmos">
    <img alt="Support Probably" src="https://img.shields.io/badge/Support%20Probably-%E2%9D%A4-lightblue?style=for-the-badge">
  </a>
</p>

<br>

To count the distinct visitors of a site exactly, you have to remember every one of them. A `MapSet`
of a million short ids takes 62 MB. A HyperLogLog answers the same question from 16 KB, and is
typically off by 0.8%. It fits in a database column, and the sketches of seven days merge into the
one of the week.

Structures like that are called sketches. Probably has nine:

| Question                                     | Sketch                | Size                       | How far off                                                                                |
| -------------------------------------------- | --------------------- | -------------------------- | ------------------------------------------------------------------------------------------ |
| How many distinct items were there?          | `Probably.HLL`        | 16 KB                      | Typically by 0.8%                                                                          |
| Have I seen this item?                       | `Probably.Bloom`      | 1.2 MB for a million items | "No" is always right, but 1% of items that were not added get a "yes"                      |
| Is this item in a set that never changes?    | `Probably.BinaryFuse` | 1.2 MB for a million items | "No" is always right, but 0.4% of items that are not in the set get a "yes"                |
| How often was this item added?               | `Probably.CountMin`   | 95 KB                      | Never too low, and 99% of the time at most 0.1% of the total too high                      |
| How similar are these two sets?              | `Probably.MinHash`    | 7 KB                       | Typically by up to 1.6 points                                                              |
| Which items were added most often?           | `Probably.MisraGries` | 200 items and their counts | Never too high, and at most 1% of the total too low                                        |
| What are the median and the 99th percentile? | `Probably.KLL`        | 8 KB                       | Typically by 0.3 points, and never by more than it says                                    |
| What does a random sample look like?         | `Probably.Reservoir`  | 1,000 items                | Shares of the sample typically by up to 1.6 points                                         |
| Which items differ between these two sets?   | `Probably.IBLT`       | 7 KB for 100 differences   | Finds all of them or says that there are too many, but for a tiny chance of a wrong answer |

These are the defaults. All of them can be made more accurate, or smaller: see
[Choosing settings](#choosing-settings).

- **Proven, not only tested.** That a Bloom filter never misses an item, for example, is
  [proven for every input](guides/proofs.md), from the compiled code.
- **Made to be merged.** Build sketches per day, per process or per node, and combine them later. Only
  a binary fuse filter cannot be.
- **Made to be stored.** There is a binary format with a checksum, and an Ecto type for each sketch.
  Adding to a stored sketch loses nothing when many processes do it at once.
- **Pure Elixir.** No dependencies, and no NIFs to compile or to crash the VM.

## Contents

- [Installation](#installation)
- [Level Up Your Elixir Skills!](#level-up-your-elixir-skills)
- [The sketches](#the-sketches)
- [Choosing settings](#choosing-settings)
- [Adding many items](#adding-many-items)
- [Storing sketches](#storing-sketches)
- [What is proven](#what-is-proven)
- [Performance](#performance)
- [Development](#development)
- [Attribution](#attribution)

## Installation

[Available in Hex](https://hex.pm/packages/probably), the package can be installed by adding
`probably` to your list of dependencies in `mix.exs`. It requires Elixir 1.18 or later.

```elixir
def deps do
  [
    {:probably, "~> 0.1.0"}
  ]
end
```

Documentation can be found at [https://hexdocs.pm/probably](https://hexdocs.pm/probably).

The types for database columns are there when you also depend on `ecto` 3.13 or later. PostgreSQL is
the only supported database, as it is the only one they are tested with.

Until 1.0, a minor version may change the API, and the [changelog](CHANGELOG.md) will say so. Stored
sketches stay readable.

## Level Up Your Elixir Skills!

Everything I have learned building production Elixir systems ends up in one of
two places: an open source library on [Hex](https://hex.pm/users/akoutmos), or a
book. The libraries are free and will stay that way. The books are what let me
keep writing them.

If this library has been useful to you, picking up one of my books is the best
way to support this library and the many others that I maintain. You'll also
gain knowledge that took me years to attain!

<p align="center">
  <a target="_blank" href="https://financialelixir.dev"><img src="images/elixir_for_finance.png" width="180" /></a>
  <a target="_blank" href="https://elixirpatterns.dev"><img src="images/elixir_patterns.png" width="180" /></a>
  <a target="_blank" href="https://programmingnerves.dev"><img src="images/programming_nerves.png" width="180" /></a>
  <a target="_blank" href="https://pragprog.com/titles/passweather/build-a-weather-station-with-elixir-and-nerves"><img
  src="images/weather_station.png" width="180" /></a>
</p>

**[Elixir For Finance](https://www.financialelixir.dev)** — Learn how to
navigate markets and trading without leaving the BEAM. Livebook for exploration,
Explorer for dataframes, VegaLite for visualizations. This book goes through it
all!

**[Elixir Patterns](https://elixirpatterns.dev)** — The essential BEAM handbook
for the busy developer. The patterns and mental models covered in this book
teach you how to build scalable systems that can handle whatever production
throws at them.

**[Programming Nerves](https://www.programmingnerves.dev/)** — The best place to
start if you are looking to get your own hardware projects up and running with
Elixir and Nerves. I doubt you'll find a more fun and enjoyable hardware book
out there!

**[Build a Weather Station with Elixir and Nerves](https://pragprog.com/titles/passweather/build-a-weather-station-with-elixir-and-nerves/)**
— A project-based introduction to Nerves. Wire up the sensors, capture readings
and then pipe the data into a time series database that can be visualized with
Grafana.

## The sketches

All of them have `new`, `add`, `add_all` and `merge`, except for `Probably.BinaryFuse`, which is made
from all its items at once. If a `MapSet` or a `COUNT(DISTINCT ...)` is fast and small enough for you,
use that instead: it is exact.

An item can be any term where only its hash is kept. `Probably.MisraGries`, `Probably.Reservoir` and
`Probably.IBLT` give items back, so they take strings and integers. `Probably.KLL` takes numbers.

### HyperLogLog: how many distinct items?

For unique visitors, devices or searches. Someone who visits on two days counts once in the total,
which adding up the counts of both days would get wrong:

```elixir
iex> monday = Probably.HLL.new() |> Probably.HLL.add_all(["ann", "bob", "cat"])
iex> tuesday = Probably.HLL.new() |> Probably.HLL.add_all(["bob", "dan"])
iex> monday |> Probably.HLL.merge(tuesday) |> Probably.HLL.estimate()
4
```

### Bloom filter: have I seen this item?

For skipping work that was already done, or a lookup that would find nothing. Say how many items to
expect, and how often a "yes" may be wrong:

```elixir
iex> seen = Probably.Bloom.new(1_000_000, 0.01) |> Probably.Bloom.add_all(["ann", "bob"])
iex> Probably.Bloom.member?(seen, "ann")
true
iex> Probably.Bloom.member?(seen, "cat")
false
```

### Binary fuse filter: is this item in a set that never changes?

For lists that are made once and then read, such as leaked passwords or blocked addresses. It takes
about a quarter less space than a Bloom filter that is wrong as often, but nothing can be added to it
later:

```elixir
iex> blocked = Probably.BinaryFuse.new(["10.0.0.7", "10.0.0.9"])
iex> Probably.BinaryFuse.member?(blocked, "10.0.0.7")
true
iex> Probably.BinaryFuse.member?(blocked, "10.0.0.8")
false
```

### Count-Min: how often was this item added?

For counting more different things than you want to keep a counter for, when you know which ones to
ask about. It suits items that make up a noticeable part of the total:

```elixir
iex> views = Probably.CountMin.new() |> Probably.CountMin.add("/home", 120)
iex> views = views |> Probably.CountMin.add("/about", 3) |> Probably.CountMin.add("/home")
iex> Probably.CountMin.estimate(views, "/home")
121
```

### MinHash: how similar are these two sets?

For finding customers who buy the same things, or pages with nearly the same text. The similarity is
the number of items in both sets, divided by the number in either:

```elixir
iex> left = Probably.MinHash.new() |> Probably.MinHash.add_all(["ann", "bob", "cat"])
iex> right = Probably.MinHash.new() |> Probably.MinHash.add_all(["bob", "cat", "dan"])
iex> Probably.MinHash.similarity(left, right)
0.5
```

### Misra-Gries: which items were added most often?

For top pages, busiest customers or noisiest errors, without knowing beforehand which they are. It
relies on no chance at all: every item that makes up more than 1% of the total is in there.

```elixir
iex> pages = Probably.MisraGries.new(100)
iex> pages = Probably.MisraGries.add_all(pages, ["/home", "/about", "/home", "/jobs", "/home"])
iex> Probably.MisraGries.top(pages, 2)
[{"/home", 3}, {"/about", 1}]
```

### KLL: what are the median and the 99th percentile?

For response times, order values and file sizes, where an average says little. Quantiles are items
that were added, and `Probably.KLL.error/1` says how far off a rank can be at most:

```elixir
iex> times = Probably.KLL.new() |> Probably.KLL.add_all([120, 80, 95, 310, 88])
iex> Probably.KLL.quantiles(times, [0.5, 0.99])
[95, 310]
iex> Probably.KLL.at_most(times, 100)
3
```

### Reservoir sampling: what does a random sample look like?

For questions you have not thought of yet. However many items there are, each has the same chance to
be in the sample, so what holds for 12% of the sample holds for about 12% of everything:

```elixir
iex> visits = Probably.Reservoir.new(3) |> Probably.Reservoir.add_all(Enum.to_list(1..1_000))
iex> visits |> Probably.Reservoir.sample() |> length()
3
iex> Probably.Reservoir.total(visits)
1000
```

### IBLT: which items differ between these two sets?

For two systems that should have the same records. Each makes a table of its own ids, and one of them
sends it to the other. Its size depends on how many ids may differ, not on how many there are:

```elixir
iex> left = Probably.IBLT.new(10) |> Probably.IBLT.add_all(["ann", "bob", "cat"])
iex> right = Probably.IBLT.new(10) |> Probably.IBLT.add_all(["bob", "cat", "dan"])
iex> Probably.IBLT.difference(left, right)
{:ok, {["ann"], ["dan"]}}
```

## Choosing settings

Each sketch trades size for accuracy through its settings, which are the arguments of `new` and the
options of its Ecto type. Sizes are those of the encoded sketch, which is what a column holds.
"Typically" means one standard deviation: about two answers in three are at least that close.

| Sketch                                  | Setting                           | How far off                                                              | Size                            |
| --------------------------------------- | --------------------------------- | ------------------------------------------------------------------------ | ------------------------------- |
| HyperLogLog                             | `precision: 10`                   | Typically by 3.2%                                                        | 1.0 KB                          |
|                                         | `precision: 12`                   | Typically by 1.6%                                                        | 4 KB                            |
|                                         | `precision: 14` (default)         | Typically by 0.8%                                                        | 16 KB                           |
|                                         | `precision: 16`                   | Typically by 0.4%                                                        | 66 KB                           |
| Bloom filter, for a million items       | `error_rate: 0.1`                 | 1 in 10 items that were not added get a "yes"                            | 0.6 MB                          |
|                                         | `error_rate: 0.01` (default)      | 1 in 100                                                                 | 1.2 MB                          |
|                                         | `error_rate: 0.001`               | 1 in 1,000                                                               | 1.9 MB                          |
|                                         | `error_rate: 0.0001`              | 1 in 10,000                                                              | 2.6 MB                          |
| Binary fuse filter, for a million items | `bits: 8` (default)               | 1 in 256 items that are not in the set get a "yes"                       | 1.2 MB                          |
|                                         | `bits: 16`                        | 1 in 65,536                                                              | 2.3 MB                          |
| Count-Min                               | `error: 0.01`                     | 99% of estimates at most 1% of the total too high                        | 10 KB                           |
|                                         | `error: 0.001` (default)          | 99% at most 0.1% of the total too high                                   | 95 KB                           |
|                                         | `error: 0.0001`                   | 99% at most 0.01% of the total too high                                  | 950 KB                          |
|                                         | `error: 0.001, confidence: 0.999` | 99.9% at most 0.1% of the total too high                                 | 133 KB                          |
| MinHash                                 | `slots: 256`                      | Typically by up to 3.1 points                                            | 1.8 KB                          |
|                                         | `slots: 1_024` (default)          | Typically by up to 1.6 points                                            | 7 KB                            |
|                                         | `slots: 4_096`                    | Typically by up to 0.8 points                                            | 29 KB                           |
|                                         | `slots: 16_384`                   | Typically by up to 0.4 points                                            | 115 KB                          |
| Misra-Gries                             | `size: 10`                        | Never too high, and at most 9% of the total too low                      | Up to 20 items and their counts |
|                                         | `size: 100` (default)             | At most 1% of the total too low                                          | Up to 200                       |
|                                         | `size: 1_000`                     | At most 0.1% of the total too low                                        | Up to 2,000                     |
|                                         | `size: 10_000`                    | At most 0.01% of the total too low                                       | Up to 20,000                    |
| KLL, for a million items                | `size: 64`                        | Typically by 0.8 points, and at most by 18                               | 2.9 KB                          |
|                                         | `size: 100`                       | Typically by 0.5 points, and at most by 11                               | 4 KB                            |
|                                         | `size: 200` (default)             | Typically by 0.3 points, and at most by 5                                | 8 KB                            |
|                                         | `size: 400`                       | Typically by 0.13 points, and at most by 2                               | 16 KB                           |
|                                         | `size: 800`                       | Typically by 0.07 points, and at most by 1                               | 29 KB                           |
| Reservoir                               | `size: 100`                       | Shares typically by up to 5 points                                       | 100 items                       |
|                                         | `size: 1_000` (default)           | Shares typically by up to 1.6 points                                     | 1,000 items                     |
|                                         | `size: 10_000`                    | Shares typically by up to 0.5 points                                     | 10,000 items                    |
| IBLT, with integer ids                  | `differences: 10`                 | Finds up to 10 differences. With 10, fails less than once in 1,000 times | 2.5 KB                          |
|                                         | `differences: 100` (default)      | Finds up to 100                                                          | 7 KB                            |
|                                         | `differences: 1_000`              | Finds up to 1,000                                                        | 49 KB                           |
|                                         | `differences: 10_000`             | Finds up to 10,000                                                       | 450 KB                          |

Filters grow with the number of items they are for, and the other sketches do not. Their error
rates are exact, as an average over all the items they could be given. Misra-Gries and
KLL give the limit for the sketch at hand with `error/1`, and it is proven that no answer is off by
more. MinHash and reservoirs are off the most for similarities and shares near one half, and by less
elsewhere. The other numbers were measured or are textbook guarantees, and the docs of each sketch
say more.

## Adding many items

Sketches that can be added to are collectable, so `Enum.into/2` adds a stream of any length:

```elixir
File.stream!("visitors.txt")
|> Stream.map(&String.trim/1)
|> Enum.into(Probably.HLL.new())
```

As they merge, the work can also be split up. This reads many files at once, and returns the same
sketch of visitors as reading them one by one:

```elixir
Path.wildcard("visitors/*.txt")
|> Task.async_stream(
  fn path ->
    File.stream!(path) |> Stream.map(&String.trim/1) |> Enum.into(Probably.HLL.new())
  end,
  timeout: :infinity
)
|> Enum.reduce(Probably.HLL.new(), fn {:ok, part}, all -> Probably.HLL.merge(all, part) end)
```

Only sketches of the same size merge, so make them with the same arguments.

## Storing sketches

`Probably.Codec` turns any sketch into a binary and back, with a checksum and a version:

```elixir
iex> sketch = Probably.HLL.new() |> Probably.HLL.add("ann")
iex> binary = Probably.Codec.encode(sketch)
iex> Probably.Codec.decode(binary) == {:ok, sketch}
true
```

### With Ecto

Sketches can be columns of their own. Each has an Ecto type, whose options are the arguments of
`new`. In the migration, all are a plain `:binary`:

```elixir
schema "daily_stats" do
  field :day, :date
  field :visitors, Probably.HLL.Ecto, precision: 14
  field :seen_events, Probably.Bloom.Ecto, items: 100_000, error_rate: 0.01
  field :page_views, Probably.CountMin.Ecto, error: 0.001, confidence: 0.99
  field :buyers, Probably.MinHash.Ecto, slots: 1_024
  field :top_pages, Probably.MisraGries.Ecto, size: 100
  field :response_times, Probably.KLL.Ecto, size: 200
  field :sampled_visits, Probably.Reservoir.Ecto, size: 1_000
  field :customer_ids, Probably.IBLT.Ecto, differences: 100
  field :blocked_addresses, Probably.BinaryFuse.Ecto, bits: 8
end
```

To add to a stored sketch, build one of the same size and merge it. The row is locked while merging,
and created first if needed:

```elixir
visitors = Probably.HLL.add_all(Probably.HLL.new(), user_ids)

{:ok, stats} =
  Probably.Ecto.merge(Repo, %DailyStats{day: today}, :visitors, visitors, conflict_target: :day)
```

The visitors of a whole week are then one query and a merge away:

```elixir
from(s in DailyStats, where: s.day >= ^monday and not is_nil(s.visitors), select: s.visitors)
|> Repo.all()
|> Enum.reduce(Probably.HLL.new(), &Probably.HLL.merge/2)
|> Probably.HLL.estimate()
```

Five things to know:

- **Always use `Probably.Ecto.merge/5`.** Loading a sketch, adding to it and saving it with
  `Repo.update/2` loses items when two processes do it at once. In a Bloom filter that means missing
  items that were added.
- **Not every merge can be retried.** Count-Min, Misra-Gries, KLL and IBLT count the same items again.
  So does the total of a reservoir, though its sample stays the same.
- **Each merge rewrites the whole column.** Merge in batches, and prefer a row per day or per customer
  to one large Bloom filter.
- **A binary fuse filter is replaced, not merged.** Make a new one, and save it with `Repo.update/2`.
- **Changing a field's options splits its rows in two.** Rows keep the size they were saved with,
  and sketches of different sizes never merge: `merge/2` raises `ArgumentError`, and
  `Probably.Ecto.merge/5` returns `{:error, :incompatible}`. To total rows across such a change, leave
  out those of the old size, for example with `where: s.day >= ^changed_on`.

## What is proven

The laws of this library are checked by [Lynx](https://github.com/josevalim/lynx), which translates
the compiled code to Lean and verifies a proof about it. They hold for every input, not for a sample.
Among them:

- Merging gives exactly the sketch of all the items, in any order, for every sketch that merges
  except Misra-Gries and KLL.
- A Bloom filter has no false negatives, and neither has a binary fuse filter.
- A Count-Min estimate is never too low, and a Misra-Gries one never too high.
- Misra-Gries is too low by at most its error, and finds every item that is frequent enough.
- No rank of KLL is off by more than its error. For `Probably.KLL.at_most/2` that holds in any order
  and after any merges.
- A reservoir keeps exactly the items that drew the lowest random numbers.
- Items in both sets leave no trace when two IBLTs are compared.
- Decoding an encoded sketch returns the same sketch. Decoding anything else returns an error or a
  valid sketch, and never raises.

How far off the other estimates are is a statement about random hashes. That is tested against what
the theory promises, not proven. [What is proven](guides/proofs.md) lists all 131 laws, and what they
do not cover.

## Performance

With a million short strings and the default sizes, on an Apple M5 Pro, and floats for KLL. Adding and
asking include the time to hash an item:

| Sketch                                  | Add an item        | Ask                           | Merge    | Encode   | Decode   |
| --------------------------------------- | ------------------ | ----------------------------- | -------- | -------- | -------- |
| HyperLogLog                             | 0.07 µs            | 270 µs                        | 20 µs    | 7 µs     | 23 µs    |
| Bloom filter, for a million items at 1% | 0.24 µs            | 0.07 µs                       | 1,200 µs | 1,700 µs | 7,300 µs |
| Count-Min                               | 0.22 µs            | 0.07 µs                       | 120 µs   | 100 µs   | 230 µs   |
| MinHash                                 | 0.04 µs            | 2.5 µs                        | 6 µs     | 7 µs     | 16 µs    |
| Misra-Gries                             | 0.12 µs            | 7 µs for the top 10           | 8 µs     | 8 µs     | 6 µs     |
| Binary fuse filter                      | 4.2 µs, to make it | 0.09 µs                       | -        | 480 µs   | 440 µs   |
| KLL                                     | 0.10 µs            | 88 µs for a quantile          | 47 µs    | 11 µs    | 31 µs    |
| Reservoir                               | 0.08 µs            | 2 µs for the sample           | 32 µs    | 28 µs    | 54 µs    |
| IBLT                                    | 0.47 µs            | 91 µs to find 100 differences | 25 µs    | 34 µs    | 25 µs    |

Run `mix run bench/hll.exs`, or any of the others in `bench`, for those of your machine. The scripts
for KLL, IBLT and the binary fuse filter use integers.

## Development

Without Lean, everything but the proofs runs with:

```console
LAWS=0 mix deps.get
LAWS=0 mix test test/probably
```

The proofs need [Elan](https://github.com/leanprover/elan), Lean's toolchain manager. The first run
compiles Lynx's Lean code, which takes a few minutes. Users of the library need neither.

```console
mix test --exclude laws        # fast tests
mix test --only laws           # proofs
mix run bench/hll.exs          # timings, and others in bench
DATABASE_URL=ecto://postgres:postgres@localhost/probably_test mix test   # everything
```

[CONTRIBUTING.md](https://github.com/akoutmos/probably/blob/master/CONTRIBUTING.md) has the rest: what to
check before a pull request, how to add a sketch, why things are the way they are, and how to work on the
proofs.

## Attribution

The sketches are implementations of, or variations on:

- **HyperLogLog:** Flajolet, Fusy, Gandouet and Meunier, "HyperLogLog: the analysis of a near-optimal
  cardinality estimation algorithm" (2007), with the estimator of Otmar Ertl, "New cardinality
  estimation algorithms for HyperLogLog sketches" (2017)
- **Bloom filter:** Burton H. Bloom, "Space/time trade-offs in hash coding with allowable errors"
  (1970), split in blocks as by Putze, Sanders and Singler, "Cache-, hash- and space-efficient Bloom
  filters" (2007)
- **Count-Min:** Cormode and Muthukrishnan, "An improved data stream summary: the count-min sketch and
  its applications" (2005)
- **MinHash:** Andrei Broder, "On the resemblance and containment of documents" (1997), in the variant
  of Li, Owen and Zhang, "One permutation hashing" (2012)
- **Misra-Gries:** Misra and Gries, "Finding repeated elements" (1982), merged as by Agarwal, Cormode,
  Huang, Phillips, Wei and Yi, "Mergeable summaries" (2012)
- **Binary fuse filter:** Graf and Lemire, "Binary fuse filters: fast and smaller than xor filters"
  (2022)
- **KLL:** Karnin, Lang and Liberty, "Optimal quantile approximation in streams" (2016)
- **Reservoir sampling:** Jeffrey Vitter, "Random sampling with a reservoir" (1985), in the variant
  that keeps the items with the lowest random numbers, which merges
- **IBLT:** Goodrich and Mitzenmacher, "Invertible Bloom lookup tables" (2011), used as by Eppstein,
  Goodrich, Uyeda and Varghese, "What's the difference? Efficient set reconciliation without prior
  context" (2011)

The proofs are possible thanks to [Lynx](https://github.com/josevalim/lynx) and
[Lean](https://lean-lang.org).

## License

MIT. See [LICENSE](LICENSE).
