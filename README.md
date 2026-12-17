# Probably

Probabilistic data structures in pure Elixir, with the parts that can be proven, proven.

| Question | Use |
|---|---|
| How many distinct items were there? | `Probably.HLL` |
| Have I seen this item? | `Probably.Bloom` |
| How often was this item added? | `Probably.CountMin` |
| How similar are these two sets? | `Probably.MinHash` |
| Which items were added most often? | `Probably.MisraGries` |

```elixir
alias Probably.{Bloom, CountMin, HLL, MinHash, MisraGries}

monday = HLL.new() |> HLL.add_all(["ann", "bob", "cat"])
tuesday = HLL.new() |> HLL.add_all(["bob", "dan"])

monday |> HLL.merge(tuesday) |> HLL.estimate()
#=> 4

seen = Bloom.new(1_000_000, 0.01) |> Bloom.add_all(["ann", "bob"])

Bloom.member?(seen, "ann")
#=> true, always: an item that was added is never missed
Bloom.member?(seen, "cat")
#=> false, but wrongly true for 1% of items once the filter holds a million

views = CountMin.new() |> CountMin.add("/home", 120) |> CountMin.add("/about", 3)

CountMin.estimate(views, "/home")
#=> 120, never less, but more when items that share its counters add up

left = MinHash.new() |> MinHash.add_all(["ann", "bob", "cat"])
right = MinHash.new() |> MinHash.add_all(["bob", "cat", "dan"])

MinHash.similarity(left, right)
#=> 0.5, as two of the four names are in both. With large sets it is typically off by up to 0.016

pages = MisraGries.new(100) |> MisraGries.add_all(["/home", "/about", "/home"])

MisraGries.top(pages, 1)
#=> [{"/home", 2}], never too high, and too low by at most 1/101 of everything added
```

## Installation

Add `probably` to the dependencies in `mix.exs`. It needs Elixir 1.18 or later, and nothing else:

```elixir
def deps do
  [
    {:probably, "~> 0.1.0"}
  ]
end
```

The types for database columns are there when you also depend on `ecto` 3.13 or later. PostgreSQL is the
only supported database, as it is the only one they are tested with.

Until 1.0, a minor version may change the API, and the [changelog](CHANGELOG.md) will say so. Stored
sketches stay readable.

## What is proven and what is tested

The laws in `test/laws` are checked by [Lynx](https://github.com/josevalim/lynx), which
translates the compiled code to Lean and verifies a proof about it. They hold for every input,
not for a sample.

| Proven for each sketch | Law |
|---|---|
| Merging shards gives exactly the sketch of all the items, in any order [1] | `sharding_is_exact`, `order_is_irrelevant` |
| Merging is commutative and associative [1] | `merge_commutes`, `merge_associates` |
| Adding or merging again changes nothing [2] | `adding_twice_changes_nothing`, `merge_is_idempotent` |
| New sketches are valid, and adding and merging keep them so | `new_is_valid`, `add_stays_valid`, `merge_stays_valid` |
| Decoding an encoded sketch returns the same sketch, also in an Ecto column | `*_round_trips`, `ecto_*_round_trips` |
| Decoding any term returns a valid sketch or an error, and never raises | `decoding_never_raises` |
| Neither does loading a column, which never gives a sketch of another kind | `ecto_load_never_raises` |

1. Not for Misra-Gries. Its counts depend a little on the order. What holds in any order, and after
   any merges, is its guarantee below. `merge_commutes` does hold.
2. Not for Count-Min and Misra-Gries, which count.

| Proven for one sketch | Law |
|---|---|
| **HyperLogLog:** each register holds exactly the highest rank of the items that pick it | `registers_hold_the_highest_rank` |
| **Bloom:** there are no false negatives | `no_false_negatives`, `adding_keeps_members`, `merging_keeps_members` |
| An item is a member exactly when all its bits were set | `members_have_their_bits_set` |
| **Count-Min:** an estimate is never less than the true count, nor more than the total | `never_undercounts`, `merging_never_undercounts`, `adding_others_never_lowers`, `never_exceeds_the_total` |
| It is exactly the lowest, over all rows, of how many items share a counter there | `estimates_are_the_lowest_count` |
| Adding an amount raises the item's own estimate by exactly that | `adding_raises_the_estimate_exactly`, `amounts_add_up` |
| **MinHash:** sets with the same items have equal sketches, which are fully similar | `same_items_make_the_same_sketch`, `a_sketch_is_fully_similar_to_itself` |
| A similarity is exactly the share of slots that are the same, from 0 to 1, and the same both ways | `similarity_is_the_share_of_equal_slots`, `similarity_is_between_zero_and_one`, `similarity_goes_both_ways` |
| Each slot holds exactly the highest value of its items | `slots_hold_the_highest_value` |
| **Misra-Gries:** a count is never too high, and too low by at most the error | `never_overcounts`, `undercounts_by_at_most_the_error` |
| So it stays after adding and merging, in any order | `adding_keeps_counts_right`, `merging_keeps_counts_right` |
| The error is at most a `size + 1`th of the total, which is exact | `the_error_is_a_small_share_of_the_total`, `the_total_is_exact`, `merging_adds_the_totals` |
| Every item that makes up more than that is in the top | `frequent_items_are_in_the_top` |
| The top is in order, has the estimates, and leaves out nothing higher | `the_top_is_in_order`, `the_top_has_the_estimates`, `nothing_left_out_is_higher` |

| Tested, not proven | Why |
|---|---|
| How far off HyperLogLog, Count-Min and MinHash are, and how often a Bloom filter is wrong | Statements about random hashes, so they are measured |
| That concurrent merges lose nothing | Depends on the database's locks, so it runs against PostgreSQL |

A proof is only as good as Lynx's model of the Erlang runtime, and it says nothing about speed or
memory. Proofs are also tied to the compiled code: a harmless refactor, or a new Elixir or OTP
release, can need a proof to be adjusted.

Counters go up to 2^56 - 1, over 72 quadrillion. Count-Min counters stop there, so an item counted
more often is estimated at that. Misra-Gries raises when its total would get higher.

## Storing sketches

`Probably.Codec` turns any sketch into a binary and back, with a checksum and a version:

```elixir
binary = Probably.Codec.encode(seen)
{:ok, ^seen} = Probably.Codec.decode(binary)
```

### With Ecto

Sketches can be columns of their own. Each has an Ecto type, whose options are the arguments of `new`:

```elixir
schema "daily_stats" do
  field :day, :date
  field :visitors, Probably.HLL.Ecto, precision: 14
  field :seen_events, Probably.Bloom.Ecto, items: 100_000, error_rate: 0.01
  field :page_views, Probably.CountMin.Ecto, error: 0.001, confidence: 0.99
  field :buyers, Probably.MinHash.Ecto, slots: 1_024
  field :top_pages, Probably.MisraGries.Ecto, size: 100
end
```

All columns are a plain `:binary`. To add to a stored sketch, build one of the same size and merge
it. The row is locked while merging, and created first if needed:

```elixir
seen = Bloom.new(100_000, 0.01) |> Bloom.add_all(event_ids)

{:ok, stats} =
  Probably.Ecto.merge(Repo, %DailyStats{day: today}, :seen_events, seen, conflict_target: :day)

Bloom.member?(stats.seen_events, event_id)
```

Loading a sketch, adding to it and saving it with `Repo.update/2` loses items when two processes
do it at once. `test/probably/ecto_test.exs` shows it happening. In a Bloom filter that means
missing items that were added, so always use `merge/5`.

A retried merge does no harm, with two exceptions: Count-Min and Misra-Gries count the same items
again.

A Bloom filter takes about 1.2 bytes per expected item at 1%, and each merge rewrites all of it.
Prefer a row per day or per customer to one large filter.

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

## License

MIT. See [LICENSE](LICENSE).
