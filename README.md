# Probably

Probabilistic data structures in pure Elixir, with the parts that can be proven, proven.

| Question | Use |
|---|---|
| How many distinct items were there? | `Probably.HLL` |
| Have I seen this item? | `Probably.Bloom` |
| How often was this item added? | `Probably.CountMin` |
| How similar are these two sets? | `Probably.MinHash` |

```elixir
alias Probably.{Bloom, CountMin, HLL, MinHash}

monday = HLL.new() |> HLL.add_all(["ann", "bob", "cat"])
tuesday = HLL.new() |> HLL.add_all(["bob", "dan"])

monday |> HLL.merge(tuesday) |> HLL.estimate() |> round()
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
```

## What is proven and what is tested

The laws in `test/laws` are checked by [Lynx](https://github.com/josevalim/lynx), which
translates the compiled code to Lean and verifies a proof about it. They hold for every input,
not for a sample.

| Proven for every input | Law |
|---|---|
| A Bloom filter has no false negatives | `no_false_negatives`, `adding_keeps_members`, `merging_keeps_members` |
| It says an item is a member exactly when all the item's bits were set | `members_have_their_bits_set` |
| A Count-Min estimate is never less than the true count, nor more than the total | `never_undercounts`, `merging_never_undercounts`, `adding_others_never_lowers`, `never_exceeds_the_total` |
| It is exactly the lowest, over all rows, of how many items share a counter there | `estimates_are_the_lowest_count` |
| Adding an amount raises the item's own estimate by exactly that | `adding_raises_the_estimate_exactly`, `amounts_add_up` |
| Each HyperLogLog register holds exactly the highest rank of the items that pick it | `registers_hold_the_highest_rank` |
| MinHash sketches of sets with the same items are equal, and so fully similar | `same_items_make_the_same_sketch`, `a_sketch_is_fully_similar_to_itself` |
| A similarity is exactly the share of slots that are the same, from 0 to 1, and the same both ways | `similarity_is_the_share_of_equal_slots`, `similarity_is_between_zero_and_one`, `similarity_goes_both_ways` |
| Each MinHash slot holds exactly the highest value of its items | `slots_hold_the_highest_value` |
| Merging shards gives exactly the sketch of all the items | `sharding_is_exact` |
| The order of items does not matter | `order_is_irrelevant` |
| Merging is commutative and associative | `merge_commutes`, `merge_associates` |
| Adding or merging again changes nothing, except in Count-Min, which counts | `adding_twice_changes_nothing`, `merge_is_idempotent` |
| New sketches are valid, and adding and merging keep them so | `new_is_valid`, `add_stays_valid`, `merge_stays_valid` |
| Decoding an encoded sketch returns the same sketch | `hll_round_trips`, `bloom_round_trips`, `count_min_round_trips`, `min_hash_round_trips` |
| Decoding any term returns a valid sketch or an error, and never raises | `decoding_never_raises` |
| The same two properties for Ecto columns, which also never load a sketch of another kind | `ecto_hll_round_trips`, `ecto_bloom_round_trips`, `ecto_count_min_round_trips`, `ecto_min_hash_round_trips`, `ecto_load_never_raises` |

| Tested, not proven | Why |
|---|---|
| How far off estimates are, and how often a Bloom filter is wrong | Statements about random hashes, so they are measured |
| That concurrent merges lose nothing | Depends on the database's locks, so it runs against PostgreSQL |

A proof is only as good as Lynx's model of the Erlang runtime, and it says nothing about speed or
memory. Proofs are also tied to the compiled code: a harmless refactor, or a new Elixir or OTP
release, can need a proof to be adjusted.

The laws from `sharding_is_exact` to `merge_stays_valid` are proven for each sketch, apart from the
exception for Count-Min. Its counters stop at 2^56 - 1, over 72 quadrillion, so an item counted more often than that is
estimated at that.

## Storing sketches

`Probably.Codec` turns any sketch into a binary and back, with a checksum and a version:

```elixir
binary = Probably.Codec.encode(seen)
{:ok, ^seen} = Probably.Codec.decode(binary)
```

### With Ecto

Sketches can be columns of their own:

```elixir
schema "daily_stats" do
  field :day, :date
  field :visitors, Probably.Ecto, sketch: Probably.HLL, precision: 14
  field :seen_events, Probably.Ecto, sketch: Probably.Bloom, items: 100_000, error_rate: 0.01
  field :page_views, Probably.Ecto, sketch: Probably.CountMin, error: 0.001, confidence: 0.99
  field :buyers, Probably.Ecto, sketch: Probably.MinHash, slots: 1_024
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

A retried merge does no harm, with one exception: Count-Min counts the same items again.

A Bloom filter takes about 1.2 bytes per expected item at 1%, and each merge rewrites all of it.
Prefer a row per day or per customer to one large filter.

## Development

Running the laws needs [Elan](https://github.com/leanprover/elan), Lean's toolchain manager. The
first run compiles Lynx's Lean code, which takes several minutes. Users of the library need
neither.

```console
mix test --exclude laws        # fast tests
mix test --only laws           # proofs
mix run bench/bloom.exs        # timings, also count_min.exs and min_hash.exs
DATABASE_URL=ecto://postgres:postgres@localhost/probably_test mix test   # everything
```

## License

MIT. See [LICENSE](LICENSE).
