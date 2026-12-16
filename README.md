# Probably

Probabilistic data structures in pure Elixir, with the parts that can be proven, proven.

```elixir
alias Probably.HLL

monday = HLL.new() |> HLL.add_all(["ann", "bob", "cat"])
tuesday = HLL.new() |> HLL.add_all(["bob", "dan"])

monday |> HLL.merge(tuesday) |> HLL.estimate() |> round()
#=> 4
```

## What is proven and what is tested

The laws in `test/laws` are checked by [Lynx](https://github.com/josevalim/lynx), which
translates the compiled code to Lean and verifies a proof about it. They hold for every input,
not for a sample.

| Proven for every input | Law |
|---|---|
| Merging shards gives exactly the sketch of all the items | `sharding_is_exact` |
| The order of items does not matter | `order_is_irrelevant` |
| Adding an item again changes nothing | `adding_twice_changes_nothing` |
| Merging is commutative, associative and idempotent | `merge_commutes`, `merge_associates`, `merge_is_idempotent` |
| Adding and merging keep a sketch valid | `add_stays_valid`, `merge_stays_valid` |
| Decoding an encoded sketch returns the same sketch | `encoding_round_trips` |
| Decoding any term returns a valid sketch or an error, and never raises | `decoding_never_raises` |
| The same two properties for the Ecto type | `ecto_column_round_trips`, `ecto_load_never_raises` |

| Tested, not proven | Why |
|---|---|
| How accurate estimates are | A statement about random hashes, so it is measured |
| That concurrent merges lose nothing | Depends on the database's locks, so it runs against PostgreSQL |

A proof is only as good as Lynx's model of the Erlang runtime, and it says nothing about speed or
memory. Proofs are also tied to the compiled code: a harmless refactor, or a new Elixir or OTP
release, can need a proof to be adjusted.

## Storing sketches with Ecto

```elixir
schema "daily_stats" do
  field :day, :date
  field :visitors, Probably.Ecto, sketch: Probably.HLL, precision: 14
end
```

The column is a plain `:binary`. To add to a stored sketch, build one of your own and merge it.
The row is locked while merging, and created first if needed:

```elixir
Probably.Ecto.merge(Repo, %DailyStats{day: today}, :visitors, sketch, conflict_target: :day)
```

Loading a sketch, adding to it and saving it with `Repo.update/2` loses items when two processes
do it at once. `test/probably/ecto_test.exs` shows it happening.

## Development

Running the laws needs [Elan](https://github.com/leanprover/elan), Lean's toolchain manager. The
first run compiles Lynx's Lean code, which takes several minutes. Users of the library need
neither.

```console
mix test --exclude laws        # fast tests
mix test --only laws           # proofs
DATABASE_URL=ecto://postgres:postgres@localhost/probably_test mix test   # everything
```

## License

MIT. See [LICENSE](LICENSE).
