# Contributing

How to work on `Probably`, what was decided and why, and what is known to be missing. `README.md` and
`guides` are for users of the library. This file is for whoever builds it.

The library aims to be:

1. **Pure Elixir**, with no NIFs and no runtime dependencies.
2. **Formally verified where possible**, with [Lynx](https://github.com/josevalim/lynx). This is what sets
   it apart.
3. **Ready for production**, including storing sketches in a database.
4. **Broad**, covering most families of these algorithms over time.

## Running the tests

Without Lean, everything but the proofs runs with:

```console
LAWS=0 mix deps.get
LAWS=0 mix test test/probably
```

The proofs need [Elan](https://github.com/leanprover/elan), which installs the version of Lean in
`lean-toolchain`. The first run compiles Lynx's Lean code, which takes a few minutes.

```console
mix test --exclude laws        # fast tests
mix test --only laws           # proofs
DATABASE_URL=ecto://postgres:postgres@localhost/probably_test mix test   # everything
```

CI runs the tests with PostgreSQL on Elixir 1.18, 1.19 and 1.20, and the laws on the versions in
`.tool-versions`. It then checks every law again with all six checkers that come with Lean. It also runs
these, which are worth running before a pull request:

```console
mix format --check-formatted
mix compile --warnings-as-errors
mix credo --strict
mix doctor
mix dialyzer
mix docs --warnings-as-errors
```

## Rules

1. **Say "proven" only for what a law states.** Accuracy ("HLL is within 1%") is a claim about random
   hashes. Test it statistically and never call it verified. The same goes for anything the database does.
   "Verified codec" is true; "verified persistence" is not.
2. **Never change what a stored byte means.** Add a format version and keep decoding the old one. The hash
   is part of this, and so are the places that an item gets. So are the sizes that `new` gives Bloom,
   Count-Min and IBLT, as a sketch only merges with a stored one of the same size. A binary fuse filter
   never merges, so its sizes can change. Tests pin all of this, most of them named "never change". If one
   of those fails, the code is wrong, not the test.
3. **Never load, change and save a stored sketch.** Two processes doing it lose items. In a Bloom filter
   that means false negatives, the one thing it promises not to have. Use `Probably.Ecto.merge/5`.
4. **Check that proofs and tests can fail.** Break the code on purpose for each new structure, in several
   places, and see that something rejects every bug.
5. **Know which merges can be retried.** Those of HLL, Bloom and MinHash are idempotent. Those of Count-Min,
   Misra-Gries, KLL and IBLT are not, so a retried job counts twice. A reservoir keeps its sample, but not
   its total. Document it on each structure.

## Adding a sketch

- **The module**, with its docs, a `valid?/1`, `Inspect`, and `Collectable` if items can be added.
- **`Probably.Codec`:** a number of its own, and clauses to encode and decode it. Ordinary function clauses
  rather than `module.decode(...)`, because dynamic calls put the code at a harder level in Lynx.
- **An Ecto type:** a module with `init`, `fits?` and `misfit`, as described in `lib/probably/ecto/type.ex`,
  and a clause of `type!` in `Probably.Ecto`.
- **Its laws**, in `test/laws`. Compare the sketch with a simple version of it in the test file.
- **The codec laws:** a file with its `round_trip` and `from_bytes_safe`, such as `FuseCodecLemmas.lean`, a
  constructor of `Sketch` and a clause in `DecodeLemmas.lean`, three lemmas in `EctoLemmas.lean` and three
  in `LawLemmas.lean` that are copies of those of the others, and its name in each list of `codec_test.exs`.
- **Tests** of its accuracy, of the bytes it is stored as, and of concurrent merges in PostgreSQL.
- **A script in `bench`**, its group in `mix.exs`, and its rows in the README and in `guides/proofs.md`.

## Decisions

### Settled by the maintainer

- Merging happens in Elixir, not in SQL, so that Lynx covers as much as possible.
- Stored sketches are updated through a helper, `Probably.Ecto.merge/5`, that locks the row.
- Every sketch has an Ecto type of its own, such as `Probably.HLL.Ecto`. With one type and a `:sketch`
  option, the other options depended on that one, and those of the wrong sketch were ignored.
- An option that an Ecto type does not take gets a warning when the schema compiles, not an error. Ecto
  passes its own options too, so raising would mean following every option that a new Ecto adds.
- Merging sketches of different sizes raises `ArgumentError`.
- The fields that settings give, such as `precision`, `size` and `width`, are public and can be read. The
  other fields are internal. Each `@typedoc` says which is which.
- Sizes take no logarithms or powers, which can differ in the last bit between machines. Otherwise a filter
  made on one machine might not merge with one made on another. `Decimal` has no logarithms either, and
  would be the first dependency.
- `new/2` sizes Bloom filters by the exact error rate of a block. The usual estimate, from how full blocks
  are on average, is too low: by 0.7% at an error rate of 1% and 4.8% at 0.0001%. Fuller blocks add more
  errors than emptier ones save. Being exact costs 0.15 to 0.5% more bits.
- KLL sizes start at 64. Below that, the limit from `error/1` could be more than the total.
- HyperLogLog rather than UltraLogLog, for now. See [Ideas](#ideas).

The rest were made while building, and are open to change as far as the stored format allows.

### Hashing

- **Cores take integer hashes, and hashing happens once, in `Probably.Hash`.** Laws cannot range over
  arbitrary functions. This way the core does not depend on the hash.
- **58 bits, from two `:erlang.phash2` calls.** One call gives at most 32 bits. 58 bits stay a small integer
  on the BEAM, and Lynx models `phash2` exactly.
- **Atoms are hashed by their name.** `phash2` returns the hash of a bare atom unmixed. With atoms of four
  letters, a Bloom filter for 1% was wrong for 10%.

### Storage

- **The checksum covers the number of the sketch too.** Contents of Count-Min look like those of a Bloom
  filter, so one flipped bit turned one into the other.
- **`cast` accepts sketch structs only, never bytes.** Cast input comes from outside, so bytes would let a
  form submission forge a sketch.
- **An empty column only takes a sketch of the size its options ask for.** The first sketch decides which
  ones merge later. A wrong one used to be stored, and then refused every right one.
- **Columns and `new/2` take the same options**, such as `:items` and `:error_rate`. Nobody knows block
  counts by heart.
- **PostgreSQL is the only supported database**, as it is the only one the tests run on.

### Contents

- **Tuples of 56-bit integers, in a tree of tuples**, for Bloom, Count-Min and MinHash. Measured in
  `bench/bloom_representations.exs`. OTP's `:array` was slower, cannot be compared for equality, and changes
  inside between releases.
- **No floats in anything a law must cover.** Lynx has no `:math.log`, and models `:math.pow` only in
  special cases. It does model `sqrt`, `floor` and `ceil`.

### HyperLogLog

- **Ertl's improved estimator.** It has no bias tables, no `log`, and no switch between small and large
  counts.
- **A byte for each register, in a binary.** That gives constant-time reads, cheap merges and simple proofs,
  for 16 KB at precision 14 instead of 12.
- **Merging takes 16 registers at a time**, which is seven times as fast as one by one. 32 at a time would
  save another quarter, but leaves half a step over at precision 4.

### Bloom and binary fuse filters

- **Bloom filters are blocked: an item only touches one block of 896 bits.** Adding is twice as fast, as one
  small tuple is copied. It costs 2% more bits at an error rate of 1% and 9% at 0.01%, which `new/2` adds.
- **Bits within a block come from a small generator, not double hashing.** Double hashing repeats itself
  within 896 bits: at a target of 0.0001% it was wrong 33 times too often.
- **After making a binary fuse filter, every item is looked up, and those it misses are kept in a list.**
  Making one works by chance, after up to 32 tries. This way no item is missed whatever happens, and the
  proof does not depend on how the table is filled.
- **With segments of 512 cells or more, it gets one segment more than the paper's sizes.** Just after
  segments get twice as long there are few of them, and the paper's sizes then often fail: at 11,504 items,
  1 attempt in 25 worked. The spare segment costs at most 11%, and under 2% from 130,000 items on.
- **`Probably.Ecto.merge/5` raises for a binary fuse filter**, as it cannot be merged. The error says to
  make a new one and save that.

### Count-Min and Misra-Gries

- **Count-Min counters stop at their maximum.** They could not wrap without undercounting.
- **Count-Min is not blocked.** Blocks would save time, but the textbook guarantee relies on independent
  rows.
- **Its columns come from a generator seeded by both halves of the hash.** Double hashing made all 4 rows of
  16 collide 250 times too often. The generator did as well as a separate hash for each row.
- **Misra-Gries items are strings and 64-bit integers only**, as it stores the items themselves. Reading
  back arbitrary terms would let a stored value create atoms, and could not be proven safe. The same holds
  for reservoirs.
- **Misra-Gries fills to twice its size before it cuts back.** The textbook cuts at every new item once
  full. With amounts other than 1 that took up to 30 µs for each item, against 0.2. The guarantee is the
  same, and the error lower.
- **It raises when the total passes 2^56 - 1.** Stopping there, as Count-Min does, would break the promise
  on its error.

### MinHash

- **An item goes to one slot, not to all of them**, known as one permutation hashing. It is just as
  accurate, better for small sets, and adding does not slow down with the number of slots. Slots that are
  empty in both sketches do not count, which keeps it free of bias.
- **A slot keeps the highest hash, not the lowest.** It works the same mirrored, and leaves zero for an
  empty slot.

### KLL and reservoirs

- **KLL decides by a hash which half of a level moves up, not by `:rand`.** The same items give the same
  sketch, so laws and tests can cover all of it.
- **It keeps track of how far off ranks can be, in two numbers.** The limit on the error is then proven for
  what really happened, instead of a chance of it.
- **Its lower levels keep at least a quarter of the size.** The textbook shrinks them to two items. The
  proven limit is divided by the size of the smallest level, so it would say nothing then.
- **A reservoir keeps the items with the lowest random numbers, rather than replacing at random.** Vitter's
  version draws again for every merge, so a merged sample is not a function of its parts. This way merging
  is exact, can be repeated, and is proven.
- **`add_random/3` takes the random number as an argument**, as laws cannot cover `:rand`.

### IBLT

- **Cells add numbers up instead of combining bits with exclusive or.** An item that was added twice does
  not vanish, counts can be negative, and strings of different lengths need no padding.
- **Counts wrap around at 2^55.** Stopping there would break that removing undoes adding.
- **It is made for a number of differences, not cells.** The formula was measured: fewer than 1 in 1,000
  fail at the number asked for.

## Known gaps

- The laws are only checked on the versions in `.tool-versions`. The database tests run on PostgreSQL 18.
- The laws cover `add/2` and `add_all/2`, not the `Collectable` path around them. `new/2` of Bloom and
  Count-Min, and `HLL.estimate/1`, are tested only. See
  [What is not proven](guides/proofs.md#what-is-not-proven).
- An atom inside another term, such as `{:event, :login}`, is hashed from 28 bits that are not very random:
  30 of 20,000 short English words shared a hash. `Probably.Hash` documents it.
- Making a binary fuse filter takes 1 KB of memory for each item, as it works on maps. For tens of millions
  of items, `:atomics` or tuples would need far less.
- `merge/5` cannot tell that a Count-Min, Misra-Gries or KLL sketch, or an IBLT, was merged before. The docs
  say to record which batches went in. A helper for that could be worth having.
- Counters take 7 bytes however low they are, so sketches with few items are mostly zeros. PostgreSQL
  compresses those, `Probably.Codec` does not.
- A stored sketch cannot change size. The row keeps its old size until its column is emptied and filled
  again.
- The Ecto types do not work inside embeds, because raw bytes are not valid JSON.

Version 1.0.0 will promise a stable API and format. Before that, the library should be used in an app for a
while.

## Ideas

- **Cuckoo filters**, which can forget items, unlike Bloom filters. Moving items around makes "never misses
  an item" much harder to prove than for a filter that is looked through afterwards.
- **[UltraLogLog](https://github.com/dynatrace-research/ultraloglog-paper)**, next to HLL. It is as accurate
  with 8 KB as HLL with 16, and a prototype merged about as fast. In PostgreSQL the gain is small, as that
  compresses HLL to 9.5 KB, and UltraLogLog not at all. Worth it for sketches kept in memory or sent around.
- **An `:atomics` backend** for concurrent writers. Lynx models atomics and explores interleavings, so a
  lock-free filter could be proven safe. Never store one directly: it changes in place, so Ecto compares a
  reference with itself and skips the update.
- **Finding similar sets among many (LSH)**, as a structure on top of MinHash.
- **Sliding windows and time decay**, which apply to most sketches.
- **The format of PostgreSQL's `hll` extension**, for unions in SQL. Out of scope for now, by decision.
- **t-digest and DDSketch** rely on floats, so little about them could be proven.

## Working with Lynx

Lynx is young, and both 0.3.0 and 0.4.0 list breaking changes. Keep it pinned to a minor version.
`mix help Lynx` prints a full guide.

Law groups run one at a time, each with 10 minutes, through `Probably.LawCase`. Lean keeps every core busy
for a group, and all of them at once timed out on GitHub's machines.

Proofs follow the compiled code. A harmless refactor, or a new Elixir or OTP release, can break one.

### Iterating on a proof

Start every law with `proof: ~LEAN"sorry"`. Lynx rejects it, but writes out the translated code, which is
what the proof has to be about.

Running a whole group for each attempt is slow. Write it out once, then check one of its files in seconds:

```console
LYNX_DEBUG=olean mix test --only laws test/laws/hll_test.exs
cd tmp/Probably.HLLLawsTest/laws-HyperLogLog
LEAN_PATH=$PWD:../../../deps/lynx/Lean/.lake/build/lib/lean \
  ELAN_TOOLCHAIN=$(cat ../../../lean-toolchain) lean HLLLemmas.lean
```

`LYNX_CACHE=0 LYNX_DEBUG=lean mix test --only laws` shows how long each law takes.

### Checking proofs with other kernels

Do this for each new structure, as some checkers refuse or never finish what Lean accepts. CI does it for
every group, in a sandbox that needs Linux. Without the sandbox:

```console
LYNX_EXPORT=tmp/export mix test --only laws
cd deps/lynx/Lean
ELAN_TOOLCHAIN=$(cat ../../../lean-toolchain) lake check --paranoid --inadvisably-no-sandbox \
  --from-export ../../../tmp/export/Probably.HLLLawsTest/laws-HyperLogLog.ndjson
```

### How the proofs are laid out

`test/laws/<sketch>/lemmas` says what a sketch looks like and when it is valid, and is shared with the codec
laws. `test/laws/<sketch>/postlude` has its other lemmas. The other folders, such as `blocks` and `sorted`,
hold lemmas that several groups use. Lynx translates only what a group's laws reach, so a folder may only
mention functions that every group using it reaches. That is why there are several.

The laws of HLL are the simplest to start with:

1. **Plain lists.** `join` is the byte-wise maximum. It is proven commutative, associative and idempotent,
   with nothing about Elixir involved.
2. **One lemma for each function**, named `*_returns`: what the translated function returns, in terms of
   those lists.
3. **`add_all_returns`:** adding a list joins the registers with registers that depend on the list alone.
   Sharding and order independence follow almost for free.
4. **The laws** are then a few lines each.

### What to prove

- **Say when an answer is yes, not only that it is yes.** A `member?` that always says yes has no false
  negatives. Ask of every sketch: would the laws still hold if `add` did nothing? Planting bugs does not
  show this, because it breaks the proof of a law that is still true.
- **Compare with a simple version in the test file.** It can be slow and naive, which makes it easy to
  trust. Each sketch has one such law.
- **State what survives every step**, when a structure is not exact. The laws of Misra-Gries say that adding
  and merging keep counts right for *any* valid sketch and any true count. By induction that covers every
  way to combine shards, which no law about two lists would.
- **Check the result instead of proving the algorithm.** Filling a binary fuse filter is intricate, and
  works by chance. As all items are looked up afterwards, the proof only needs that filling it ends with a
  table of the right size.
- **State laws over structs you build**, such as `sketch(p, registers)`, rather than any valid term. A
  struct with a stray extra key passes `valid?` but is not `===` to its round trip.
- **The laws do not cover damage.** They say that decoding is safe, not that it notices a change. A test
  damages every byte for that.

### Code that can be proven

- **Recurse over lists in code the laws reach.** `Enum` goes through a protocol and reaches every
  implementation of it. `Collectable` covers other enumerables.
- **`raise ArgumentError` pulls in much of the standard library.** Use `cutoff &ArgumentError.exception/1`
  when the laws never reach it.
- **Use `:binary.at/2` and `binary_part/3` with variable offsets.** Elixir 1.20 warns about a size variable
  in a pattern unless it is pinned, and these avoid the question.
- **Give the size when a binary starts with another binary**, as in `<<a::binary-size(i), ...>>`. Without it
  the runtime appends to a copy of `a`, which over-allocates.

### Writing proofs

- **Describe a structure as a function**, such as from a block and a word to its bits, and prove that the
  code builds the term of that function. Adding and merging became a bitwise "or" of two functions, and most
  Bloom laws then take a line or two.
- **Loops that count down need** `termination_suffix &Mod.fun/n, ~LEAN"partial_fixpoint"`. So does the HLL
  merge, which matches 32 bytes at once, as Lean ran out of time looking for what gets smaller. Other loops
  over binaries and lists do not.
- **Take preconditions apart with `andAlso_eq_true` before `cases` on a term.** Splitting a depth by type
  left a case where the size formula ran on a float. Lean accepted that while building, but only one of the
  six checkers did.
- **Float division can be proven**, unlike `log`. Lynx has exact lemmas about rounding, such as
  `div_nearest`. State steps that contain a division for any operation, as `both_some` in
  `FractionLemmas.lean` does, or some checkers try to compute it.
- **Maps enumerate in an unknown order** in Lynx, as they should. `EntryLemmas.lean` treats a map as a list
  of entries up to their order, and `MapLemmas.lean` shows that order does not matter to `===`.
- **Rewrite binds with a lemma**, such as `ok_bind`, rather than unfolding `bind`. It saves the kernel a lot
  of work, and once avoided a `deep recursion` error.
- **Use `simp (implicitDefEqProofs := false)` where the kernel is slow** and the tactics are not. `simp`
  leaves out steps that hold by definition, and the kernel then has to find them. For the HLL merge, writing
  them out took checking from 6 seconds to 0.2.
- **Chained function clauses blow up when expanded.** The `clauses` tactic in `DecodeLemmas.lean` steps
  through them one at a time.
