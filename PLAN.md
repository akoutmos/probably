# Plan

Where this project stands, what was decided and why, and what comes next. Written on
2026-12-16 as a handoff, so it assumes no knowledge of the conversation it came from.

`README.md` and `guides` are for users of the library. This file is for whoever builds it.

## Goal

A library of probabilistic data structures for Elixir that is:

1. **Pure Elixir.** No NIFs and no runtime dependencies.
2. **Formally verified where possible**, with [Lynx](https://github.com/josevalim/lynx).
3. **Ready for production**, including storing sketches in a database.
4. **Broad**, covering most families of these algorithms over time.

The proofs are what sets it apart. Pure Elixir alone does not: ExDataSketch runs without its Rust
backend, and Approx is pure Elixir too.

## Decisions

Made by the owner:

- Pure Elixir, verified with Lynx, aimed at production use.
- Sketches can be Ecto columns.
- Stored sketches are updated through a helper, `Probably.Ecto.merge`, that locks the row.
- Merging happens in Elixir, not in SQL, so that Lynx covers as much as possible.
- HyperLogLog stays for the first release, rather than UltraLogLog. Decided on 2026-12-17, see Later.

Made while building, and open to change:

| Decision | Reason |
|---|---|
| Working name `Probably` | Calls read well: `Probably.member?(filter, x)`. Not confirmed, see open questions |
| Sketch cores take integer hashes; hashing happens once, in `Probably.Hash` | Lynx laws cannot range over arbitrary functions. This way the core does not depend on the hash |
| 58-bit hash from two `:erlang.phash2` calls | One call gives at most 32 bits. 58 bits stays a small integer on the BEAM, and Lynx models `phash2` exactly |
| Atoms are hashed by their name | `phash2` returns the hash of a bare atom unmixed. With atoms of four letters a Bloom filter for 1% was wrong for 10%, and MinHash found a similarity of 0.08 instead of 0.5 |
| Keep floats out of anything a law must cover | Lynx has no `:math.log`, and models `:math.pow` only in special cases. It does model `sqrt`, `floor` and `ceil` |
| HLL uses Ertl's improved estimator | No bias tables, no `log`, no switch between small and large counts |
| HLL registers are one byte each, in a binary | Constant-time reads, cheap merges and simple proofs. Costs 16 KB at precision 14 instead of 12 KB |
| `Ecto.ParameterizedType` rather than `Ecto.Type` | Precision differs per field |
| Every sketch has an Ecto type of its own, such as `Probably.HLL.Ecto`. Decided by the owner on 2026-12-17 | With one type and a `:sketch` option, the other options depended on that one, and those of the wrong sketch were ignored |
| PostgreSQL is the only supported database | It is the only one the tests run on |
| An empty column only takes a sketch of the size its options ask for | The first sketch decides which ones merge later. A wrong one used to be stored, and then refused every right one |
| Bloom columns are sized by `:items` and `:error_rate`, like `new/2` | Nobody knows block counts by heart. It makes the sizes `new/2` gives part of the storage format, so a test pins them |
| `cast` accepts sketch structs only, never bytes | Cast input comes from outside, so bytes would let a form submission forge a sketch |
| Ecto is optional | The core stays free of dependencies |
| Bloom filters are blocked: an item only touches one block of 896 bits | Twice as fast to add to, as one small tuple is copied. Costs 2% more bits at an error rate of 1%, 8% at 0.01%, which `new/2` adds |
| Count-Min counters stop at their maximum | They could not wrap without undercounting. With 56 bits the maximum is 72 quadrillion, so it hardly matters |
| Count-Min is not blocked: an item's counters can be anywhere in their rows | Blocks would save time, but the textbook guarantee relies on independent rows |
| Its columns come from a generator seeded by both halves of the hash | Double hashing made all 4 rows of 16 collide 250 times too often. The generator did as well as a separate hash per row |
| Its options are an error and a confidence, like Apache DataSketches | Nobody knows widths and depths by heart |
| The checksum covers the number of the sketch too | Contents of Count-Min look like those of a Bloom filter, so one flipped bit turned one into the other |
| MinHash gives every item to one slot, not to all of them | "One permutation hashing". Just as accurate, better for small sets, and adding does not slow down with the number of slots. Slots that are empty in both sketches do not count, which keeps it free of bias |
| MinHash keeps the highest hash of a slot, not the lowest | It works the same mirrored, and leaves zero for an empty slot, as everywhere else in `Probably.Blocks` |
| Misra-Gries items are strings and 64-bit integers only | It stores the items themselves. Reading back arbitrary terms would let a stored value create atoms, and could not be proven safe. It can be relaxed later |
| Misra-Gries fills to twice its size before it cuts back | The textbook cuts at every new item once full. With amounts other than 1 that took up to 30 µs per item, against 0.2 µs. The guarantee is the same, and the error lower |
| Misra-Gries raises when the total passes 2^56 - 1 | Stopping there, as Count-Min does, would break the promise on its error |
| Other contents are tuples of 56-bit integers, in a tree of tuples | Measured in `bench/bloom_representations.exs`. OTP's `:array` was slower, cannot be compared for equality, and changes inside between releases |
| Bits within a block come from a small generator, not double hashing | Double hashing repeats itself within 896 bits: at a target of 0.0001% it was wrong 33 times too often |

## What exists

| File | What it does |
|---|---|
| `lib/probably/hash.ex` | Any term to a 58-bit integer |
| `lib/probably/hll.ex` | HyperLogLog: `new`, `add`, `add_all`, `add_hash`, `merge`, `estimate`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/bloom.ex` | Bloom filter: `new`, `sized`, `add`, `add_all`, `add_hash`, `member?`, `member_hash?`, `merge`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/count_min.ex` | Count-Min: `new`, `sized`, `add` with an amount, `add_all`, `add_hash`, `estimate`, `estimate_hash`, `merge`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/min_hash.ex` | MinHash: `new`, `add`, `add_all`, `add_hash`, `similarity`, `merge`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/misra_gries.ex` | Misra-Gries: `new`, `add` with an amount, `add_all`, `top`, `estimate`, `error`, `total`, `merge`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/blocks.ex` | Internal: the tree that Bloom filters, Count-Min and MinHash keep their contents in |
| `lib/probably/codec.ex` | Versioned binary format with a checksum, for all sketches |
| `lib/probably/ecto.ex` | `merge/5` with a row lock and optional create-if-missing |
| `lib/probably/*/ecto.ex` | The Ecto type of each sketch: its options, and whether a sketch has the size they ask for |
| `lib/probably/ecto/type.ex` | Internal: what those types have in common |
| `test/laws/{hll,bloom,count_min,min_hash,misra_gries,codec}_test.exs` | The 10, 13, 15, 15, 16 and 12 laws and their proofs |
| `test/laws/{hll,bloom,count_min,min_hash,misra_gries}/lemmas/*.lean` | What sketches look like and when they are valid. Shared with the codec laws |
| `test/laws/{blocks,items,pairs}/*/*.lean` | Lemmas that several groups use: about the tree, hashing and lists, and pairs of numbers |
| `test/laws/*/postlude/*.lean` | The other lemmas of each group |
| `test/support/law_helpers.ex` | Elixir functions that the laws of several sketches use |
| `bench/*.exs` | Timings of every sketch, and of the ways considered to hold their contents |
| `test/probably/*_test.exs` | Accuracy, format and PostgreSQL concurrency tests |

### Evidence so far

- All 81 laws verify in under 30 seconds. Lean's own kernel and the five checkers bundled
  with it accept them.
- Eight deliberate bugs in HLL's merge, register update, rank, checksum and decoder were each
  rejected, and so were 14 in the Bloom filter, the decoder and the Ecto type. Of 13 more in the
  Ecto type, the laws rejected 3 and the tests the others, one of them after adding a test.
  Of 23 planted for Count-Min and the newest HLL law, the laws rejected 20 and the tests the
  other 3. Of 20 planted for MinHash, the laws rejected 17 and the tests the other 3.
  Of 23 planted for Misra-Gries, the laws rejected 20 and the tests the other 3.
  Of 25 planted when atoms, checksums and the Ecto types changed, the laws rejected 7 and the tests
  the other 18, most of them in options and in `merge/5`, which the laws do not cover.
- The fast tests and the database tests pass on Elixir 1.18.4, 1.19.4 and 1.20.5.
- Bloom filters have the error rate they were made for, from 10% down to 0.0001%.
- Timings of a Bloom filter for a million items at 1%, on an Apple M5 Pro, hashing included: 240 ns
  to add, 70 ns to look up, 1.3 ms to merge, 1.8 ms to encode, 7.5 ms to decode. It takes 1.5 MB in
  memory and 1.2 MB encoded.
- Timings of Count-Min with the defaults, for a million short strings on the same machine: 230 ns to
  add, 80 ns to estimate, 0.1 ms to merge or encode, 0.2 ms to decode. It takes 120 KB in memory and
  95 KB encoded.
- On 100,000 items with skewed counts, 99% of Count-Min estimates were too high by at most
  a quarter of what was allowed at an error of 1%, and a fifth at 0.1%. None went over.
- Merging 100 new items into a Count-Min column takes 2 to 5 ms. PostgreSQL stores an empty sketch
  in 10 KB and one of a million distinct items in 26 KB.
- Timings of MinHash with the default of 1,024 slots on the same machine: 57 ns to add, 3 µs to compare,
  8 µs to merge, 9 µs to encode, 20 µs to decode. It takes 9 KB in memory and 7 KB encoded, and a
  merge into a column takes under 1 ms.
- The typical error of MinHash follows `sqrt(j * (1 - j) / slots)` for a similarity of `j`, at most 6%
  above it, and without bias. Measured with 3,000 pairs of sets each, for 256 to 4,096 slots and for
  sets that are 1%, 33% and 82% similar.
- Timings of Misra-Gries with the default size of 100, on the same machine: 150 to 230 ns to add,
  8 µs for the top 10, 9 µs to merge, 10 µs to encode, 7 µs to decode. A sketch of 94 page names is
  1.9 KB encoded, and a merge into a column takes 0.6 ms.
- The error of Misra-Gries was about half of what is allowed on skewed items and on items that are all
  different, and two thirds with random amounts.
- No flipped bit in an encoded sketch goes unnoticed, for any of the five.
- 200 merges into one PostgreSQL row, 20 at a time, lose nothing, for any sketch. Without the
  lock, the concurrency tests fail.
- Merging 100 new items into a Bloom column takes 0.8 ms for a filter of 10,000 items, 2.8 ms for
  100,000 and 18 ms for a million, with PostgreSQL 18 on the same Apple M5 Pro. PostgreSQL does not
  compress a half-full filter. It stores one that is 1% full in an eighth of the space.
- Timings of HLL with the default precision of 14, on the same machine: 380 ns per item to add the
  first 1,000, 160 ns for 100,000 and 70 ns for a million, as registers are raised less and less
  often. 0.3 ms to estimate, 0.2 ms to merge, 7 µs to encode, 23 µs to decode.
- The typical error of HLL was 2.2 to 3.2% at precision 10, 1.2 to 1.6% at 12 and 0.5 to 0.8% at 14,
  for 100 to 100,000 items. That is within the 3.3%, 1.6% and 0.8% that theory promises.
- A precision-14 sketch is 16,396 bytes. PostgreSQL compressed it to 0.5 KB for 100 items and
  9.6 KB for a million.

### Known gaps

- [ ] The laws have only run on Elixir 1.20.5 with OTP 29.1.2. The database tests have run on
      PostgreSQL 18, and on 16 before Bloom filters were added.
- [ ] No published docs.
- [ ] An atom inside another term, such as `{:event, :login}`, is still hashed from 28 bits that are not
      very random: 30 of 20,000 short English words shared a hash. It is documented in `Probably.Hash`.
- [ ] CI has not run on GitHub yet. Its steps were run one by one on macOS.
- [ ] Merging a Count-Min or Misra-Gries sketch into a column twice counts it twice. `merge/5` cannot tell, so the
      docs say to record which batches went in. A helper for that could be worth having.
- [ ] Counters take 7 bytes however low they are, so sketches with few items are mostly zeros.
      PostgreSQL compresses those, `Probably.Codec` does not.
- [ ] A stored sketch cannot change size. The row keeps its old size until its column is emptied
      and filled again.
- [ ] The laws cover `add/2` and `add_all/2`, not the `Collectable` path around them.
- [ ] `new/2` of Bloom and Count-Min is tested only, as it computes a size with floats. Their laws
      start at `sized/2`.
- [ ] `estimate/1` is tested only. Its loops over floats have no termination proof.
- [ ] The Ecto types are not supported inside embeds, because raw bytes are not valid JSON.

## Rules worth keeping

1. **Say "proven" only for what a law states.** Accuracy ("HLL is within 1%") is a claim about
   random hashes. Test it statistically and never call it verified. The same goes for anything
   the database does. "Verified codec" is true; "verified persistence" is not.
2. **Never change what a stored byte means.** Add a format version and keep decoding the old one.
   Golden tests for every sketch guard this. ExDataSketch 0.10.1 changed its UltraLogLog format, and
   older sketches had to be rebuilt.
3. **Never load, change and save a stored sketch.** Two processes doing it lose items. In a Bloom
   filter that means false negatives, the one thing it promises not to have.
4. **Check that proofs can fail.** Break the code on purpose for each new structure.
5. **Know which merges can be retried.** HLL, Bloom and MinHash merges are idempotent. Those of
   Count-Min and Misra-Gries are not, so a retried job counts twice. Document it on each structure.

## The families

Categories are defined by the question they answer. The fit column estimates how well Lynx suits
each one. HLL, Bloom, Count-Min, MinHash and Misra-Gries have been tried.

| Family | Question | Algorithms | Fit for proofs |
|---|---|---|---|
| Membership | Have I seen X? | Bloom (done), counting Bloom, cuckoo, quotient, xor, binary fuse, ribbon | Good for Bloom, hard for cuckoo |
| Cardinality | How many distinct items? | HLL (done), UltraLogLog, CPC, KMV, Theta | Strong |
| Frequency and heavy hitters | How often, and what is in the top K? | Count-Min (done), Misra-Gries (done), Count Sketch, SpaceSaving, HeavyKeeper, Morris | Strong to best |
| Quantiles | What is the p99? | KLL, REQ, t-digest, DDSketch, GK | Poor for t-digest and DDSketch, which rely on floats |
| Similarity | How alike are two things? | MinHash (done), SimHash, LSH | Strong |
| Sampling | What is a fair subset? | Reservoir, weighted reservoir, VarOpt | Partial: size and membership, not uniformity |
| Set reconciliation | What differs between two sets? | IBLT, PinSketch | Not assessed |
| Vector and matrix | Can I shrink this and keep distances? | AMS, Johnson-Lindenstrauss, Frequent Directions | Not assessed. Niche, and float-heavy |

Sliding windows and time decay are modifiers that apply across families. Skip lists and treaps
are out of scope: their answers are exact, and only their running time is random.

## Next steps

### 0. Housekeeping

- [x] Run the PostgreSQL tests: done on 2026-12-17, on PostgreSQL 18.6.
- [x] Choose a license: MIT, decided 2026-12-16.
- [ ] Settle the name. `probably` was free on Hex on 2026-12-16.
- [x] Add CI: `.github/workflows/main.yml`, written on 2026-12-17. It runs the tests with PostgreSQL
      on Elixir 1.18, 1.19 and 1.20, the laws on the versions in `.tool-versions`, and checks
      formatting and warnings, also without Ecto. Credo, Doctor and Dialyzer followed the same day.
- [x] Prepare the Hex package: metadata, docs, `CHANGELOG.md` and `VERSION`, on 2026-12-17.
- [ ] Publish 0.1.0: put a date in `CHANGELOG.md`, tag the commit `0.1.0` and run `mix hex.publish`.
- [ ] Use it in an app for a while before calling it 1.0.0, which promises a stable API and format.

### 1. Bloom filter: done

Built on 2026-12-16, with two changes to the original plan: a generator instead of double hashing,
and a law that compares `member?` with a textbook filter. Without that law, a `member?` that always
says yes would pass every other one.

### 2. Make room for more than one sketch

The second sketch is the time to do this, not before.

- [ ] Add a behaviour for what sketches share: merge, encode, decode, valid. One behaviour for
      every operation will not fit, since a static filter has no `add`, for example.
- [x] `Probably.Codec` handles every sketch, with ordinary function clauses rather than
      `module.decode(...)`, because dynamic calls put the code at a harder level in Lynx.
- [x] Every sketch has an Ecto type, since 2026-12-17. A new one needs a module with `init`, `fits?`
      and `misfit`, a clause of `type!` in `Probably.Ecto`, and three lemmas in `EctoLemmas.lean` that
      are copies of those of the others.
- [x] The Lean lemmas that mention no sketch are shared, in directories of their own. A directory may
      only mention functions that every group using it reaches, which is why there are several.

### 3. The rest of the first release

- [x] **Count-Min**, built on 2026-12-17. Never undercounts, until a counter is full at 2^56 - 1.
- [x] **MinHash**, built on 2026-12-17. Its laws go further than those of HLL: the similarity itself is
      proven to be the share of equal slots, rounded to a float, and between 0 and 1. Finding
      similar sets among many (LSH) would be a structure of its own on top.
- [x] **Misra-Gries**, built on 2026-12-17 rather than SpaceSaving, as it merges more simply. The
      *entire* guarantee is proven: no part of it relies on chance.

### Later

- KLL, reservoir sampling, IBLT, cuckoo and binary fuse filters.
- [UltraLogLog](https://github.com/dynatrace-research/ultraloglog-paper), next to HLL and with a number
  of its own in the storage format. It also takes a byte per register, but is off by `0.78 / sqrt(m)`
  instead of `1.04 / sqrt(m)`, so 8 KB do what takes HLL 16 KB. A prototype confirmed that, and merged
  about as fast. In PostgreSQL the gain is small: it compresses HLL to 9.5 KB, and UltraLogLog not at
  all. The estimate is more complex, and its floats are not covered by proofs. Worth it for sketches
  kept in memory or sent around.
- An `:atomics` backend for concurrent writers. Lynx models atomics and explores interleavings,
  so a lock-free filter could be proven safe. Never store one directly: it changes in place, so
  Ecto compares a reference with itself and skips the update. Convert it to an immutable sketch
  first.
- Reading and writing the format of PostgreSQL's `hll` extension, for unions in SQL. Out of scope
  for now, by decision.

## Working with Lynx

Lynx 0.4.0 is weeks old, and both 0.3.0 and 0.4.0 list breaking changes. Keep it pinned to
`~> 0.4.0`.

### Setup

Install [Elan](https://github.com/leanprover/elan), which reads `lean-toolchain`. The first
`mix test` compiles Lynx's Lean code, which took about seven minutes on a small cloud machine and 90
seconds on an Apple M5 Pro. That is so even with `--exclude laws`, as compiling Lynx needs Lean.
`LAWS=0 mix test test/probably` leaves Lynx out, which is what CI does. `mix help Lynx` prints a
full guide.

```console
mix test --exclude laws                      # fast tests
mix test --only laws                         # proofs
LYNX_CACHE=0 LYNX_DEBUG=lean mix test --only laws   # with timings, and the Lean source in tmp/
DATABASE_URL=ecto://postgres:postgres@localhost/probably_test mix test   # everything
```

### Iterating on a proof

Running a whole group for each attempt is slow. Export it once, then check one file in seconds:

```console
LYNX_DEBUG=olean mix test --only laws
cd tmp/Probably.HLLLawsTest/laws-HyperLogLog
LEAN_PATH=$PWD:../../../deps/lynx/Lean/.lake/build/lib/lean \
  ELAN_TOOLCHAIN=$(cat ../../../lean-toolchain) lean Scratch.lean
```

Start every law with `proof: ~LEAN"sorry"`. Lynx rejects it, but writes out the translated code,
which is what the proof has to be about.

### Checking proofs with other kernels

Each group of laws can be exported and checked without Lynx, in under a minute:

```console
LYNX_EXPORT=tmp/export mix test --only laws
cd deps/lynx/Lean
ELAN_TOOLCHAIN=$(cat ../../../lean-toolchain) lake check --paranoid --inadvisably-no-sandbox \
  --from-export ../../../tmp/export/Probably.CountMinLawsTest/laws-CountMin.ndjson
```

The sandbox it would use otherwise needs Linux.

### How the HLL proofs are layered

1. **Plain lists.** `join` is the byte-wise maximum. Prove it commutative, associative and
   idempotent, with nothing about Elixir involved.
2. **One lemma per function**, named `*_returns`: what the translated function returns, in terms
   of those lists.
3. **`add_all_returns`:** adding a list joins the registers with registers that depend on the
   list alone. Sharding and order independence follow almost for free.
4. **Laws** are then a few lines each.

### Lessons learned

- **Describe a structure as a function**, such as from a block and a word to its bits, and prove
  that the code builds the term of that function. Adding and merging became a bitwise "or" of two
  functions, and most Bloom laws then take a line or two.
- **Say when an answer is yes, not only that it is yes.** See step 1 above. Ask of every sketch:
  would the laws still hold if `add` did nothing? For HLL they did, until
  `registers_hold_the_highest_rank`. Planting bugs does not show this, because it breaks the proof
  of a law that is still true.
- **Compare with a simple version in the test file.** It can be slow and naive, which makes it easy
  to trust. Each sketch has one such law.
- **Take preconditions apart with `andAlso_eq_true` before `cases` on a term.** Splitting a depth by
  type left a case where the size formula ran on a float. Lean accepted that while
  building, but only one of the six checkers did. Others ran out of fuel or never finished.
  Run the checkers for each new structure (commands below).
- **Float division can be proven**, unlike `log`. Lynx has exact lemmas about rounding, such as
  `div_nearest`. State steps that contain a division for any operation, as `both_some` in
  `FractionLemmas.lean` does, or some checkers try to compute it.
- **State what survives every step**, when a structure is not exact. The laws of Misra-Gries say that
  adding and merging keep counts right for *any* valid sketch and any true count. By induction that
  covers every way to combine shards, which no law about two lists would.
- **Maps enumerate in an unknown order** in Lynx, as they should. `EntryLemmas.lean` treats a map as a
  list of entries up to their order, and `MapLemmas.lean` shows that order does not matter to `===`.
- **The laws do not cover damage.** They say that decoding is safe, not that it notices a change.
  The test that damages every byte found that a Count-Min sketch could turn into a Bloom filter.
- **Lynx translates only what a group's laws reach**, so a lemma can be shared between groups only
  if each of them reaches the functions it mentions.
- **Rewrite binds with a lemma**, such as `ok_bind`, rather than unfolding `bind`. It saves the
  kernel a lot of work, and once avoided a `deep recursion` error.
- **Give the size when a binary starts with another binary**, as in `<<a::binary-size(i), ...>>`.
  Without it the runtime appends to a copy of `a`, which over-allocates.
- **State laws over structs you build**, such as `sketch(p, registers)`, rather than any valid
  term. A struct with a stray extra key passes `valid?` but is not `===` to its round trip.
- **Recurse over lists in code the laws reach.** `Enum` goes through a protocol and reaches every
  implementation of it. `Collectable` covers other enumerables.
- **`raise ArgumentError` pulls in much of the standard library.** Use
  `cutoff &ArgumentError.exception/1` when the laws never reach it.
- **Loops that count down need** `termination_suffix &Mod.fun/n, ~LEAN"partial_fixpoint"`. Loops
  over binaries and lists did not.
- **Chained function clauses blow up when expanded.** The `clauses` tactic in `CodecLemmas.lean`
  steps through them one at a time.
- **Use `:binary.at/2` and `binary_part/3` with variable offsets.** Elixir 1.20 warns about a
  size variable in a pattern unless it is pinned, and these avoid the question.
- **Proofs follow the compiled code.** A harmless refactor, or a new Elixir or OTP release, can
  break one.

## Prior art

| Library | Notes |
|---|---|
| [ExDataSketch](https://github.com/thanos/ex_data_sketch) 0.10.2 | The broadest: 15 algorithms, optional Rust. Its Ecto support is a key-value table with locked merges, not a field type. No Lynx in its source. MinHash and VarOpt are planned |
| [Approx](https://hex.pm/packages/approx) 0.1.0 | Pure Elixir, smaller. Includes MinHash and reservoir sampling |
| [Fate](https://hex.pm/packages/fate) 0.1.0 | Bloom, cuckoo and HLL on `:atomics` |
| [Prolly](https://github.com/ckampfe/prolly) | Bloom, Count-Min, HLL and KMV, written for readability |
| [Apache DataSketches](https://datasketches.apache.org) | The reference implementation for many of these, in Java, C++ and Python |
| [Ceramist](https://github.com/certichain/ceramist) | Bloom, counting, quotient and blocked filters verified in Coq, including false positive rates |

## Open questions

- **Name.** `probably` was free on Hex on 2026-12-16. `roughly` was the runner-up.
- **Oldest supported Elixir.** Lynx needs 1.18, but only for tests.
- **One package or two?** Ecto support could move to `probably_ecto` if the optional dependency
  becomes awkward.
