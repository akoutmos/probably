# Plan

Where this project stands, what was decided and why, and what comes next. Written on
2026-12-16 as a handoff, so it assumes no knowledge of the conversation it came from.

`README.md` is for users of the library. This file is for whoever builds it.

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

Made while building, and open to change:

| Decision | Reason |
|---|---|
| Working name `Probably` | Calls read well: `Probably.member?(filter, x)`. Not confirmed, see open questions |
| Sketch cores take integer hashes; hashing happens once, in `Probably.Hash` | Lynx laws cannot range over arbitrary functions. This way the core does not depend on the hash |
| 58-bit hash from two `:erlang.phash2` calls | One call gives at most 32 bits. 58 bits stays a small integer on the BEAM, and Lynx models `phash2` exactly |
| Keep floats out of anything a law must cover | Lynx has no `:math.log`, and models `:math.pow` only in special cases. It does model `sqrt`, `floor` and `ceil` |
| HLL uses Ertl's improved estimator | No bias tables, no `log`, no switch between small and large counts |
| HLL registers are one byte each, in a binary | Constant-time reads, cheap merges and simple proofs. Costs 16 KB at precision 14 instead of 12 KB |
| `Ecto.ParameterizedType` rather than `Ecto.Type` | Precision differs per field |
| An empty column only takes a sketch of the size its options ask for | The first sketch decides which ones merge later. A wrong one used to be stored, and then refused every right one |
| Bloom columns are sized by `:items` and `:error_rate`, like `new/2` | Nobody knows block counts by heart. It makes the sizes `new/2` gives part of the storage format, so a test pins them |
| `cast` accepts sketch structs only, never bytes | Cast input comes from outside, so bytes would let a form submission forge a sketch |
| Ecto is optional | The core stays free of dependencies |
| Bloom filters are blocked: an item only touches one block of 896 bits | Twice as fast to add to, as one small tuple is copied. Costs 2% more bits at an error rate of 1%, 8% at 0.01%, which `new/2` adds |
| Their blocks are tuples of 56-bit integers, in a tree of tuples | Measured in `bench/bloom_representations.exs`. OTP's `:array` was slower, cannot be compared for equality, and changes inside between releases |
| Bits within a block come from a small generator, not double hashing | Double hashing repeats itself within 896 bits: at a target of 0.0001% it was wrong 33 times too often |

## What exists

| File | What it does |
|---|---|
| `lib/probably/hash.ex` | Any term to a 58-bit integer |
| `lib/probably/hll.ex` | HyperLogLog: `new`, `add`, `add_all`, `add_hash`, `merge`, `estimate`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/bloom.ex` | Bloom filter: `new`, `sized`, `add`, `add_all`, `add_hash`, `member?`, `member_hash?`, `merge`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/codec.ex` | Versioned binary format with a checksum, for both sketches |
| `lib/probably/ecto.ex` | Ecto type for both sketches, and `merge/5` with a row lock and optional create-if-missing |
| `test/laws/{hll,bloom,codec}_test.exs` | The 8, 13 and 6 laws and their proofs |
| `test/laws/{hll,bloom}/lemmas/*.lean` | What sketches look like and when they are valid. Shared with the codec laws |
| `test/laws/*/postlude/*.lean` | The other lemmas of each group |
| `bench/*.exs` | Timings of Bloom filters, and of the ways considered to hold their bits |
| `test/probably/*_test.exs` | Accuracy, format and PostgreSQL concurrency tests |

### Evidence so far

- All 27 laws verify in under 15 seconds. Lean's own kernel and its two bundled independent
  checkers accept them.
- Eight deliberate bugs in HLL's merge, register update, rank, checksum and decoder were each
  rejected, and so were 14 in the Bloom filter, the decoder and the Ecto type. Of 13 more in the
  Ecto type, the laws rejected 3 and the tests the others, one of them after adding a test.
- The fast tests and the database tests pass on Elixir 1.18.4, 1.19.4 and 1.20.5.
- Bloom filters have the error rate they were made for, from 10% down to 0.0001%.
- Timings of a Bloom filter for a million items at 1%, on an Apple M5 Pro, hashing included: 240 ns
  to add, 70 ns to look up, 1.3 ms to merge, 1.8 ms to encode, 7.5 ms to decode. It takes 1.5 MB in
  memory and 1.2 MB encoded.
- 200 merges into one PostgreSQL row, 20 at a time, lose nothing, for either sketch. Without the
  lock, the concurrency tests fail.
- Merging 100 new items into a Bloom column takes 0.8 ms for a filter of 10,000 items, 2.8 ms for
  100,000 and 18 ms for a million, with PostgreSQL 18 on the same Apple M5 Pro. PostgreSQL does not
  compress a half-full filter. It stores one that is 1% full in an eighth of the space.
- Rough timings at precision 14, on a two-core cloud machine: merge 0.4 ms, estimate 0.7 ms,
  encode 0.01 ms, decode 0.04 ms, and under 1 µs per item added in batches of 1,000 or more.
- A precision-14 sketch is 16,396 bytes. PostgreSQL compressed it to 0.5 KB for 100 items and
  9.6 KB for a million.

### Known gaps

- [ ] The laws have only run on Elixir 1.20.5 with OTP 29.1.2. The database tests have run on
      PostgreSQL 18, and on 16 before Bloom filters were added.
- [ ] No CI, no benchmarks of HLL, no published docs.
- [ ] A stored sketch cannot change size. The row keeps its old size until its column is emptied
      and filled again.
- [ ] The laws cover `add/2` and `add_all/2`, not the `Collectable` path around them.
- [ ] `Bloom.new/2` is tested only, as computing a size takes floats. The laws start at `sized/2`.
- [ ] `estimate/1` is tested only. Its loops over floats have no termination proof.
- [ ] `Probably.Ecto` is not supported inside embeds, because raw bytes are not valid JSON.
- [ ] `Probably.Ecto.merge/5` is untested on MySQL, where `:conflict_target` cannot work.

## Rules worth keeping

1. **Say "proven" only for what a law states.** Accuracy ("HLL is within 1%") is a claim about
   random hashes. Test it statistically and never call it verified. The same goes for anything
   the database does. "Verified codec" is true; "verified persistence" is not.
2. **Never change what a stored byte means.** Add a format version and keep decoding the old one.
   The golden tests in `hll_test.exs` and `bloom_test.exs` guard this. ExDataSketch 0.10.1 changed its UltraLogLog
   format, and older sketches had to be rebuilt.
3. **Never load, change and save a stored sketch.** Two processes doing it lose items. In a Bloom
   filter that means false negatives, the one thing it promises not to have.
4. **Check that proofs can fail.** Break the code on purpose for each new structure.
5. **Know which merges can be retried.** HLL, Bloom and MinHash merges are idempotent. Count-Min
   merges are not, so a retried job counts twice. Document it on each structure.

## The families

Categories are defined by the question they answer. The fit column estimates how well Lynx suits
each one. Only HLL and Bloom have been tried.

| Family | Question | Algorithms | Fit for proofs |
|---|---|---|---|
| Membership | Have I seen X? | Bloom (done), counting Bloom, cuckoo, quotient, xor, binary fuse, ribbon | Good for Bloom, hard for cuckoo |
| Cardinality | How many distinct items? | HLL (done), UltraLogLog, CPC, KMV, Theta | Strong |
| Frequency and heavy hitters | How often, and what is in the top K? | Count-Min, Count Sketch, SpaceSaving, Misra-Gries, HeavyKeeper, Morris | Strong to best |
| Quantiles | What is the p99? | KLL, REQ, t-digest, DDSketch, GK | Poor for t-digest and DDSketch, which rely on floats |
| Similarity | How alike are two things? | MinHash, SimHash, LSH | Strong |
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
- [ ] Add CI: fast tests on Elixir 1.18, 1.19 and 1.20, laws on one version, and PostgreSQL as a
      service.

### 1. Bloom filter: done

Built on 2026-12-16, with two changes to the original plan: a generator instead of double hashing,
and a law that compares `member?` with a textbook filter. Without that law, a `member?` that always
says yes would pass every other one.

### 2. Make room for more than one sketch

The second sketch is the time to do this, not before.

- [ ] Add a behaviour for what sketches share: merge, encode, decode, valid. One behaviour for
      every operation will not fit, since a static filter has no `add`, for example.
- [x] `Probably.Codec` handles both sketches, with ordinary function clauses rather than
      `module.decode(...)`, because dynamic calls put the code at a harder level in Lynx.
- [x] `Probably.Ecto` does too, since 2026-12-17. Options are specific to each sketch. A new one
      needs clauses for `init`, `fits?`, `misfit` and `merged`. Loading and dumping only compare the
      kind, so their lemmas in `EctoLemmas.lean` need a case each.
- [ ] Move the Lean lemmas that mention no sketch into a shared directory. `hash_returns` and
      `proper_list` are now written twice. `postlude` takes a list of directories, which is how the
      codec laws use the lemmas of both sketches.

### 3. The rest of the first release

- [ ] **Count-Min.** Never undercounts. Decide what happens when a counter is full, and state it
      in the law.
- [ ] **MinHash.** Close to HLL: a minimum per slot instead of a maximum, so most of the `join`
      lemmas carry over in shape.
- [ ] **SpaceSaving or Misra-Gries.** Deterministic, so the *entire* error bound could be proven.
      Probably the most impressive claim available.

### Later

- KLL, reservoir sampling, IBLT, cuckoo and binary fuse filters.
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
`mix test` compiles Lynx's Lean code, which took about seven minutes. `mix help Lynx` prints a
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
- **Say when an answer is yes, not only that it is yes.** See step 1 above.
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
