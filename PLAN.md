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
- Sizes take no logarithms or powers, which can differ in the last bit between machines, so that a Bloom filter made on one machine merges with one made on another. The binary fuse size table is written out for the same reason. Not Decimal, which has no logarithms and would be the first dependency. Decided on 2026-12-18.
- An option that an Ecto type does not take gets a warning when the schema compiles, rather than an error. Ecto passes its own options too, so raising would mean following every option that a new Ecto adds. Decided on 2026-12-18.
- Merging sketches of different sizes keeps raising `ArgumentError`. The README says to leave out rows of an old size when totalling them. Decided on 2026-12-18.
- The fields that settings give, such as `precision`, `size` and `width`, are public and can be read. The other fields of a sketch are internal. Each `@typedoc` says which is which. Decided on 2026-12-18.
- CI checks every law again with all six checkers that come with Lean, in a job of its own. Decided on 2026-12-18.
- KLL sizes start at 64, not 8. Below that, the limit from `error/1` could be more than the total: 147% for 10,000 items at size 8. Decided on 2026-12-18.
- `new/2` sizes Bloom filters by the exact error rate of a block, not by the usual estimate from how full blocks are on average. The estimate is too low, as fuller blocks add more errors than emptier ones save: by 0.7% at an error rate of 1% and 4.8% at 0.0001%. Being exact costs 0.15% more bits at 1% and 0.5% at 0.0001%. Done before the first release, as sizes cannot change after it. Decided on 2026-12-18.

Made while building, and open to change:

| Decision | Reason |
|---|---|
| The name is `Probably` | Calls read well: `Probably.Bloom.member?(filter, x)`. Settled on 2026-12-18 |
| Sketch cores take integer hashes; hashing happens once, in `Probably.Hash` | Lynx laws cannot range over arbitrary functions. This way the core does not depend on the hash |
| 58-bit hash from two `:erlang.phash2` calls | One call gives at most 32 bits. 58 bits stays a small integer on the BEAM, and Lynx models `phash2` exactly |
| Atoms are hashed by their name | `phash2` returns the hash of a bare atom unmixed. With atoms of four letters a Bloom filter for 1% was wrong for 10%, and MinHash found a similarity of 0.08 instead of 0.5 |
| Keep floats out of anything a law must cover | Lynx has no `:math.log`, and models `:math.pow` only in special cases. It does model `sqrt`, `floor` and `ceil` |
| HLL uses Ertl's improved estimator | No bias tables, no `log`, no switch between small and large counts |
| HLL registers are one byte each, in a binary | Constant-time reads, cheap merges and simple proofs. Costs 16 KB at precision 14 instead of 12 KB |
| HLL merges 16 registers at a time | Seven times as fast as one by one at precisions 12 and 14, on OTP 27 to 29: 18 µs instead of 135. 32 at a time would save another quarter, but leaves half a step over at precision 4. Done on 2026-12-18 |
| `Ecto.ParameterizedType` rather than `Ecto.Type` | Precision differs per field |
| Every sketch has an Ecto type of its own, such as `Probably.HLL.Ecto`. Decided by the owner on 2026-12-17 | With one type and a `:sketch` option, the other options depended on that one, and those of the wrong sketch were ignored |
| PostgreSQL is the only supported database | It is the only one the tests run on |
| An empty column only takes a sketch of the size its options ask for | The first sketch decides which ones merge later. A wrong one used to be stored, and then refused every right one |
| Bloom columns are sized by `:items` and `:error_rate`, like `new/2` | Nobody knows block counts by heart. It makes the sizes `new/2` gives part of the storage format, so a test pins them |
| `cast` accepts sketch structs only, never bytes | Cast input comes from outside, so bytes would let a form submission forge a sketch |
| Ecto is optional | The core stays free of dependencies |
| Bloom filters are blocked: an item only touches one block of 896 bits | Twice as fast to add to, as one small tuple is copied. Costs 2% more bits at an error rate of 1%, 9% at 0.01%, which `new/2` adds |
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
| A reservoir keeps the items with the lowest random numbers, rather than replacing at random | Vitter's version draws again for every merge, so a merged sample is not a function of its parts. This way merging is exact, can be repeated, and is proven |
| `add_random/3` takes the random number as an argument | Laws cannot cover `:rand`. It also samples distinct items, with the hash as the number |
| KLL decides by a hash which half of a level moves up, not by `:rand` | The same items give the same sketch, so laws and tests can cover all of it |
| KLL keeps track of how far off ranks can be, in two numbers | The limit on the error is then proven for what really happened, instead of a chance of it |
| Its lower levels keep at least a quarter of the size | The textbook shrinks them to two items. The proven limit on the error is divided by the size of the smallest level, so it would say nothing then |
| IBLT cells add numbers up instead of combining bits with exclusive or | An item that was added twice does not vanish, counts can be negative, and strings of different lengths need no padding |
| IBLT counts wrap around at 2^55 | Stopping there, as Count-Min does, would break that removing undoes adding |
| IBLTs are made for a number of differences, not cells | Nobody knows cell counts by heart. The formula was measured: less than 1 in 1,000 fails at the number asked for |
| After making a binary fuse filter, every item is looked up, and those it misses are kept in a list | Making one works by chance, after up to 32 tries. This way no item is missed whatever happens, and the proof does not depend on how the table is filled. The list has been empty in every test since the next decision |
| A binary fuse filter with segments of 512 cells or more gets one segment more than the paper's sizes | Just after segments get twice as long there are few of them, and the paper's sizes then often fail: at 11,504 items 1 attempt in 25 worked, and some sets kept 5,000 hashes in the list. Found in the final review. The spare segment costs at most 11%, at 3,400 items, and under 2% from 130,000 on |
| A binary fuse filter gets `merge: false` in its Ecto type, and `Probably.Ecto.merge/5` raises for it | It cannot be merged. The error says to make a new one and save that |
| Other contents are tuples of 56-bit integers, in a tree of tuples | Measured in `bench/bloom_representations.exs`. OTP's `:array` was slower, cannot be compared for equality, and changes inside between releases |
| Bits within a block come from a small generator, not double hashing | Double hashing repeats itself within 896 bits: at a target of 0.0001% it was wrong 33 times too often |
| Law groups run one at a time, each with 10 minutes, through `Probably.LawCase` | Lean keeps every core busy for a group. All ten at once timed out after ExUnit's 60 seconds on GitHub's 4-core machines. One at a time they take 83 seconds in all on a laptop |

## What exists

| File | What it does |
|---|---|
| `lib/probably/hash.ex` | Any term to a 58-bit integer |
| `lib/probably/hll.ex` | HyperLogLog: `new`, `add`, `add_all`, `add_hash`, `merge`, `estimate`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/bloom.ex` | Bloom filter: `new`, `sized`, `add`, `add_all`, `add_hash`, `member?`, `member_hash?`, `merge`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/count_min.ex` | Count-Min: `new`, `sized`, `add` with an amount, `add_all`, `add_hash`, `estimate`, `estimate_hash`, `merge`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/min_hash.ex` | MinHash: `new`, `add`, `add_all`, `add_hash`, `similarity`, `merge`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/misra_gries.ex` | Misra-Gries: `new`, `add` with an amount, `add_all`, `top`, `estimate`, `error`, `total`, `merge`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/binary_fuse.ex` | Binary fuse filter: `new`, `member?`, `valid?`, plus `Inspect` |
| `lib/probably/kll.ex` | KLL: `new`, `add`, `add_all`, `quantile`, `quantiles`, `at_most`, `error`, `total`, `merge`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/reservoir.ex` | Reservoir sampling: `new`, `add`, `add_all`, `add_random`, `sample`, `total`, `merge`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/iblt.ex` | IBLT: `new`, `add`, `add_all`, `remove`, `merge`, `subtract`, `difference`, `entries`, `valid?`, plus `Collectable` and `Inspect` |
| `lib/probably/item.ex` | Internal: items that are stored themselves, as bytes. For Misra-Gries and reservoirs |
| `lib/probably/blocks.ex` | Internal: the tree that Bloom filters, Count-Min and MinHash keep their contents in |
| `lib/probably/codec.ex` | Versioned binary format with a checksum, for all sketches |
| `lib/probably/ecto.ex` | `merge/5` with a row lock and optional create-if-missing |
| `lib/probably/*/ecto.ex` | The Ecto type of each sketch: its options, and whether a sketch has the size they ask for |
| `lib/probably/ecto/type.ex` | Internal: what those types have in common |
| `test/laws/*_test.exs` | The laws and their proofs: 10 for HLL, 13 for Bloom, 4 for the binary fuse filter, 15 for Count-Min, 15 for MinHash, 16 for Misra-Gries, 15 for KLL, 10 for reservoirs, 13 for IBLT and 20 for the codec |
| `test/laws/{hll,bloom,...}/lemmas/*.lean` | What sketches look like and when they are valid. Shared with the codec laws |
| `test/laws/{blocks,bytes,entries,hashes,items,kept,pairs,sorted,subsets}/*/*.lean` | Lemmas that several groups use: about the tree, binaries as bytes, maps, hashing, lists, items that are stored themselves, pairs of numbers, sorting, and lists with the same items |
| `test/laws/*/postlude/*.lean` | The other lemmas of each group |
| `test/support/law_helpers.ex` | Elixir functions that the laws of several sketches use |
| `bench/*.exs` | Timings of every sketch, and of the ways considered to hold their contents |
| `test/probably/*_test.exs` | Accuracy, format and PostgreSQL concurrency tests |

### Evidence so far

- All 131 laws verify in about 15 seconds on an Apple M5 Pro. Lean's own kernel and the five checkers bundled
  with it accept them.
- Eight deliberate bugs in HLL's merge, register update, rank, checksum and decoder were each
  rejected, and so were 14 in the Bloom filter, the decoder and the Ecto type. Of 13 more in the
  Ecto type, the laws rejected 3 and the tests the others, one of them after adding a test.
  Of 23 planted for Count-Min and the newest HLL law, the laws rejected 20 and the tests the
  other 3. Of 20 planted for MinHash, the laws rejected 17 and the tests the other 3.
  Of 23 planted for Misra-Gries, the laws rejected 20 and the tests the other 3.
  Of 25 planted when atoms, checksums and the Ecto types changed, the laws rejected 7 and the tests
  the other 18, most of them in options and in `merge/5`, which the laws do not cover.
  Of 83 planted in reservoirs, KLL, IBLT, the binary fuse filter and their storage, the laws rejected
  80. Among them were 7 changes in KLL and IBLT that the tests did not notice, such as a limit on the
  error that was too low, and 2 in how the binary fuse filter picks seeds, which tests now catch too.
  Of the other 3, the tests caught two in options, and one, numbers from too small a range in
  reservoirs, after adding a test.
  Of 12 planted in the HLL merge when it started to take 16 registers at a time, the laws rejected all,
  and so did a test that was new.
- The fast tests and the database tests pass on Elixir 1.18.4, 1.19.4 and 1.20.5, also from a clean copy
  after the last four structures.
- Bloom filters have the error rate they were made for, from 10% down to 0.0001%. The sizes from `new/2`
  are the smallest with that rate, as worked out a second way that only adds chances.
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
- Timings of reservoirs with the default size of 1,000, on the same machine: 77 ns to add, 31 µs to merge,
  27 µs to encode, 52 µs to decode, 23 KB encoded. Shares estimated from one were typically off by as much
  as theory says: 1.5 points for a share of one third.
- Timings of KLL with the default size of 200: 100 ns to add, 46 µs for a quantile, 44 µs to merge, 15 µs
  to encode, 40 µs to decode, 8.3 KB encoded. Ranks were typically off by 0.26 points, and the
  proven limit was 4.7 points after a million items.
- Timings of an IBLT for the default of 100 differences: 430 ns to add, 100 µs to find them, 25 µs to merge,
  26 µs to encode, 24 µs to decode, 6.7 KB encoded. It found no answer in at most 0.07% of runs with as
  many differences as it was made for, for numbers from 1 to 1,000.
- A binary fuse filter for a million items takes 9.2 bits for each, and 4 µs and 1 KB of memory to make.
  Looking up takes 70 ns, as long as in a Bloom filter. It was wrong for 0.38 to 0.39% of other items.
- No flipped bit in an encoded sketch goes unnoticed, for any of the nine.
- 200 merges into one PostgreSQL row, 20 at a time, lose nothing, for any sketch that can be merged. Without the
  lock, the concurrency tests fail.
- Merging 100 new items into a Bloom column takes 0.8 ms for a filter of 10,000 items, 2.8 ms for
  100,000 and 18 ms for a million, with PostgreSQL 18 on the same Apple M5 Pro. PostgreSQL does not
  compress a half-full filter. It stores one that is 1% full in an eighth of the space.
- Timings of HLL with the default precision of 14, on the same machine: 380 ns per item to add the
  first 1,000, 160 ns for 100,000 and 70 ns for a million, as registers are raised less and less
  often. 0.3 ms to estimate, 20 µs to merge, 7 µs to encode, 23 µs to decode.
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
- [ ] Making a binary fuse filter takes 1 KB of memory for each item, as it works on maps. For tens of
      millions of items, `:atomics` or tuples would need far less.
- [ ] Merging a Count-Min, Misra-Gries or KLL sketch, or an IBLT, into a column twice counts it twice. `merge/5` cannot tell, so the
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
   Count-Min, Misra-Gries, KLL and IBLT are not, so a retried job counts twice. A reservoir keeps its
   sample, but not its total. Document it on each structure.

## The families

Categories are defined by the question they answer. The fit column says how well Lynx suits each one.
For families where nothing is done yet, it is an estimate.

| Family | Question | Algorithms | Fit for proofs |
|---|---|---|---|
| Membership | Have I seen X? | Bloom (done), binary fuse (done), counting Bloom, cuckoo, quotient, xor, ribbon | Good for Bloom and for filters that are looked through afterwards, hard for cuckoo |
| Cardinality | How many distinct items? | HLL (done), UltraLogLog, CPC, KMV, Theta | Strong |
| Frequency and heavy hitters | How often, and what is in the top K? | Count-Min (done), Misra-Gries (done), Count Sketch, SpaceSaving, HeavyKeeper, Morris | Strong to best |
| Quantiles | What is the p99? | KLL (done), REQ, t-digest, DDSketch, GK | Strong for KLL, with its error as a hard limit. Poor for t-digest and DDSketch, which rely on floats |
| Similarity | How alike are two things? | MinHash (done), SimHash, LSH | Strong |
| Sampling | What is a fair subset? | Reservoir (done), weighted reservoir, VarOpt | Strong for which items are kept, given their random numbers. Not that those are random |
| Set reconciliation | What differs between two sets? | IBLT (done), PinSketch | Strong: what is in both sets cancels out exactly. Not that there is an answer |
| Vector and matrix | Can I shrink this and keep distances? | AMS, Johnson-Lindenstrauss, Frequent Directions | Not assessed. Niche, and float-heavy |

Sliding windows and time decay are modifiers that apply across families. Skip lists and treaps
are out of scope: their answers are exact, and only their running time is random.

## Next steps

### 0. Housekeeping

- [x] Run the PostgreSQL tests: done on 2026-12-17, on PostgreSQL 18.6.
- [x] Choose a license: MIT, decided 2026-12-16.
- [x] Settle the name: `probably`, on 2026-12-18. It was still free on Hex that day.
- [x] Add CI: `.github/workflows/main.yml`, written on 2026-12-17. It runs the tests with PostgreSQL
      on Elixir 1.18, 1.19 and 1.20, the laws on the versions in `.tool-versions`, and checks
      formatting and warnings, also without Ecto. Credo, Doctor and Dialyzer followed the same day,
      and on 2026-12-18 a job that checks every exported law with all six checkers, and a coverage
      report to Coveralls from the tests on Elixir 1.20. Coverage was 98.9% then.
- [x] Prepare the Hex package: metadata, docs, `CHANGELOG.md` and `VERSION`, on 2026-12-17.
- [ ] Publish 0.1.0: tag the commit `0.1.0` and run `mix hex.publish`. `CHANGELOG.md` is dated 2026-12-18.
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
      and `misfit`, and a clause of `type!` in `Probably.Ecto`.
- [x] A new sketch in the codec laws needs a file with its `round_trip` and `from_bytes_safe`, such as
      `FuseCodecLemmas.lean`, a constructor of `Sketch` and a clause in `DecodeLemmas.lean`, three lemmas
      in `EctoLemmas.lean` and three in `LawLemmas.lean` that are copies of those of the others, and its
      name in each list of `codec_test.exs`.
- [x] The Lean lemmas that mention no sketch are shared, in directories of their own. A directory may
      only mention functions that every group using it reaches, which is why there are several.

### 3. The rest of the first release

- [x] **Count-Min**, built on 2026-12-17. Never undercounts, until a counter is full at 2^56 - 1.
- [x] **MinHash**, built on 2026-12-17. Its laws go further than those of HLL: the similarity itself is
      proven to be the share of equal slots, rounded to a float, and between 0 and 1. Finding
      similar sets among many (LSH) would be a structure of its own on top.
- [x] **Misra-Gries**, built on 2026-12-17 rather than SpaceSaving, as it merges more simply. The
      *entire* guarantee is proven: no part of it relies on chance.

- [x] **Reservoir sampling, KLL, IBLT and the binary fuse filter**, built on 2026-12-17 at the
      owner's request, from the list below.

### Later

- Cuckoo filters, which can forget items, unlike Bloom filters. Moving items around makes "never misses
  an item" much harder to prove than for a filter that is looked through afterwards.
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
`LAWS=0 mix test test/probably` leaves Lynx and the laws out, which is what CI does. From Elixir 1.19 on, `LAWS=0 mix test` does too. `mix help Lynx` prints a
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

The sandbox it would use otherwise needs Linux. CI does this for every group, in the sandbox, in the
job `independent_checks`.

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
- **Check the result instead of proving the algorithm.** Filling a binary fuse filter is intricate, and
  works by chance. As all items are looked up afterwards, the proof only needs that filling it ends with
  a table of the right size.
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
  over binaries and lists did not, but for the HLL merge, which matches 32 bytes at once. Lean ran
  out of time looking for what gets smaller.
- **Use `simp (implicitDefEqProofs := false)` where the kernel is slow** and the tactics are not. `simp`
  leaves out steps that hold by definition, and the kernel then has to find them. For the HLL merge,
  writing them out took checking from 6 seconds to 0.2.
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

- **Oldest supported Elixir.** Lynx needs 1.18, but only for tests.
- **One package or two?** Ecto support could move to `probably_ecto` if the optional dependency
  becomes awkward.
