# What is proven

Tests try some inputs. A proof covers all of them. The laws in `test/laws` are checked by
[Lynx](https://github.com/josevalim/lynx), which translates the compiled code to
[Lean](https://lean-lang.org) and verifies a proof about it. Lean's kernel accepts every proof, and
so do the five other checkers that come with it. CI runs all six on every change. What is left to
trust is the translation.

This page lists what each law says, and what is only tested. The names in the tables are those of the
laws.

## Every sketch

| Proven for each sketch | Law |
|---|---|
| Merging shards gives exactly the sketch of all the items, in any order [1] | `sharding_is_exact`, `order_is_irrelevant` |
| Merging is commutative and associative [1] | `merge_commutes`, `merge_associates` |
| Merging an empty sketch changes nothing [3] | `merging_an_empty_sketch_changes_nothing` |
| Adding or merging again changes nothing [2] | `adding_twice_changes_nothing`, `merge_is_idempotent` |
| New sketches are valid, and adding and merging keep them so | `new_is_valid`, `add_stays_valid`, `merge_stays_valid` |
| Decoding an encoded sketch returns the same sketch, also in an Ecto column | `*_round_trips`, `ecto_*_round_trips` |
| Decoding any term returns a valid sketch or an error, and never raises | `decoding_never_raises` |
| Neither does loading a column, which never gives a sketch of another kind | `ecto_load_never_raises` |

1. Not for Misra-Gries and KLL. What they keep depends a little on the order. What holds in any
   order, and after any merges, are their guarantees below, as far as footnote 4 says. For Misra-Gries
   `merge_commutes` does hold.
2. Not for Count-Min, Misra-Gries, KLL and IBLT, which count, nor for adding to a reservoir, which
   draws a new number. Merging a reservoir again only changes its total, see
   `merging_again_keeps_the_sample`.
3. Stated for Count-Min, Misra-Gries and KLL. For the others, `sharding_is_exact` covers it for
   sketches made from a list of items.
4. Stated for a sketch made from one list of items. After merges, it follows from the laws above it
   for Misra-Gries, and only the ranks of `at_most/2` are proven for KLL.

A binary fuse filter has no adding and no merging. The rest of the table holds for it too.

## Single sketches

| Proven for one sketch | Law |
|---|---|
| **HyperLogLog:** each register holds exactly the highest rank of the items that pick it | `registers_hold_the_highest_rank` |
| **Bloom:** there are no false negatives | `no_false_negatives`, `adding_keeps_members`, `merging_keeps_members` |
| An item is a member exactly when all its bits were set | `members_have_their_bits_set` |
| **Binary fuse:** there are no false negatives, whatever the items hash to | `no_false_negatives` |
| Only the set of items matters, not their order or number | `same_items_make_the_same_filter` |
| An item is a member exactly when its cells combine to its fingerprint, or it was kept aside | `members_match_their_fingerprint` |
| **Count-Min:** an estimate is never less than the true count, and for a list of items never more than their number | `never_undercounts`, `merging_never_undercounts`, `adding_others_never_lowers`, `never_exceeds_the_total` |
| It is exactly the lowest, over all rows, of how many items share a counter there | `estimates_are_the_lowest_count` |
| Adding an amount raises the item's own estimate by exactly that | `adding_raises_the_estimate_exactly`, `amounts_add_up` |
| **MinHash:** sets with the same items have equal sketches, which are fully similar | `same_items_make_the_same_sketch`, `a_sketch_is_fully_similar_to_itself` |
| A similarity is exactly the share of slots that are the same, from 0 to 1, and the same both ways | `similarity_is_the_share_of_equal_slots`, `similarity_is_between_zero_and_one`, `similarity_goes_both_ways` |
| Each slot holds exactly the highest value of its items | `slots_hold_the_highest_value` |
| **Misra-Gries:** a count is never too high, and too low by at most the error | `never_overcounts`, `undercounts_by_at_most_the_error` |
| So it stays after adding and merging, in any order | `adding_keeps_counts_right`, `merging_keeps_counts_right` |
| The error is at most a `size + 1`th of the total, which is exact | `the_error_is_a_small_share_of_the_total`, `the_total_is_exact`, `merging_adds_the_totals` |
| Every item that makes up more than that has a counter [4] | `frequent_items_are_in_the_top` |
| The top is in order, has the estimates, and leaves out nothing higher | `the_top_is_in_order`, `the_top_has_the_estimates`, `nothing_left_out_is_higher` |
| **KLL:** no rank is off by more than `error/1`, for `at_most/2` and for quantiles [4] | `ranks_are_off_by_at_most_the_error`, `quantiles_have_about_the_right_rank` |
| For `at_most/2` it stays so after adding and merging, in any order | `adding_keeps_ranks_right`, `merging_keeps_ranks_right` |
| The error is at most `(levels - 1) * total / (2 * div(size, 8))`, the total is exact, and there are fewer levels than the total has bits, with fewer than `size` items for each | `the_error_is_a_small_share_of_the_total`, `the_total_is_exact`, `merging_adds_the_totals`, `sketches_stay_small` |
| A quantile is an item that was added [4], and never lower for a higher share | `quantiles_are_items`, `quantiles_go_up` |
| The lowest and the highest are exact [4] | `the_lowest_and_the_highest_are_exact` |
| **Reservoir:** the sample is exactly the items that drew the lowest numbers | `the_items_with_the_lowest_numbers_are_kept` |
| The total is exact, and merging again keeps the sample | `the_total_is_exact`, `merging_again_keeps_the_sample` |
| **IBLT:** items in both sets have no influence on the difference | `items_in_both_leave_no_trace`, `equal_sets_do_not_differ` |
| The items `entries/1` lists, with their counts, make up exactly the table. For sets, where every count is 1 or -1, that is the difference | `answers_account_for_everything` |
| A single difference is always found, however large the sets are | `one_difference_is_always_found` |
| Removing undoes adding, and subtracting undoes merging | `removing_undoes_adding`, `subtracting_undoes_merging` |

## What is not proven

| Tested, not proven | Why |
|---|---|
| How far off HyperLogLog, Count-Min and MinHash are, and how often a Bloom or binary fuse filter is wrong | Statements about random hashes, so they are measured |
| How much closer than its error KLL typically is | Relies on chance, so it is measured |
| That every item is as likely as any other to be in a reservoir | Relies on the numbers of `:rand`. Proven is what is kept, given those numbers |
| How many differences an IBLT can find, and that no other items make up the same table | Statements about random hashes |
| That concurrent merges lose nothing | Depends on the database's locks, so it runs against PostgreSQL |
| That `HLL.estimate/1` returns, and how `Bloom.new/2` and `CountMin.new/2` size a sketch | No law covers them. The laws about new sketches cover `Bloom.sized/2` and `CountMin.sized/2` |
| Adding with `Enum.into/2`, `Reservoir.add/2` and `add_all/2`, and `BinaryFuse.new/2` with anything but a list | The laws cover what these call: `add_all/2` with a list, `Reservoir.add_random/3`, and `BinaryFuse.new/2` with a list |
| That functions raise when they say they do | The laws prove that valid input never raises. Raising is tested |

A proof is only as good as Lynx's model of the Erlang runtime, and it says nothing about speed or
memory. Proofs are also tied to the compiled code: a harmless refactor, or a new Elixir or OTP
release, can need a proof to be adjusted. The laws are checked against what Elixir 1.20 and OTP 29
compile. The tests also run on older releases.

Counters go up to 2^56 - 1, over 72 quadrillion. Count-Min counters stop there, so an item counted
more often is estimated at that. So does the total of a reservoir. Misra-Gries and KLL raise when
their total would get higher, which is tested rather than proven. The counts of an IBLT wrap around, at 2^55, which is what makes
removing exact.
