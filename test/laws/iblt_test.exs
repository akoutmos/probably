defmodule Probably.IBLTLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Probably.IBLT

  defp from_list(differences, items), do: IBLT.add_all(IBLT.new(differences), items)

  defp differences?(n), do: is_integer(n) and n >= 1 and n <= 1_000_000

  defp item?(item) when is_integer(item),
    do: item >= -9_223_372_036_854_775_808 and item < 9_223_372_036_854_775_808

  defp item?(item) when is_binary(item), do: byte_size(item) <= 255
  defp item?(_), do: false

  defp items?([item | items]), do: item?(item) and items?(items)
  defp items?([]), do: true
  defp items?(_), do: false

  defp table(width, cells), do: %IBLT{width: width, cells: cells}
  defp table?(width, cells), do: IBLT.valid?(table(width, cells))

  # The table of only the items in an answer.
  defp rebuild(table, [{item, count} | entries]),
    do: rebuild(IBLT.change(table, item, count), entries)

  defp rebuild(table, []), do: table

  # What is right about an answer: it accounts for everything in the table.
  defp accounts_for?(entries, width, cells) do
    case entries do
      {:ok, entries} -> rebuild(table(width, %{}), entries) === table(width, cells)
      {:error, reason} -> reason === :too_many
    end
  end

  laws "IBLT" do
    postlude ["hashes/lemmas", "bytes/lemmas", "entries/lemmas", "iblt/lemmas", "iblt/postlude"]

    # Reached only for items and sizes that the laws rule out.
    cutoff(&ArgumentError.exception/1)
    termination_suffix &IBLT.bytes/1, ~LEAN"partial_fixpoint"
    termination_suffix &IBLT.peel/5, ~LEAN"partial_fixpoint"

    law sharding_is_exact(differences, left, right),
      requires: differences?(differences) and items?(left) and items?(right),
      ensures:
        IBLT.merge(from_list(differences, left), from_list(differences, right)) ===
          from_list(differences, left ++ right),
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨front, validR⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨validD, validL⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨d, rfl, some, most⟩ := differences_valid validD
      obtain ⟨xs, rfl, allX⟩ := items_valid validL
      obtain ⟨ys, rfl, allY⟩ := items_valid validR
      obtain ⟨width, made, new⟩ := new_returns some most
      obtain ⟨es, fromX, goodX⟩ := from_list_returns made new allX
      obtain ⟨fs, fromY, goodY⟩ := from_list_returns made new allY
      obtain ⟨gs, both, good⟩ := from_list_returns made new (All.append allX allY)
      obtain ⟨⟨hs, merged, good'⟩, _⟩ := both_returns goodX goodY
      unfold «sharding_is_exact:ensures/3»
      simp only [fromX, fromY, ok_bind, merged, append_returns, both]
      exact tables_equal good' good (.of_eq fun p => (total_append width xs ys p).symm)
      """

    law order_is_irrelevant(differences, left, right),
      requires: differences?(differences) and items?(left) and items?(right),
      ensures: from_list(differences, left ++ right) === from_list(differences, right ++ left),
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨front, validR⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨validD, validL⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨d, rfl, some, most⟩ := differences_valid validD
      obtain ⟨xs, rfl, allX⟩ := items_valid validL
      obtain ⟨ys, rfl, allY⟩ := items_valid validR
      obtain ⟨width, made, new⟩ := new_returns some most
      obtain ⟨es, one, good⟩ := from_list_returns made new (All.append allX allY)
      obtain ⟨fs, other, good'⟩ := from_list_returns made new (All.append allY allX)
      unfold «order_is_irrelevant:ensures/3»
      simp only [append_returns, ok_bind, one, other]
      refine tables_equal good good' (.of_eq fun p => ?_)
      rw [total_append, total_append]; exact add_comm _ _
      """

    law items_in_both_leave_no_trace(differences, both, left, right),
      requires: differences?(differences) and items?(both) and items?(left) and items?(right),
      ensures:
        IBLT.subtract(from_list(differences, both ++ left), from_list(differences, both ++ right)) ===
          IBLT.subtract(from_list(differences, left), from_list(differences, right)),
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨front, validR⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨front, validL⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨validD, validB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨d, rfl, some, most⟩ := differences_valid validD
      obtain ⟨bs, rfl, allB⟩ := items_valid validB
      obtain ⟨xs, rfl, allX⟩ := items_valid validL
      obtain ⟨ys, rfl, allY⟩ := items_valid validR
      obtain ⟨width, made, new⟩ := new_returns some most
      obtain ⟨_, fromX, goodX⟩ := from_list_returns made new allX
      obtain ⟨_, fromY, goodY⟩ := from_list_returns made new allY
      obtain ⟨_, fromBX, goodBX⟩ := from_list_returns made new (All.append allB allX)
      obtain ⟨_, fromBY, goodBY⟩ := from_list_returns made new (All.append allB allY)
      obtain ⟨_, _, small, good⟩ := both_returns goodX goodY
      obtain ⟨_, _, large, good'⟩ := both_returns goodBX goodBY
      unfold «items_in_both_leave_no_trace:ensures/4»
      simp only [append_returns, ok_bind, fromX, fromY, fromBX, fromBY, small, large]
      refine tables_equal good' good (.of_eq fun p => ?_)
      show (total width (bs ++ xs) p).add ((total width (bs ++ ys) p).times (-1)) = _
      rw [total_append, total_append]
      exact shared_gone _ _ _
      """

    law removing_undoes_adding(width, cells, item),
      requires: table?(width, cells) and item?(item),
      ensures:
        IBLT.remove(IBLT.add(table(width, cells), item), item) === table(width, cells) and
          IBLT.add(IBLT.remove(table(width, cells), item), item) === table(width, cells),
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨valid, validItem⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨w, es, content, rfl, rfl, good⟩ := table_of canonical_cells valid
      have is := item_valid validItem
      obtain ⟨_, added, goodA⟩ := change_returns good is 1
      obtain ⟨_, undone, goodU⟩ := change_returns goodA is (-1)
      obtain ⟨_, removed, goodR⟩ := change_returns good is (-1)
      obtain ⟨_, redone, goodD⟩ := change_returns goodR is 1
      have first := tables_equal goodU good
        (.of_eq fun p => cancel_one (content p) (only w item p))
      have second := tables_equal goodD good (.of_eq fun p => cancel (content p) (only w item p) 1)
      unfold «removing_undoes_adding:ensures/3»
      simp only [table_eq, ok_bind, add_returns, remove_returns, added, undone, removed, redone,
        first, second]
      rfl
      """

    law answers_account_for_everything(width, cells),
      requires: table?(width, cells),
      ensures: accounts_for?(IBLT.entries(table(width, cells)), width, cells),
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨w, es, content, rfl, rfl, good⟩ := table_of canonical_cells requires
      unfold «answers_account_for_everything:ensures/2»
      simp only [table_eq, ok_bind]
      rcases entries_returns good with failed | ⟨fs, all, account, found⟩
      · rw [failed]; simp [«accounts_for?/3»]
      · obtain ⟨_, rebuilt, good'⟩ := rebuild_returns fs (Good.empty good) all
        rw [found]
        simp only [ok_bind, «accounts_for?/3», table_eq, rebuilt]
        exact tables_equal good' good
          (Like.trans (.of_eq fun p => zero_add _) account.symm)
      """

    law one_difference_is_always_found(differences, both, item),
      requires: differences?(differences) and items?(both) and item?(item),
      ensures:
        IBLT.difference(
          from_list(differences, both ++ [item]),
          from_list(differences, both)
        ) === {:ok, {[item], []}} and
          IBLT.difference(
            from_list(differences, both),
            from_list(differences, both ++ [item])
          ) === {:ok, {[], [item]}},
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨front, validItem⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨validD, validB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨d, rfl, some, most⟩ := differences_valid validD
      obtain ⟨bs, rfl, allB⟩ := items_valid validB
      have is := item_valid validItem
      have one : ∀ x ∈ [item], Item x := by simp [is]
      obtain ⟨width, made, new⟩ := new_returns some most
      obtain ⟨_, fromB, goodB⟩ := from_list_returns made new allB
      obtain ⟨_, fromBI, goodBI⟩ := from_list_returns made new (All.append allB one)
      obtain ⟨_, _, less, goodL⟩ := both_returns goodBI goodB
      obtain ⟨_, _, more, goodM⟩ := both_returns goodB goodBI
      have split : ∀ p, total width (bs ++ [item]) p = (total width bs p).add (only width item p) := by
        intro p; rw [total_append]
        show _ = (total width bs p).add (only width item p)
        show (total width bs p).add ((only width item p).add zero) = _
        rw [add_zero]
      have foundL := one_found goodL is (.inl rfl) (.of_eq fun p => by
        show (total width (bs ++ [item]) p).add ((total width bs p).times (-1)) =
          (only width item p).times 1
        rw [split, times_one, add_comm (total width bs p)]; exact added_gone _ _)
      have foundM := one_found goodM is (.inr rfl) (.of_eq fun p => by
        show (total width bs p).add ((total width (bs ++ [item]) p).times (-1)) =
          (only width item p).times (-1)
        rw [split]
        have := shared_gone (total width bs p) zero (only width item p)
        rwa [add_zero, zero_add] at this)
      unfold «one_difference_is_always_found:ensures/3»
      simp only [append_returns bs [item], ok_bind, fromB, fromBI,
        difference_returns less (found := [(item, 1)]) foundL,
        difference_returns more (found := [(item, -1)]) foundM]
      simp [moreOf, lessOf, Erlang.erlang.«=:=/2_self»]
      """

    law equal_sets_do_not_differ(differences, items),
      requires: differences?(differences) and items?(items),
      ensures:
        IBLT.difference(from_list(differences, items), from_list(differences, items)) ===
          {:ok, {[], []}},
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨validD, validX⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨d, rfl, some, most⟩ := differences_valid validD
      obtain ⟨xs, rfl, all⟩ := items_valid validX
      obtain ⟨width, made, new⟩ := new_returns some most
      obtain ⟨_, from', good⟩ := from_list_returns made new all
      obtain ⟨_, _, subtracted, goodS⟩ := both_returns good good
      have found := none_found goodS (.of_eq fun p => self_gone (total width xs p))
      unfold «equal_sets_do_not_differ:ensures/2»
      simp only [from', ok_bind, difference_returns subtracted (found := []) found]
      simp [moreOf, lessOf, Erlang.erlang.«=:=/2_self»]
      """

    law merge_commutes(width, a, b),
      requires: table?(width, a) and table?(width, b),
      ensures:
        IBLT.merge(table(width, a), table(width, b)) ===
          IBLT.merge(table(width, b), table(width, a)),
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨validA, validB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨w, es, x, rfl, rfl, goodA⟩ := table_of canonical_a validA
      obtain ⟨v, fs, y, same, rfl, goodB⟩ := table_of canonical_b validB
      injection same with same
      obtain rfl : w = v := by omega
      obtain ⟨⟨_, one, good⟩, _⟩ := both_returns goodA goodB
      obtain ⟨⟨_, other, good'⟩, _⟩ := both_returns goodB goodA
      unfold «merge_commutes:ensures/3»
      simp only [table_eq, ok_bind, one, other]
      exact tables_equal good good' (.of_eq fun p => add_comm _ _)
      """

    law merge_associates(width, a, b, c),
      requires: table?(width, a) and table?(width, b) and table?(width, c),
      ensures:
        IBLT.merge(IBLT.merge(table(width, a), table(width, b)), table(width, c)) ===
          IBLT.merge(table(width, a), IBLT.merge(table(width, b), table(width, c))),
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨front, validC⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨validA, validB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp front
      obtain ⟨w, es, x, rfl, rfl, goodA⟩ := table_of canonical_a validA
      obtain ⟨v, fs, y, same, rfl, goodB⟩ := table_of canonical_b validB
      injection same with same
      obtain rfl : w = v := by omega
      obtain ⟨v, gs, z, same, rfl, goodC⟩ := table_of canonical_c validC
      injection same with same
      obtain rfl : w = v := by omega
      obtain ⟨⟨_, ab, goodAB⟩, _⟩ := both_returns goodA goodB
      obtain ⟨⟨_, left, good⟩, _⟩ := both_returns goodAB goodC
      obtain ⟨⟨_, bc, goodBC⟩, _⟩ := both_returns goodB goodC
      obtain ⟨⟨_, right, good'⟩, _⟩ := both_returns goodA goodBC
      unfold «merge_associates:ensures/4»
      simp only [table_eq, ok_bind, ab, left, bc, right]
      exact tables_equal good good' (.of_eq (content_assoc _ _ _))
      """

    law subtracting_undoes_merging(width, a, b),
      requires: table?(width, a) and table?(width, b),
      ensures:
        IBLT.subtract(IBLT.merge(table(width, a), table(width, b)), table(width, b)) ===
          table(width, a),
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨validA, validB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨w, es, x, rfl, rfl, goodA⟩ := table_of canonical_a validA
      obtain ⟨v, fs, y, same, rfl, goodB⟩ := table_of canonical_b validB
      injection same with same
      obtain rfl : w = v := by omega
      obtain ⟨⟨_, merged, good⟩, _⟩ := both_returns goodA goodB
      obtain ⟨_, _, subtracted, good'⟩ := both_returns good goodB
      unfold «subtracting_undoes_merging:ensures/3»
      simp only [table_eq, ok_bind, merged, subtracted]
      exact tables_equal good' goodA (.of_eq fun p => added_gone _ _)
      """

    law new_is_valid(differences),
      requires: differences?(differences),
      ensures: IBLT.valid?(IBLT.new(differences)),
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨d, rfl, some, most⟩ := differences_valid requires
      obtain ⟨width, made, good⟩ := new_returns some most
      unfold «new_is_valid:ensures/1»
      simp only [made, ok_bind]
      exact valid_of_good good
      """

    law add_stays_valid(width, cells, item),
      requires: table?(width, cells) and item?(item),
      ensures:
        IBLT.valid?(IBLT.add(table(width, cells), item)) and
          IBLT.valid?(IBLT.remove(table(width, cells), item)),
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨valid, validItem⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨w, es, content, rfl, rfl, good⟩ := table_of canonical_cells valid
      have is := item_valid validItem
      obtain ⟨_, added, goodA⟩ := change_returns good is 1
      obtain ⟨_, removed, goodR⟩ := change_returns good is (-1)
      unfold «add_stays_valid:ensures/3»
      simp only [table_eq, ok_bind, add_returns, remove_returns, added, removed,
        valid_of_good goodA, valid_of_good goodR]
      rfl
      """

    law merge_stays_valid(width, a, b),
      requires: table?(width, a) and table?(width, b),
      ensures:
        IBLT.valid?(IBLT.merge(table(width, a), table(width, b))) and
          IBLT.valid?(IBLT.subtract(table(width, a), table(width, b))),
      proof: ~LEAN"""
      open IBLTProof in
      obtain ⟨validA, validB⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
      obtain ⟨w, es, x, rfl, rfl, goodA⟩ := table_of canonical_a validA
      obtain ⟨v, fs, y, same, rfl, goodB⟩ := table_of canonical_b validB
      injection same with same
      obtain rfl : w = v := by omega
      obtain ⟨⟨_, merged, good⟩, _, subtracted, good'⟩ := both_returns goodA goodB
      unfold «merge_stays_valid:ensures/3»
      simp only [table_eq, ok_bind, merged, subtracted, valid_of_good good, valid_of_good good']
      rfl
      """
  end
end
