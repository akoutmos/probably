module

public import ListLemmas
public import Elixir.Probably.MisraGriesLawsTest

@[expose] public section

namespace Elixir.Probably.MisraGriesLawsTest
open Lynx EntriesProof MisraGriesProof

/-! What the preconditions of the laws give. -/

theorem size_valid {size : Term} (valid : «size?/1» size = .ok Term.true) :
    ∃ n : Nat, size = .integer n ∧ 1 ≤ n ∧ n ≤ 65535 := by
  unfold «size?/1» at valid
  cases size <;> simp at valid
  rename_i n
  by_cases some : 1 ≤ n
  case neg => simp [some] at valid
  by_cases most : n ≤ 65535
  case neg => simp [some, most] at valid
  exact ⟨n.toNat, by rw [Int.toNat_of_nonneg (by omega)], by omega, by omega⟩

theorem natural {t : Term} (valid : «natural?/1» t = .ok Term.true) :
    ∃ n : Nat, t = .integer n := by
  unfold «natural?/1» at valid
  cases t <;> simp at valid
  rename_i n
  by_cases low : 0 ≤ n
  · exact ⟨n.toNat, by rw [Int.toNat_of_nonneg low]⟩
  · simp [low] at valid

theorem item_valid {t : Term} (valid : «item?/1» t = .ok Term.true) : Item t := by
  unfold «item?/1» at valid
  split at valid
  · rename_i n
    by_cases low : -9223372036854775808 ≤ n
    case neg => simp [low] at valid
    by_cases high : n < 9223372036854775808
    case neg => simp [low, high] at valid
    exact .inl ⟨n, rfl, low, high⟩
  · rename_i bytes aligned
    obtain ⟨⟨bytes⟩⟩ := bytes
    have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
    by_cases short : bytes.length ≤ 65535
    · exact .inr ⟨bytes, rfl, short⟩
    · simp [size, show ¬ (bytes.length : Int) ≤ 65535 by omega] at valid
  · simp at valid

theorem items_valid {xs : Term} (valid : «items?/1» xs = .ok Term.true) :
    ∃ items : List Term, xs = Term.list items ∧ ∀ item ∈ items, Item item := by
  induction xs using «items?/1».induct with
  | case1 head tail ih =>
    rw [«items?/1».eq_def] at valid
    obtain ⟨first, rest⟩ := (Except.andAlso_eq_true _ _ _).mp valid
    obtain ⟨items, rfl, all⟩ := ih rest
    refine ⟨head :: items, rfl, fun item mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact item_valid first
    · exact all item mem
  | case2 => exact ⟨[], rfl, fun _ mem => (by cases mem)⟩
  | case3 xs notCons notNil =>
    rw [«items?/1».eq_def] at valid
    split at valid <;> simp_all

/-- A size and a list of items, of which the total is not too high. -/
theorem inputs {size xs : Term}
    (valid : Except.andAlso (Except.andAlso («size?/1» size) («items?/1» xs) true)
      (do
        let length ← Erlang.erlang.«length/1» xs
        Erlang.erlang.«=</2» length (.integer 72057594037927935)) true = .ok Term.true) :
    ∃ (n : Nat) (items : List Term), size = .integer n ∧ xs = Term.list items ∧ 1 ≤ n ∧
      n ≤ 65535 ∧ (∀ item ∈ items, Item item) ∧ items.length ≤ 72057594037927935 := by
  obtain ⟨front, short⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨validSize, validXs⟩ := (Except.andAlso_eq_true _ _ _).mp front
  obtain ⟨n, rfl, some, most⟩ := size_valid validSize
  obtain ⟨items, rfl, all⟩ := items_valid validXs
  refine ⟨n, items, rfl, rfl, some, most, all, ?_⟩
  apply Classical.byContradiction
  intro long
  simp [show ¬ (items.length : Int) ≤ 72057594037927935 by omega] at short

theorem sketch_eq (size counts total error : Term) : «sketch/4» size counts total error =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Probably.MisraGries"), (.atom "size", size),
      (.atom "counts", counts), (.atom "total", total), (.atom "error", error)]) := rfl

theorem sketch_valid {size counts total error : Term} (canonical : counts.Canonical)
    (valid : «sketch?/4» size counts total error = .ok Term.true) :
    ∃ (n : Nat) (es : Entries) (t e : Nat), size = .integer n ∧ counts = .map (enc es) ∧
      total = .integer t ∧ error = .integer e ∧ Good n es t e := good_of_valid canonical valid

/-- The total stays low enough. -/
theorem under_valid {a b : Nat} (valid : (do
      let sum ← Erlang.erlang.«+/2» (.integer a) (.integer b)
      Erlang.erlang.«=</2» sum (.integer 72057594037927935)) = .ok Term.true) :
    a + b ≤ 72057594037927935 := by
  apply Classical.byContradiction
  intro high
  have : ¬ (a : Int) + b ≤ 72057594037927935 := by omega
  simp [this] at valid

/-- Two sketches of the same size, with a total that is not too high. -/
theorem two_sketches {size a ta ea b tb eb : Term} (canonicalA : a.Canonical)
    (canonicalB : b.Canonical)
    (valid : Except.andAlso (Except.andAlso («sketch?/4» size a ta ea) («sketch?/4» size b tb eb)
      true) (do
        let sum ← Erlang.erlang.«+/2» ta tb
        Erlang.erlang.«=</2» sum (.integer 72057594037927935)) true = .ok Term.true) :
    ∃ (n : Nat) (es fs : Entries) (t e t' e' : Nat), size = .integer n ∧ a = .map (enc es) ∧
      ta = .integer t ∧ ea = .integer e ∧ b = .map (enc fs) ∧ tb = .integer t' ∧
      eb = .integer e' ∧ Good n es t e ∧ Good n fs t' e' ∧ t + t' ≤ 72057594037927935 := by
  obtain ⟨front, under⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨validA, validB⟩ := (Except.andAlso_eq_true _ _ _).mp front
  obtain ⟨n, es, t, e, rfl, rfl, rfl, rfl, goodA⟩ := sketch_valid canonicalA validA
  obtain ⟨m, fs, t', e', same, rfl, rfl, rfl, goodB⟩ := sketch_valid canonicalB validB
  injection same with same
  obtain rfl : n = m := by omega
  exact ⟨n, es, fs, t, e, t', e', rfl, rfl, rfl, rfl, rfl, rfl, rfl, goodA, goodB,
    under_valid under⟩

/-! What the helpers of the laws return. -/

theorem same_returns (a b : Term) :
    Erlang.erlang.«=:=/2» a b = .ok (if Same a b then Term.true else Term.false) := by
  simp only [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide, decide_eq_true_eq]

theorem occurrences_returns (items : List Term) (x : Term) :
    «occurrences/2» (Term.list items) x = .ok (.integer (occ items x : Nat)) := by
  induction items with
  | nil => rw [«occurrences/2».eq_def]; rfl
  | cons item items ih =>
    rw [«occurrences/2».eq_def]
    simp only [same_returns, ih, ok_bind, occ]
    by_cases same : Same item x
    · have more : (1 : Int) + (occ items x : Nat) = ((1 + occ items x : Nat) : Int) := by omega
      rw [ite_eq_left same, ite_eq_left same.symm]
      simp only [Term.true, Erlang.erlang.«+/2_integers», more]
    · rw [ite_eq_right same, ite_eq_right fun h => same (Same.symm h), Nat.zero_add]
      simp only [Term.false]

theorem from_list_returns {n : Nat} {items : List Term} (some : 1 ≤ n) (most : n ≤ 65535)
    (all : ∀ item ∈ items, Item item) (under : items.length ≤ 72057594037927935) :
    ∃ (es : Entries) (error : Nat),
      «from_list/2» (.integer n) (Term.list items) =
        .ok (MisraGriesProof.sketch n (enc es) items.length error) ∧
      Good n es items.length error ∧
      ∀ x, look es x ≤ occ items x ∧ occ items x ≤ look es x + error := by
  obtain ⟨es, error, added, good, follows⟩ := add_all_returns items (new_good some most) all
    (by omega)
  rw [Nat.zero_add] at added good
  refine ⟨es, error, ?_, good, fun x => ?_⟩
  · simp only [«from_list/2», MisraGriesProof.new_returns some most, ok_bind, added]
  · have := follows x
    have zero : look ([] : Entries) x = 0 := rfl
    rw [zero] at this
    omega

theorem right_returns {n t e : Nat} (es : Entries) (x : Term) (count : Nat) :
    «right?/3» (MisraGriesProof.sketch n (enc es) t e) x (.integer count) =
      .ok (if look es x ≤ count ∧ count ≤ look es x + e then Term.true else Term.false) := by
  have low : ((look es x : Nat) : Int) ≤ count ↔ look es x ≤ count := by omega
  have high : (count : Int) ≤ (look es x : Nat) + (e : Nat) ↔ count ≤ look es x + e := by omega
  unfold «right?/3»
  simp only [estimate_returns, error_returns, ok_bind, Erlang.erlang.«=</2_integers»,
    Erlang.erlang.«+/2_integers», low, high]
  by_cases a : look es x ≤ count
  · by_cases b : count ≤ look es x + e <;> simp [a, b]
  · simp [a]

theorem listed_returns (es : Entries) (x : Term) :
    «listed?/2» (pairs es) x = .ok (if (find es x).isSome then Term.true else Term.false) := by
  induction es with
  | nil => rw [«listed?/2».eq_def]; rfl
  | cons e es ih =>
    rw [«listed?/2».eq_def, find]
    simp only [pairs, List.map_cons, Term.list] at ih ⊢
    rw [same_returns]
    by_cases same : Same x e.1
    · simp [ite_eq_left same]
    · rw [ite_eq_right same, ite_eq_right same]
      simp [ih]

theorem estimates_returns {n t e : Nat} {es : Entries} (distinct : Distinct es) (fs : Entries) :
    (∀ f ∈ fs, f ∈ es) →
    «estimates?/2» (pairs fs) (MisraGriesProof.sketch n (enc es) t e) = .ok Term.true := by
  induction fs with
  | nil => intro _; rw [«estimates?/2».eq_def]; rfl
  | cons f fs ih =>
    intro inside
    have count : look es f.1 = f.2 := by
      rw [look, mem_find distinct (inside f List.mem_cons_self)]; rfl
    have rest := ih fun g mem => inside g (List.mem_cons_of_mem _ mem)
    rw [«estimates?/2».eq_def]
    simp only [pairs, List.map_cons, Term.list] at rest ⊢
    simp only [estimate_returns, count, ok_bind, Erlang.erlang.«=:=/2_self», rest]
    rfl

theorem at_most_returns (most : Nat) (es : Entries) : (∀ e ∈ es, e.2 ≤ most) →
    «at_most?/2» (pairs es) (.integer most) = .ok Term.true := by
  induction es with
  | nil => intro _; rw [«at_most?/2».eq_def]; rfl
  | cons e es ih =>
    intro under
    have first : (e.2 : Int) ≤ most := by have := under e List.mem_cons_self; omega
    have rest := ih fun f mem => under f (List.mem_cons_of_mem _ mem)
    rw [«at_most?/2».eq_def]
    simp only [pairs, List.map_cons, Term.list] at rest ⊢
    simp only [Erlang.erlang.«=</2_integers», first, ite_true, rest]
    rfl

theorem at_least_returns (least : Nat) (es : Entries) : (∀ e ∈ es, least ≤ e.2) →
    «at_least?/2» (pairs es) (.integer least) = .ok Term.true := by
  induction es with
  | nil => intro _; rw [«at_least?/2».eq_def]; rfl
  | cons e es ih =>
    intro above
    have first : (least : Int) ≤ e.2 := by have := above e List.mem_cons_self; omega
    have rest := ih fun f mem => above f (List.mem_cons_of_mem _ mem)
    rw [«at_least?/2».eq_def]
    simp only [pairs, List.map_cons, Term.list] at rest ⊢
    simp only [Erlang.erlang.«>=/2_integers», first, ite_true, rest]
    rfl

theorem descending_returns (es : Entries) : es.Pairwise (fun e f => f.2 ≤ e.2) →
    «descending?/1» (pairs es) = .ok Term.true := by
  induction es with
  | nil => intro _; rw [«descending?/1».eq_def]; rfl
  | cons e es ih =>
    intro order
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
    have top := at_most_returns e.2 es first
    have rest := ih rest
    rw [«descending?/1».eq_def]
    simp only [pairs, List.map_cons, Term.list] at top rest ⊢
    simp only [top, rest]
    rfl

/-- What is not among the first is no higher than any of them. -/
theorem left_out {es fs : Entries} (distinct : Distinct es) (perm : fs.Perm es)
    (order : fs.Pairwise fun e f => f.2 ≤ e.2) (limit : Nat) {x : Term}
    (missing : find (fs.take limit) x = none) : ∀ e ∈ fs.take limit, look es x ≤ e.2 := by
  intro e mem
  rw [look]
  cases found : find es x with
  | none => exact Nat.zero_le _
  | some n =>
    obtain ⟨f, inside, same, rfl⟩ := find_mem found
    have whole : fs.take limit ++ fs.drop limit = fs := List.take_append_drop _ _
    have place : f ∈ fs.take limit ∨ f ∈ fs.drop limit := by
      rw [← List.mem_append, whole]; exact perm.mem_iff.mpr inside
    rcases place with early | late
    · have kept : Distinct (fs.take limit) :=
        (distinct.perm perm).sublist (List.take_sublist _ _)
      rw [find_congr same, mem_find kept early] at missing
      cases missing
    · rw [← whole] at order
      exact (List.pairwise_append.mp order).2.2 e mem f late

end Elixir.Probably.MisraGriesLawsTest
