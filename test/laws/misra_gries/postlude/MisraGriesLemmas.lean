module

public import MapLemmas
public import Lynx.Modules.Erlang.lists

@[expose] public section

namespace MisraGriesProof
open Lynx EntriesProof Elixir.Probably.MisraGries

/-! What the translated functions return. -/

theorem keys_single (es : Entries) (x : Term) : Term.getMapKeys [x] (.map (enc es)) =
    ((find es x).map fun n : Nat => Term.integer n).toList := by
  rw [Term.getMapKeys_single, lookup_enc]

theorem count_returns (es : Entries) (x : Term) (m : Nat) :
    «count/3» (.map (enc es)) x (.integer m) = .ok (.map (enc (bump x m es))) := by
  have keys := keys_single es x
  unfold «count/3»
  cases found : find es x with
  | none =>
    simp only [found] at keys
    simp [keys, Erlang.maps.«put/3», put_enc, bump, look, found]
  | some n =>
    have present : (Term.mapLookup (enc es) x).isSome := by rw [lookup_enc, found]; rfl
    have more : (n : Int) + m = ((n + m : Nat) : Int) := by omega
    simp only [found] at keys
    simp [-Int.natCast_add, keys, more, Erlang.maps.«update/3», present, put_enc, bump, look,
      found]

theorem count_all_returns (fs : Entries) : ∀ es : Entries,
    «count_all/2» (.map (enc es)) (pairs fs) = .ok (.map (enc (bumpAll es fs))) := by
  induction fs with
  | nil => intro es; rw [«count_all/2».eq_def]; rfl
  | cons f fs ih =>
    intro es
    rw [«count_all/2».eq_def]
    simp only [pairs, List.map_cons, Term.list, count_returns, ok_bind, bumpAll]
    exact ih _

/-- A list of numbers as Elixir has it. -/
def numbers (ns : List Nat) : List Term := ns.map fun n : Nat => .integer n

theorem amounts_returns (es : Entries) :
    «amounts/1» (pairs es) = .ok (Term.list (numbers (es.map Prod.snd))) := by
  induction es with
  | nil => rw [«amounts/1».eq_def]; rfl
  | cons e es ih =>
    rw [«amounts/1».eq_def]
    simp only [pairs, List.map_cons, Term.list] at ih ⊢
    simp only [ih, ok_bind, numbers, List.map_cons, Term.list]
    rfl

theorem sortLE_numbers (a b : Nat) :
    Term.sortLE (.integer a) (.integer b) = true ↔ a ≤ b := by
  simp only [Term.sortLE, Term.compare_integers, Int.isLE_compare]; omega

theorem sort_numbers (ns : List Nat) : Term.sort (numbers ns) = numbers ns.mergeSort := by
  refine List.Perm.eq_of_pairwise (le := fun a b => Term.sortLE a b = true) ?_
    (Term.ascending_sort _) ?_ ?_
  · intro a b inA inB h h'
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp ((Term.sort_perm _).mem_iff.mp inA)
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp inB
    rw [sortLE_numbers] at h h'
    rw [Nat.le_antisymm h h']
  · unfold numbers
    rw [List.pairwise_map]
    exact (sorted ns).imp fun h => (sortLE_numbers _ _).mpr h
  · exact (Term.sort_perm _).trans ((List.mergeSort_perm _ _).symm.map _)

theorem nth_returns (ns : List Nat) : ∀ i : Nat, i < ns.length →
    «nth/2» (Term.list (numbers ns)) (.integer i) = .ok (.integer (ns.getD i 0 : Nat)) := by
  induction ns with
  | nil => intro i lt; simp at lt
  | cons n ns ih =>
    intro i lt
    rw [«nth/2».eq_def]
    cases i with
    | zero => rfl
    | succ i =>
      have fewer : ((i + 1 : Nat) : Int) - 1 = (i : Int) := by omega
      have rest := ih i (by simpa using lt)
      simp only [numbers, List.map_cons, Term.list] at rest ⊢
      simp only [Erlang.erlang.«-/2_integers», ok_bind, fewer, rest]
      rfl

theorem lower_returns (c : Nat) (es : Entries) :
    «lower/2» (pairs es) (.integer c) = .ok (pairs (lowered c es)) := by
  induction es with
  | nil => rw [«lower/2».eq_def]; rfl
  | cons e es ih =>
    have compare : ((c : Int) < e.2) = (c < e.2) := by apply propext; omega
    rw [«lower/2».eq_def, lowered]
    simp only [pairs, List.map_cons, Term.list] at ih ⊢
    by_cases more : c < e.2
    · have less : (e.2 : Int) - c = ((e.2 - c : Nat) : Int) := by omega
      simp [compare, more, less, ih]
    · simp [compare, more, ih]

theorem cut_back_returns {size : Nat} (some : 1 ≤ size) {es : Entries} (distinct : Distinct es)
    (positive : ∀ e ∈ es, 1 ≤ e.2) (error : Nat) :
    ∃ fs : Entries, fs.Perm (cutBack size es) ∧
      «cut_back/3» (.map (enc es)) (.integer size) (.integer error) =
        .ok (.tuple #[.map (enc fs),
          .integer ((error + cutOf size (es.map Prod.snd) : Nat) : Int)]) := by
  have length := map_size_returns distinct
  by_cases few : es.length ≤ 2 * size
  · have none : cutOf size (es.map Prod.snd) = 0 := by simp [cutOf, few]
    refine ⟨es, by rw [cutBack, none, lowered_zero positive], ?_⟩
    unfold «cut_back/3»
    simp [length, show (es.length : Int) ≤ 2 * size by omega, none]
  · obtain ⟨fs, perm, listed⟩ := to_list_returns distinct
    have counts := perm.map Prod.snd
    have same := cutOf_perm counts size
    have size' : (fs.map Prod.snd).length = es.length := by simp [perm.length_eq]
    have index : (es.length : Int) - size - 1 = ((es.length - size - 1 : Nat) : Int) := by omega
    have found := nth_returns (fs.map Prod.snd).mergeSort (es.length - size - 1)
      (by rw [(List.mergeSort_perm _ _).length_eq, size']; omega)
    have chosen : (fs.map Prod.snd).mergeSort.getD (es.length - size - 1) 0 =
        cutOf size (es.map Prod.snd) := by
      rw [← same, cutOf, size', ite_eq_right few]
    rw [chosen] at found
    unfold cutBack
    generalize cutOf size (es.map Prod.snd) = c at *
    refine ⟨lowered c fs, ?_, ?_⟩
    · exact lowered_perm c perm
    · have kept := distinct_lowered c (distinct.perm perm)
      have made := from_list_returns (lowered c fs)
      rw [putAll_new _ [] (by simpa using kept), List.nil_append] at made
      have sorted := sort_numbers (fs.map Prod.snd)
      have sort : Erlang.lists.«sort/1» (Term.list (numbers (fs.map Prod.snd))) =
          .ok (Term.list (numbers (fs.map Prod.snd).mergeSort)) := by
        simp [Erlang.lists.«sort/1», sorted]
      have sum : (error : Int) + c = ((error + c : Nat) : Int) := by omega
      unfold «cut_back/3»
      simp [-Int.natCast_add, length, show ¬ (es.length : Int) ≤ 2 * size by omega, listed,
        amounts_returns, sort, index, found, lower_returns, made, sum]

end MisraGriesProof
