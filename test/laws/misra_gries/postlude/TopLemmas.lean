module

public import SketchLemmas

@[expose] public section

namespace MisraGriesProof
open Lynx EntriesProof Elixir.Probably.MisraGries

/-! The items with the highest counts. -/

/-- An entry as `top/2` sorts it: the higher the count, the earlier. -/
def rank (e : Term × Nat) : Term := .tuple #[.integer (-(e.2 : Int)), e.1]

theorem ranked_returns (es : Entries) :
    «ranked/1» (pairs es) = .ok (Term.list (es.map rank)) := by
  induction es with
  | nil => rw [«ranked/1».eq_def]; rfl
  | cons e es ih =>
    rw [«ranked/1».eq_def]
    simp only [pairs, List.map_cons, Term.list] at ih ⊢
    simp only [ih, Erlang.erlang.«-/1», ok_bind]
    rfl

theorem take_returns (es : Entries) : ∀ limit : Nat,
    «take/2» (Term.list (es.map rank)) (.integer limit) = .ok (pairs (es.take limit)) := by
  induction es with
  | nil => intro limit; rw [«take/2».eq_def]; simp [pairs]
  | cons e es ih =>
    intro limit
    rw [«take/2».eq_def]
    cases limit with
    | zero => simp [rank, pairs]
    | succ limit =>
      have fewer : ((limit + 1 : Nat) : Int) - 1 = (limit : Int) := by omega
      have rest := ih limit
      simp only [pairs] at rest ⊢
      simp [-Int.natCast_add, rank, Erlang.erlang.«-/1», fewer, rest]

theorem rank_order {e f : Term × Nat} (le : Term.sortLE (rank e) (rank f) = true) : f.2 ≤ e.2 := by
  unfold Term.sortLE rank at le
  rw [Term.compare_tuple] at le
  apply Classical.byContradiction
  intro higher
  have later : Ord.compare (-(e.2 : Int)) (-(f.2 : Int)) = .gt := by
    rw [Int.compare_eq_gt]; omega
  simp [List.compareLex_cons_cons, later] at le

theorem top_returns {size total error : Nat} {es : Entries} (distinct : Distinct es) (limit : Nat) :
    ∃ fs : Entries, fs.Perm es ∧ fs.Pairwise (fun e f => f.2 ≤ e.2) ∧
      «top/2» (sketch size (enc es) total error) (.integer limit) =
        .ok (pairs (fs.take limit)) := by
  obtain ⟨gs, perm, listed⟩ := to_list_returns distinct
  let back : Term → Term × Nat := fun t =>
    match t with
    | .tuple ⟨[.integer n, item]⟩ => (item, (-n).toNat)
    | _ => (t, 0)
  have undo : ∀ e, back (rank e) = e := by intro e; simp [back, rank]
  have sorted := Term.sort_perm (gs.map rank)
  have same : Term.sort (gs.map rank) = ((Term.sort (gs.map rank)).map back).map rank := by
    rw [List.map_map]
    refine ((List.map_id _).symm.trans (List.map_congr_left fun t mem => ?_))
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp (sorted.mem_iff.mp mem)
    simp [undo]
  have perm' : ((Term.sort (gs.map rank)).map back).Perm gs := by
    have := sorted.map back
    rwa [List.map_map, show back ∘ rank = id from funext undo, List.map_id] at this
  have order := Term.ascending_sort (gs.map rank)
  rw [same] at order
  generalize (Term.sort (gs.map rank)).map back = fs at *
  refine ⟨fs, perm'.trans perm, ?_, ?_⟩
  · rw [Term.Ascending, List.pairwise_map] at order
    exact order.imp rank_order
  · have sort : Erlang.lists.«sort/1» (Term.list (gs.map rank)) = .ok (Term.list (fs.map rank)) := by
      simp [Erlang.lists.«sort/1», same]
    unfold «top/2»
    simp [Term.getMapKeys, listed, ranked_returns, sort, take_returns]

end MisraGriesProof
