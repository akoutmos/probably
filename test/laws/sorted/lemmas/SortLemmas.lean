module

public import Lynx

@[expose] public section

namespace SortProof
open Lynx

/-! What sorting without duplicates gives, beyond what Lynx says about it. -/

/-- Whether a term comes before another, and is not equal to it. -/
abbrev Before (a b : Term) : Prop := Term.compare (Term.fuel a b) a b = .lt

theorem usortAfter_strict : ∀ {previous : Term} {terms : List Term},
    Term.Ascending (previous :: terms) →
      (previous :: Term.usortAfter previous terms).Pairwise Before
  | previous, [], _ => by simp [Term.usortAfter]
  | previous, head :: rest, order => by
    obtain ⟨first, order'⟩ := List.pairwise_cons.mp order
    obtain ⟨_, rest'⟩ := List.pairwise_cons.mp order'
    unfold Term.usortAfter
    split
    · refine usortAfter_strict (List.pairwise_cons.mpr ⟨fun x mem => ?_, rest'⟩)
      exact first x (List.mem_cons_of_mem _ mem)
    · rename_i other
      have less : Before previous head := by
        have le := first head List.mem_cons_self
        unfold Term.sortLE at le
        cases compared : Term.compare (Term.fuel previous head) previous head with
        | lt => exact compared
        | eq => simp [compared] at other
        | gt => simp [compared] at le
      have below := usortAfter_strict order'
      refine List.pairwise_cons.mpr ⟨fun x mem => ?_, below⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact less
      · exact Term.compare_lt_trans less ((List.pairwise_cons.mp below).1 x mem)

/-- Every term comes before the next. -/
theorem usort_strict (terms : List Term) : (Term.usort terms).Pairwise Before := by
  have order := Term.ascending_sort terms
  unfold Term.usort
  split
  · exact List.Pairwise.nil
  · rename_i same; rw [same] at order; exact usortAfter_strict order

end SortProof
