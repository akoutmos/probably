module

public import ItemLemmas

@[expose] public section

namespace ItemsProof
open Lynx

/-! Lists with the same items. -/

theorem has_member {item : Term} (canonical : item.Canonical) (items : List Term) :
    (Term.list items).Canonical →
    Elixir.Probably.LawHelpers.«has?/2» (Term.list items) item = .ok Term.true → item ∈ items := by
  induction items with
  | nil => intro _ has; rw [Elixir.Probably.LawHelpers.«has?/2».eq_def] at has; simp at has
  | cons other items ih =>
    intro all has
    cases all with
    | cons _ _ first rest =>
      by_cases equal : Term.compareExact (Term.fuel item other) item other = .eq
      · rw [Term.eq_of_canonical canonical first equal]; exact List.mem_cons_self
      · rw [Elixir.Probably.LawHelpers.«has?/2».eq_def] at has
        simp [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide, equal] at has
        exact List.mem_cons_of_mem _ (ih rest (by simpa using has))

theorem subset_member {ys : List Term} (canonicalY : (Term.list ys).Canonical) (xs : List Term) :
    (Term.list xs).Canonical →
    Elixir.Probably.LawHelpers.«subset?/2» (Term.list xs) (Term.list ys) = .ok Term.true →
    ∀ x ∈ xs, x ∈ ys := by
  induction xs with
  | nil => intro _ _ x mem; cases mem
  | cons head xs ih =>
    intro all subset
    cases all with
    | cons _ _ first rest =>
      rw [Elixir.Probably.LawHelpers.«subset?/2».eq_def] at subset
      obtain ⟨has, others⟩ := (Except.andAlso_eq_true _ _ _).mp subset
      intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact has_member first ys canonicalY has
      · exact ih rest others x mem

end ItemsProof
