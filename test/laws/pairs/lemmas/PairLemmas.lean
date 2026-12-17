module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Elixir.Probably.LawHelpers

@[expose] public section

namespace PairsProof
open Lynx

/-! Lists of pairs of numbers, which the simple models of sketches use for places. -/

def place (q : Nat × Nat) : Term := .tuple #[.integer (q.1 : Nat), .integer (q.2 : Nat)]

theorem place_canonical (q : Nat × Nat) : Term.Canonical (place q) := by
  refine .tuple _ fun x mem => ?_
  simp at mem
  rcases mem with rfl | rfl <;> exact .integer _

theorem place_inj {q r : Nat × Nat} (same : place q = place r) : q = r := by
  simp [place] at same
  exact Prod.ext (by omega) (by omega)

theorem same_place (q r : Nat × Nat) :
    Erlang.erlang.«=:=/2» (place q) (place r) =
      .ok (if q = r then Term.true else Term.false) := by
  by_cases same : q = r
  · subst same; simp
  · simp only [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide, same, ite_false]
    by_cases equal : Term.compareExact (Term.fuel (place q) (place r)) (place q) (place r) = .eq
    · exact absurd (place_inj (Term.eq_of_canonical (place_canonical q) (place_canonical r) equal)) same
    · simp [equal]

theorem has_returns (q : Nat × Nat) (list : List (Nat × Nat)) :
    Elixir.Probably.LawHelpers.«has?/2» (Term.list (list.map place)) (place q) =
      .ok (if q ∈ list then Term.true else Term.false) := by
  induction list with
  | nil => rw [Elixir.Probably.LawHelpers.«has?/2».eq_def]; simp
  | cons r list ih =>
    rw [Elixir.Probably.LawHelpers.«has?/2».eq_def]
    simp only [List.map_cons, same_place]
    by_cases same : q = r
    · simp [same]
    · simp [same]; simpa using ih

end PairsProof
