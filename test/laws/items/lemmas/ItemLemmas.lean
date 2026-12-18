module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import HashLemmas
public import Elixir.Probably.LawHelpers

@[expose] public section

namespace ItemsProof
open Lynx

/-! What every sketch relies on about the items added to it. -/

theorem proper_list {xs : Term} (proper : Elixir.Probably.LawHelpers.«proper_list?/1» xs = .ok Term.true) :
    ∃ items, xs = Term.list items := by
  induction xs using Elixir.Probably.LawHelpers.«proper_list?/1».induct with
  | case1 head tail ih =>
    obtain ⟨items, rfl⟩ := ih (by simpa [Elixir.Probably.LawHelpers.«proper_list?/1»] using proper)
    exact ⟨head :: items, rfl⟩
  | case2 => exact ⟨[], rfl⟩
  | case3 xs notCons notNil =>
    rw [Elixir.Probably.LawHelpers.«proper_list?/1».eq_def] at proper
    split at proper <;> simp_all

/-- A list with an item somewhere in it. -/
theorem append_cons (left right : List Term) (item : Term) :
    Erlang.erlang.«++/2» (Term.list left) (.cons item (Term.list right)) =
      .ok (Term.list (left ++ item :: right)) := Erlang.erlang.«++/2_lists» left (item :: right)

end ItemsProof
