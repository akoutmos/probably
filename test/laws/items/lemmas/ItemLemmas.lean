module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Elixir.Probably.Hash
public import Elixir.Probably.LawHelpers

@[expose] public section

namespace ItemsProof
open Lynx

/-! What every sketch relies on about the items added to it. -/

theorem mix_returns (item : Term) :
    ∃ h : Nat, Elixir.Probably.Hash.«mix/1» item = .ok (.integer h) ∧ h < 2 ^ 58 := by
  obtain ⟨a, first, aBound⟩ :=
    Erlang.erlang.phash2_range_bounded item (2 ^ 32) (by decide) (by decide)
  obtain ⟨b, second, bBound⟩ :=
    Erlang.erlang.phash2_range_bounded (.tuple #[.atom "probably", item]) (2 ^ 32) (by decide)
      (by decide)
  have first' : Erlang.erlang.«phash2/2» item (.integer 4294967296) = .ok (.integer a) := first
  have second' : Erlang.erlang.«phash2/2» (.tuple #[.atom "probably", item])
      (.integer 4294967296) = .ok (.integer b) := second
  refine ⟨(a <<< 26) ||| (b >>> 6), ?_, ?_⟩
  · have left : Erlang.erlang.«bsl/2» (.integer a) (.integer 26) =
        .ok (.integer ((a <<< 26 : Nat) : Int)) := rfl
    have right : Erlang.erlang.«bsr/2» (.integer b) (.integer 6) =
        .ok (.integer ((b >>> 6 : Nat) : Int)) := rfl
    unfold Elixir.Probably.Hash.«mix/1»
    simp only [first', second', bind, Except.bind, left, right]
    rfl
  · apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq]; omega
    · rw [Nat.shiftRight_eq_div_pow]; omega

theorem hash_returns (item : Term) :
    ∃ h : Nat, Elixir.Probably.Hash.«hash/1» item = .ok (.integer h) ∧ h < 2 ^ 58 := by
  unfold Elixir.Probably.Hash.«hash/1»
  split
  · -- An atom, hashed by its name.
    rename_i name
    have text : Erlang.erlang.«atom_to_binary/1» (.atom name) =
      .ok (.bitstring name.toUTF8 0 (Term.Bitstring.valid_aligned _)) := rfl
    simp only [text, bind, Except.bind]
    exact mix_returns _
  · exact mix_returns _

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

end ItemsProof
