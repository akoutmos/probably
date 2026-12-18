module

public import HLLLemmas
public import Elixir.Probably.HLLLawsTest

@[expose] public section

namespace Elixir.Probably.HLLLawsTest
open Lynx ItemsProof HLLProof Elixir.Probably.HLL

/-! The simple sketch that the laws compare with. -/

theorem power_returns (n : Nat) : «power/1» (.integer n) = .ok (.integer ((2 ^ n : Nat) : Int)) := by
  induction n with
  | zero => rw [«power/1».eq_def]; simp
  | succ n ih =>
    have fewer : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
    have twice : (2 : Int) * ((2 ^ n : Nat) : Int) = ((2 ^ (n + 1) : Nat) : Int) := by
      rw [Nat.pow_succ]; omega
    rw [«power/1».eq_def]
    split
    · rename_i zero; injection zero; omega
    · simp only [Erlang.erlang.«-/2_integers», bind, Except.bind, fewer, ih,
        Erlang.erlang.«*/2_integers», twice]

theorem zeros_returns (left : Nat) : ∀ bits : Nat,
    «zeros/2» (.integer bits) (.integer left) =
      .ok (.integer ((HLLProof.zeros bits left : Nat) : Int)) := by
  induction left with
  | zero => intro bits; rw [«zeros/2».eq_def]; simp [HLLProof.zeros]
  | succ left ih =>
    intro bits
    have rest := ih (bits / 2)
    have fewer : ((left + 1 : Nat) : Int) - 1 = (left : Int) := by omega
    have modulo := Erlang.erlang.«rem/2_nonneg» bits 2 (by omega) (by decide)
    have divided := Erlang.erlang.«div/2_nonneg» bits 2 (by omega) (by decide)
    rw [show (bits : Int) / 2 = ((bits / 2 : Nat) : Int) by omega] at divided
    have odd : ((bits : Int) % 2 = 1) = (bits % 2 = 1) := by apply propext; omega
    rw [«zeros/2».eq_def]
    split
    · rename_i zero; injection zero; omega
    · by_cases one : bits % 2 = 1
      · simp [odd, one, HLLProof.zeros]
      · simp only [modulo, divided, bind, Except.bind, Erlang.erlang.«==/2_integers», odd, one,
          ite_false, Erlang.erlang.«-/2_integers», fewer, rest, Erlang.erlang.«+/2_integers»,
          HLLProof.zeros, Term.false]
        simp

theorem highest_rank_returns {n : Nat} (high : n ≤ 16) (i : Nat) (items : List Term) :
    «highest_rank/3» (.integer n) (.integer i) (Term.list items) =
      .ok (.integer ((highest n i items : Nat) : Int)) := by
  induction items with
  | nil => rw [«highest_rank/3».eq_def]; simp [highest]
  | cons item items ih =>
    obtain ⟨hashed, _⟩ := (hash_returns item).choose_spec
    have positive := Nat.two_pow_pos n
    unfold highest hashOf
    generalize (hash_returns item).choose = h at *
    have modulo := Erlang.erlang.«rem/2_nonneg» h ((2 ^ n : Nat) : Int) (by omega) (by omega)
    have divided := Erlang.erlang.«div/2_nonneg» h ((2 ^ n : Nat) : Int) (by omega) (by omega)
    rw [← Int.natCast_emod] at modulo
    rw [← Int.natCast_ediv] at divided
    have width : (58 : Int) - n = ((58 - n : Nat) : Int) := by omega
    have same : (((h % 2 ^ n : Nat) : Int) = i) = (picked n h = i) := by
      unfold picked; apply propext; omega
    have rank : ((HLLProof.zeros (h / 2 ^ n) (58 - n) : Nat) : Int) + 1 = (rankOf n h : Nat) := by
      unfold rankOf; omega
    rw [«highest_rank/3».eq_def]
    simp only [hashed, power_returns, ih, modulo, divided, bind, Except.bind,
      Erlang.erlang.«==/2_integers», same, Erlang.erlang.«-/2_integers», width, zeros_returns,
      Erlang.erlang.«+/2_integers», rank, Erlang.erlang.«max/2_integers»]
    by_cases here : picked n h = i
    · simp only [here, ite_true, Term.true]
      congr 2; omega
    · simp only [here, ite_false, Term.false]; rfl

theorem register_returns {p : Term} {out : List UInt8} {i : Nat} (inside : i < out.length) :
    «register/2» (sk p (bin out)) (.integer i) = .ok (.integer (out[i].toNat : Nat)) := by
  have read := Erlang.binary.at_binary out i inside
  unfold «register/2»
  simp [Term.getMapKeys, read]

theorem register_valid {n : Nat} {index : Term}
    (valid : «register?/2» (.integer n) index = .ok Term.true) :
    ∃ i : Nat, index = .integer i ∧ i < 2 ^ n := by
  unfold «register?/2» at valid
  cases index <;> simp at valid
  rename_i i
  by_cases low : 0 ≤ i
  case neg => simp [low] at valid
  simp only [low, power_returns] at valid
  by_cases within : i < ((2 ^ n : Nat) : Int)
  · exact ⟨i.toNat, by rw [Int.toNat_of_nonneg low], by omega⟩
  · simp [-Int.natCast_pow, within] at valid

end Elixir.Probably.HLLLawsTest
