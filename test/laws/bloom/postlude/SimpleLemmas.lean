module

public import BitLemmas
public import PairLemmas
public import Elixir.Probably.BloomLawsTest

@[expose] public section

namespace Elixir.Probably.BloomLawsTest
open Lynx PairsProof BlocksProof ItemsProof BloomProof Elixir.Probably.Bloom

/-! The simple filter that the laws compare with. -/

theorem subset_returns (part list : List (Nat × Nat)) :
    Elixir.Probably.LawHelpers.«subset?/2» (Term.list (part.map place)) (Term.list (list.map place)) =
      .ok (if ∀ q ∈ part, q ∈ list then Term.true else Term.false) := by
  induction part with
  | nil => rw [Elixir.Probably.LawHelpers.«subset?/2».eq_def]; simp
  | cons q part ih =>
    rw [Elixir.Probably.LawHelpers.«subset?/2».eq_def]
    simp only [List.map_cons, has_returns, ih]
    by_cases here : q ∈ list
    · by_cases rest : ∀ r ∈ part, r ∈ list
      · rw [ite_eq_left here, ite_eq_left rest,
          ite_eq_left (List.forall_mem_cons.mpr ⟨here, rest⟩)]; rfl
      · rw [ite_eq_left here, ite_eq_right rest,
          ite_eq_right fun all => rest (List.forall_mem_cons.mp all).2]; rfl
    · rw [ite_eq_right here, ite_eq_right fun all => here (List.forall_mem_cons.mp all).1]; rfl

theorem bits_from_returns (b k : Nat) : ∀ seed : Nat,
    «bits_from/3» (.integer b) (.integer seed) (.integer k) =
      .ok (Term.list (((positions seed k).map fun p => (b, p)).map place)) := by
  induction k with
  | zero => intro seed; rw [«bits_from/3».eq_def]; simp [positions]
  | succ k ih =>
    intro seed
    have rest := ih (next seed)
    have fewer : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
    have sum : (seed : Int) * 331804573 + 1 = ((seed * 331804573 + 1 : Nat) : Int) := by omega
    have product : (seed : Int) * 896 = ((seed * 896 : Nat) : Int) := by omega
    have divided := Erlang.erlang.«div/2_nonneg» (seed * 896 : Nat) 536870912 (by omega) (by decide)
    have modulo := Erlang.erlang.«rem/2_nonneg» (seed * 331804573 + 1 : Nat) 536870912 (by omega)
      (by decide)
    rw [show ((seed * 896 : Nat) : Int) / 536870912 = ((bit seed : Nat) : Int) by
      unfold bit; omega] at divided
    rw [show ((seed * 331804573 + 1 : Nat) : Int) % 536870912 = ((next seed : Nat) : Int) by
      unfold next; omega] at modulo
    rw [«bits_from/3».eq_def]
    split
    · rename_i zero; injection zero; omega
    · simp only [Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»,
        Erlang.erlang.«-/2_integers», ok_bind, sum, product, divided, modulo, fewer, rest]
      rfl

theorem bits_returns {n : Nat} (some : 1 ≤ n) (k : Nat) (item : Term) :
    «bits/3» (.integer n) (.integer k) item = .ok (Term.list ((places n k item).map place)) := by
  obtain ⟨hashed, _⟩ := (hash_returns item).choose_spec
  unfold «bits/3» places hashOf
  generalize (hash_returns item).choose = h at *
  have divided := Erlang.erlang.«div/2_nonneg» h 536870912 (by omega) (by decide)
  have modulo := Erlang.erlang.«rem/2_nonneg» h n (by omega) (by omega)
  rw [show (h : Int) / 536870912 = ((h / 536870912 : Nat) : Int) by omega] at divided
  rw [← Int.natCast_emod] at modulo
  simp only [hashed, ok_bind, divided, modulo, bits_from_returns]

theorem all_bits_returns {n : Nat} (some : 1 ≤ n) (k : Nat) (items : List Term) :
    «all_bits/3» (.integer n) (.integer k) (Term.list items) =
      .ok (Term.list ((items.flatMap (places n k)).map place)) := by
  induction items with
  | nil => rw [«all_bits/3».eq_def]; simp
  | cons item items ih =>
    rw [«all_bits/3».eq_def]
    simp only [bits_returns some, ih, ok_bind, Erlang.erlang.«++/2_lists», List.flatMap_cons,
      List.map_append]

/-- `member?` and the simple filter give the same answer. -/
theorem member_agrees {n k : Nat} (size : Size n k) (items : List Term) (item : Term) :
    «member?/2» (filter n k (listBits n k items)) item =
      .ok (if ∀ q ∈ places n k item, q ∈ items.flatMap (places n k)
        then Term.true else Term.false) := by
  obtain ⟨answer, returned, means⟩ := member_returns size (listBits n k items) item
  rw [has_item] at means
  simp only [on_list, Prod.eta] at means
  rw [returned]
  by_cases all : ∀ q ∈ places n k item, q ∈ items.flatMap (places n k)
  · rw [means.mpr all, ite_eq_left all]; rfl
  · have no : answer = false := by
      cases answer with
      | true => exact absurd (means.mp rfl) all
      | false => rfl
    rw [no, ite_eq_right all]; rfl

end Elixir.Probably.BloomLawsTest
