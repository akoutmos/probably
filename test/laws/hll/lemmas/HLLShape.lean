module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Lynx.Modules.Erlang.binary
public import Elixir.Probably.HLL

@[expose] public section

namespace HLLProof
open Lynx Lynx.Term.Bitstring Elixir.Probably.HLL

/-! The registers as a list of bytes. -/

/-- A binary holding the given bytes. -/
abbrev bin (bytes : List UInt8) : Term := .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

/-- The struct `%Probably.HLL{precision: p, registers: registers}`. -/
abbrev sk (p registers : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Probably.HLL"), (.atom "precision", p),
    (.atom "registers", registers)]

theorem byte_segment (b : UInt8) (n : Int) (eq : n = b.toNat) :
    integerSegment (.integer n) (.integer 8) 1 Bool.false = .ok (bin [b]) := by
  subst eq; exact integerSegment_byte b

theorem toBits_length' (bytes : ByteArray) (last : Fin 8) :
    (toBits bytes last).length = bitSize bytes last := by simp [toBits]

theorem matchTail_bin (bytes : List UInt8) :
    matchTail (bin bytes) (.atom "all") 8 = Bool.true := by
  have whole : bitSize ⟨bytes.toArray⟩ 0 % 8 = 0 := by
    rw [← toBits_length', toBits_length_aligned]; omega
  simp [matchTail, whole]

theorem bin_segment (bytes : List UInt8) :
    binarySegment (bin bytes) (.atom "all") 8 = .ok (bin bytes) := binarySegment_aligned _

theorem ranks_within_returns (bytes : List UInt8) (h : Nat) :
    «ranks_within?/2» (bin bytes) (.integer h) =
      .ok (if ∀ x ∈ bytes, x.toNat ≤ h then Term.true else Term.false) := by
  induction bytes with
  | nil =>
    rw [«ranks_within?/2».eq_def]
    simp [matchInteger_byte_nil, matchEnd_byte_nil, Term.true]
  | cons b bytes ih =>
    rw [«ranks_within?/2».eq_def]
    simp only [matchInteger_byte, extract_some, matchTail_bin, Erlang.erlang.«=</2_integers»]
    by_cases low : b.toNat ≤ h
    · simp [low, ih]
    · simp [low]

theorem bsl_one (n : Nat) :
    Erlang.erlang.«bsl/2» (.integer 1) (.integer n) = .ok (.integer ((2 ^ n : Nat) : Int)) := by
  simp [Erlang.erlang.«bsl/2», Int.shiftLeft_eq]

/-- A list of registers that a sketch of precision `n` can hold. -/
structure Good (n : Nat) (bytes : List UInt8) : Prop where
  low : 4 ≤ n
  high : n ≤ 16
  length : bytes.length = 2 ^ n
  within : ∀ x ∈ bytes, x.toNat ≤ 59 - n

theorem valid_of_good {n : Nat} {bytes : List UInt8} (good : Good n bytes) :
    «valid?/1» (sk (.integer n) (bin bytes)) = .ok Term.true := by
  obtain ⟨low, high, length, within⟩ := good
  have sub : (59 - n : Int) = ((59 - n : Nat) : Int) := by omega
  have ranks := ranks_within_returns bytes (59 - n)
  rw [ite_eq_left within, ← sub] at ranks
  unfold «valid?/1»
  simp [Term.getMapKeys, Erlang.erlang.«byte_size/1», bsl_one, ByteArray.size, length, ranks,
    show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, Term.true]

theorem good_of_valid {p registers : Term}
    (valid : «valid?/1» (sk p registers) = .ok Term.true) :
    ∃ (n : Nat) (bytes : List UInt8), p = .integer n ∧ registers = bin bytes ∧ Good n bytes := by
  unfold «valid?/1» at valid
  cases p <;> simp [Term.getMapKeys] at valid
  rename_i p
  by_cases low : 4 ≤ p
  case neg => simp [low] at valid
  by_cases high : p ≤ 16
  case neg => simp [low, high] at valid
  obtain ⟨n, rfl⟩ : ∃ n : Nat, p = n := ⟨p.toNat, by omega⟩
  cases registers <;> simp [low, high] at valid
  rename_i bytes last aligned
  by_cases whole : last = 0
  case neg =>
    have other : Erlang.erlang.«is_binary/1» (.bitstring bytes last aligned) = .ok Term.false := by
      unfold Erlang.erlang.«is_binary/1»
      split
      · rename_i same; cases same; exact absurd rfl whole
      · rfl
    simp [other, Term.false] at valid
  subst whole
  obtain ⟨⟨bytes⟩⟩ := bytes
  by_cases length : bytes.length = 2 ^ n
  · refine ⟨n, bytes, rfl, rfl, by omega, by omega, length, ?_⟩
    have ranks := ranks_within_returns bytes (59 - n)
    rw [show ((59 - n : Nat) : Int) = 59 - n by omega] at ranks
    by_cases within : ∀ x ∈ bytes, x.toNat ≤ 59 - n
    · exact within
    · simp [bsl_one, Erlang.erlang.«byte_size/1», ByteArray.size, length, ranks, within] at valid
  · have length' : ¬ (bytes.length : Int) = 2 ^ n := by exact_mod_cast length
    simp [bsl_one, Erlang.erlang.«byte_size/1», ByteArray.size, length'] at valid

end HLLProof
