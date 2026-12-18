module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Elixir.Probably.IBLT

@[expose] public section

namespace IBLTProof
open Lynx Lynx.Term.Bitstring Elixir.Probably.IBLT

/-! How many bytes numbers take, and fields of that size. -/

theorem ok_bind (value : Term) (next : Term → Except Lynx.Exception Term) :
    (Except.ok value >>= next) = next value := by
  simp only [bind, Except.bind]

theorem pow_bytes (n : Nat) : 2 ^ (n * 8) = 256 ^ n := by
  rw [Nat.mul_comm, Nat.pow_mul]

/-- How many bytes a number takes. -/
def size (v : Nat) : Nat := if v = 0 then 0 else 1 + size (v / 256)
termination_by v
decreasing_by omega

theorem size_under (v : Nat) : v < 256 ^ size v := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    unfold size
    split
    · rename_i zero; simp [zero]
    · have := ih (v / 256) (by omega)
      rw [Nat.add_comm, Nat.pow_succ]; omega

theorem size_exact (n : Nat) : ∀ v : Nat, 256 ^ n ≤ v → v < 256 ^ (n + 1) → size v = n + 1 := by
  induction n with
  | zero =>
    intro v low high
    unfold size
    rw [ite_eq_right (by simp at low; omega), show v / 256 = 0 by simp at high; omega]
    unfold size
    simp
  | succ n ih =>
    intro v low high
    have positive : 0 < 256 ^ (n + 1) := Nat.pow_pos (by decide)
    unfold size
    rw [ite_eq_right (by omega), ih (v / 256)]
    · omega
    · rw [Nat.pow_succ] at low; omega
    · rw [Nat.pow_succ] at high; omega

theorem size_most (k : Nat) : ∀ v : Nat, v < 256 ^ k → size v ≤ k := by
  induction k with
  | zero => intro v small; unfold size; simp at small; simp [small]
  | succ k ih =>
    intro v small
    unfold size
    split
    · omega
    · have := ih (v / 256) (by rw [Nat.pow_succ] at small; omega)
      omega

theorem bytes_returns (v : Nat) : «bytes/1» (.integer v) = .ok (.integer (size v)) := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    rw [«bytes/1».eq_def]
    split
    · rename_i zero; injection zero with zero
      obtain rfl : v = 0 := by omega
      unfold size; rfl
    · rename_i some
      have nonzero : v ≠ 0 := by rintro rfl; exact some rfl
      have shift : Erlang.erlang.«bsr/2» (.integer v) (.integer 8) =
          .ok (.integer ((v / 256 : Nat) : Int)) := by
        have : Erlang.erlang.«bsr/2» (.integer v) (.integer 8) =
            .ok (.integer ((v >>> 8 : Nat) : Int)) := rfl
        rw [this, Nat.shiftRight_eq_div_pow]
      rw [size, ite_eq_right nonzero]
      simp only [shift, ok_bind, ih (v / 256) (by omega), Erlang.erlang.«+/2_integers»]
      congr 2

/-- Fields whose size is given in bytes. -/
theorem match_bytes (bits : List Bool) (n : Nat) :
    matchInteger (ofBits bits) (.integer n) 8 Bool.false Bool.false =
      matchInteger (ofBits bits) (.integer (n * 8 : Nat)) 1 Bool.false Bool.false := by
  simp [-Int.natCast_mul, matchInteger, ofBits]

theorem segment_bytes (v : Int) (n : Nat) : integerSegment (.integer v) (.integer n) 8 false =
    .ok (ofBits (integerBits v (n * 8) false)) := by
  simp [-Int.natCast_mul, integerSegment]

theorem segment_bits (v : Int) (n : Nat) :
    integerSegment (.integer v) (.integer n) 1 false = .ok (ofBits (integerBits v n false)) :=
  integerSegment_bits v n

end IBLTProof
