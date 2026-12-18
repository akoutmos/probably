module

public import BlocksBytes
public import CountMinShape
public import BloomCodecLemmas

@[expose] public section

namespace CountMinProof
open Lynx Lynx.Term.Bitstring BlocksProof CodecProof Elixir.Probably.Codec

theorem to_bytes_returns {a d : Nat} (size : Size a d) (w : Bits) :
    Elixir.Probably.CountMin.«to_bytes/1» (sketch a d w) =
      .ok (ofBits (blockBits w 0 (a * d))) := by
  have written := BlocksProof.to_bytes_returns size.blocks w
  unfold Elixir.Probably.CountMin.«to_bytes/1»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, size_of size, written]

theorem from_bytes_returns {a d : Nat} (size : Size a d) {w : Bits} (good : Good w) :
    Elixir.Probably.CountMin.«from_bytes/3» (.integer a) (.integer d)
        (ofBits (blockBits w 0 (a * d))) = .ok (sketch a d w) := by
  have read := BlocksProof.from_bytes_returns size.blocks good
  have product : (a : Int) * d = ((a * d : Nat) : Int) := (Int.natCast_mul _ _).symm
  have rounded : (a : Int) * 16 = ((a * 16 : Nat) : Int) := by omega
  unfold Elixir.Probably.CountMin.«from_bytes/3»
  simp [-Int.natCast_mul, product, rounded, read]

/-- What the checksum takes besides the content. -/
abbrev tag (d : Nat) : Term := .tuple #[.integer 3, .integer d]

theorem encode_returns {a d sum : Nat} (size : Size a d) {w : Bits}
    (summed : «checksum/2» (tag d) (ofBits (blockBits w 0 (a * d))) = .ok (.integer sum)) :
    «encode/1» (sketch a d w) = .ok (ofBits (fields 3 d sum (blockBits w 0 (a * d)))) := by
  have w8 := fun v : Int => segment v 8
  have w32 := fun v : Int => segment v 32
  simp only [Int.cast_ofNat_Int] at w8 w32
  unfold «encode/1»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, to_bytes_returns size, summed, Except.bind]
  rw [whole_segment (BloomProof.blockBits_whole w (a * d))]
  simp only [w8, w32, append_bits]
  rfl

/-- How many blocks a row has, as decoding computes it. -/
theorem split_rows {a d m : Nat} (one : 1 ≤ d) (length : m = 112 * (a * d)) :
    (m : Int) % (112 * d) = 0 ∧ (m : Int) / (112 * d) = a ∧ (112 * (d : Int)) ≠ 0 := by
  subst length
  have whole : ((112 * (a * d) : Nat) : Int) = (a : Int) * (112 * d) := by
    simp only [Int.natCast_mul]
    rw [Int.mul_left_comm]; rfl
  have nonzero : (112 * (d : Int)) ≠ 0 := by omega
  rw [whole]
  exact ⟨Int.mul_emod_left _ _, Int.mul_ediv_cancel _ nonzero, nonzero⟩

theorem rows_split {d m : Nat} (rows : (m : Int) % (112 * d) = 0) :
    ∃ a : Nat, m = 112 * (a * d) := by
  have whole : m % (112 * d) = 0 := by
    have : ((m % (112 * d) : Nat) : Int) = 0 := by
      rw [Int.natCast_emod, Int.natCast_mul]; exact rows
    omega
  obtain ⟨a, same⟩ := Nat.dvd_of_mod_eq_zero whole
  exact ⟨a, by rw [same, Nat.mul_assoc, Nat.mul_comm d a]⟩

theorem decode_fields {a d sum : Nat} (size : Size a d) {w : Bits} (good : Good w)
    (bound : sum < 2 ^ 32)
    (summed : «checksum/2» (tag d) (ofBits (blockBits w 0 (a * d))) = .ok (.integer sum)) :
    «decode/1» (ofBits (fields 3 d sum (blockBits w 0 (a * d)))) =
      .ok (.tuple #[.atom "ok", sketch a d w]) := by
  have small : d < 2 ^ 8 := Nat.lt_of_le_of_lt size.many (by decide)
  have f1 := fun tail => field 1347568204 32 tail (by decide)
  have f2 := fun tail => field 1 8 tail (by decide)
  have f3 := fun tail => field d 8 tail small
  have f4 := fun tail => field sum 32 tail bound
  have f5 := fun tail => field 3 8 tail (by decide)
  simp only [Int.cast_ofNat_Int] at f1 f2 f3 f4 f5
  have read := from_bytes_returns size good
  have bytes := BloomProof.bytes_size (n := 112 * (a * d))
    (by rw [blockBits_length w (a * d) 0]; omega)
  obtain ⟨rest, across, nonzero⟩ := split_rows (a := a) size.one rfl
  obtain ⟨⟨some, most⟩, one, many⟩ := size
  generalize length : 112 * (a * d) = m at *
  have quotient := Erlang.erlang.«div/2_nonneg» (m : Int) (112 * d) (by omega) nonzero
  have remainder := Erlang.erlang.«rem/2_nonneg» (m : Int) (112 * d) (by omega) nonzero
  rw [across] at quotient
  rw [rest] at remainder
  unfold «decode/1» fields
  simp only [f1, f2, f3, f4, f5, extract_some, whole_tail (BloomProof.blockBits_whole w (a * d))]
  simp only [bytes, ok_bind, Erlang.erlang.«*/2_integers», quotient, remainder]
  simp [show (1 : Int) ≤ d by omega, show (d : Int) ≤ 32 by omega,
    show (112 : Int) ≤ m by omega, show (m : Int) ≤ 3758096384 by omega, summed, read]

end CountMinProof
