module

public import BlocksBytes
public import MinHashShape
public import BloomCodecLemmas

@[expose] public section

namespace MinHashProof
open Lynx Lynx.Term.Bitstring BlocksProof CodecProof Elixir.Probably.Codec

theorem to_bytes_returns {a : Nat} (size : Size a) (w : Bits) :
    Elixir.Probably.MinHash.«to_bytes/1» (sketch a w) = .ok (ofBits (blockBits w 0 a)) := by
  have written := BlocksProof.to_bytes_returns size.count w
  unfold Elixir.Probably.MinHash.«to_bytes/1»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, size_of size, written]

theorem from_bytes_returns {a : Nat} (size : Size a) {w : Bits} (good : Good w) :
    Elixir.Probably.MinHash.«from_bytes/2» (.integer a) (ofBits (blockBits w 0 a)) =
      .ok (sketch a w) := by
  have read := BlocksProof.from_bytes_returns size.count good
  have rounded : (a : Int) * 16 = ((a * 16 : Nat) : Int) := by omega
  unfold Elixir.Probably.MinHash.«from_bytes/2»
  simp [-Int.natCast_mul, rounded, read]

/-- What the checksum takes besides the content. -/
abbrev tag : Term := .tuple #[.integer 4, .integer 0]

theorem encode_returns {a sum : Nat} (size : Size a) {w : Bits}
    (summed : «checksum/2» tag (ofBits (blockBits w 0 a)) = .ok (.integer sum)) :
    «encode/1» (sketch a w) = .ok (ofBits (fields 4 0 sum (blockBits w 0 a))) := by
  have w8 := fun v : Int => segment v 8
  have w32 := fun v : Int => segment v 32
  simp only [Int.cast_ofNat_Int] at w8 w32
  unfold «encode/1»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, to_bytes_returns size, summed, Except.bind]
  rw [whole_segment (BloomProof.blockBits_whole w a)]
  simp only [w8, w32, append_bits]
  rfl

theorem decode_fields {a sum : Nat} (size : Size a) {w : Bits} (good : Good w)
    (bound : sum < 2 ^ 32)
    (summed : «checksum/2» tag (ofBits (blockBits w 0 a)) = .ok (.integer sum)) :
    «decode/1» (ofBits (fields 4 0 sum (blockBits w 0 a))) =
      .ok (.tuple #[.atom "ok", sketch a w]) := by
  have f1 := fun tail => field 1347568204 32 tail (by decide)
  have f2 := fun tail => field 1 8 tail (by decide)
  have f3 := fun tail => field 0 8 tail (by decide)
  have f4 := fun tail => field sum 32 tail bound
  have f5 := fun tail => field 4 8 tail (by decide)
  simp only [Int.cast_ofNat_Int] at f1 f2 f3 f4 f5
  have read := from_bytes_returns size good
  have bytes := BloomProof.bytes_size (n := 112 * a) (by rw [blockBits_length w a 0]; omega)
  obtain ⟨some, most⟩ := size
  have quotient := Erlang.erlang.«div/2_nonneg» (112 * a : Nat) 112 (by omega) (by decide)
  rw [show ((112 * a : Nat) : Int) / 112 = (a : Int) by omega] at quotient
  have remainder := Erlang.erlang.«rem/2_nonneg» (112 * a : Nat) 112 (by omega) (by decide)
  rw [show ((112 * a : Nat) : Int) % 112 = 0 by omega] at remainder
  unfold «decode/1» fields
  simp only [Int.natCast_zero, f1, f2, f3, f4, f5, extract_some, whole_tail (BloomProof.blockBits_whole w a)]
  simp only [bytes, ok_bind, quotient, remainder]
  simp [show (112 : Int) ≤ 112 * a by omega, show (112 * a : Int) ≤ 458752 by omega, summed, read]

end MinHashProof
