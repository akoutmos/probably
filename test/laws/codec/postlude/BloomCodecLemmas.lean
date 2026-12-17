module

public import BlocksBytes
public import BloomShape
public import FieldLemmas

@[expose] public section

namespace BloomProof
open Lynx Lynx.Term.Bitstring BlocksProof CodecProof Elixir.Probably.Codec

theorem blockBits_whole (w : Bits) (n : Nat) : Whole (blockBits w 0 n) := by
  unfold Whole; rw [blockBits_length]; omega

theorem to_bytes_returns {n k : Nat} (size : Size n k) (w : Bits) :
    Elixir.Probably.Bloom.«to_bytes/1» (filter n k w) = .ok (ofBits (blockBits w 0 n)) := by
  unfold Elixir.Probably.Bloom.«to_bytes/1»
  simp [Term.getMapKeys, BlocksProof.to_bytes_returns size.blocks]

theorem from_bytes_returns {n k : Nat} (size : Size n k) {w : Bits} (good : Good w) :
    Elixir.Probably.Bloom.«from_bytes/3» (.integer n) (.integer k) (ofBits (blockBits w 0 n)) =
      .ok (filter n k w) := by
  unfold Elixir.Probably.Bloom.«from_bytes/3»
  simp [size_of size, BlocksProof.from_bytes_returns size.blocks good]

/-- What the checksum takes besides the content. -/
abbrev tag (k : Nat) : Term := .tuple #[.integer 2, .integer k]

theorem encode_returns {n k sum : Nat} (size : Size n k) {w : Bits}
    (summed : «checksum/2» (tag k) (ofBits (blockBits w 0 n)) = .ok (.integer sum)) :
    «encode/1» (filter n k w) = .ok (ofBits (fields 2 k sum (blockBits w 0 n))) := by
  have w8 := fun v : Int => segment v 8
  have w32 := fun v : Int => segment v 32
  simp only [Int.cast_ofNat_Int] at w8 w32
  unfold «encode/1»
  simp [Term.getMapKeys, to_bytes_returns size, summed, Except.bind]
  rw [whole_segment (blockBits_whole w n)]
  simp only [w8, w32, append_bits]
  rfl

theorem bytes_size {bits : List Bool} {n : Nat} (length : bits.length = 8 * n) :
    Erlang.erlang.«byte_size/1» (ofBits bits) = .ok (.integer n) := by
  simp [Erlang.erlang.«byte_size/1», ofBits, length]
  omega

theorem decode_fields {n k sum : Nat} (size : Size n k) {w : Bits} (good : Good w)
    (bound : sum < 2 ^ 32)
    (summed : «checksum/2» (tag k) (ofBits (blockBits w 0 n)) = .ok (.integer sum)) :
    «decode/1» (ofBits (fields 2 k sum (blockBits w 0 n))) =
      .ok (.tuple #[.atom "ok", filter n k w]) := by
  have small : k < 2 ^ 8 := Nat.lt_of_le_of_lt size.many (by decide)
  have f1 := fun tail => field 1347568204 32 tail (by decide)
  have f2 := fun tail => field 1 8 tail (by decide)
  have f3 := fun tail => field k 8 tail small
  have f4 := fun tail => field sum 32 tail bound
  have f5 := fun tail => field 2 8 tail (by decide)
  simp only [Int.cast_ofNat_Int] at f1 f2 f3 f4 f5
  have read := from_bytes_returns size good
  have bytes := bytes_size (n := 112 * n) (by rw [blockBits_length w n 0]; omega)
  obtain ⟨⟨some, most⟩, one, many⟩ := size
  have quotient := Erlang.erlang.«div/2_nonneg» (112 * n : Nat) 112 (by omega) (by decide)
  rw [show ((112 * n : Nat) : Int) / 112 = (n : Int) by omega] at quotient
  have remainder := Erlang.erlang.«rem/2_nonneg» (112 * n : Nat) 112 (by omega) (by decide)
  rw [show ((112 * n : Nat) : Int) % 112 = 0 by omega] at remainder
  unfold «decode/1» fields
  simp only [f1, f2, f3, f4, f5, extract_some, whole_tail (blockBits_whole w n)]
  simp only [bytes, ok_bind, quotient, remainder]
  simp [show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega,
    show (112 : Int) ≤ 112 * n by omega, show (112 * n : Int) ≤ 3758096384 by omega, summed, read]

end BloomProof
