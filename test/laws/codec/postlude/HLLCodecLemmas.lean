module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Elixir.Probably.Codec
public import FieldLemmas

@[expose] public section

namespace HLLProof
open Lynx Lynx.Term.Bitstring CodecProof Elixir.Probably.HLL Elixir.Probably.Codec

/-- What the checksum takes besides the content. -/
abbrev tag (n : Nat) : Term := .tuple #[.integer 1, .integer n]

theorem encode_returns {n sum : Nat} {bytes : List UInt8}
    (summed : «checksum/2» (tag n) (bin bytes) = .ok (.integer sum)) :
    «encode/1» (sk (.integer n) (bin bytes)) = .ok (ofBits (fields 1 n sum (toBits ⟨bytes.toArray⟩ 0))) := by
  have w8 := fun v : Int => segment v 8
  have w32 := fun v : Int => segment v 32
  simp only [Int.cast_ofNat_Int] at w8 w32
  unfold «encode/1»
  simp [Term.getMapKeys, summed, Except.bind]
  rw [bin_segment, bin_bits]
  simp only [w8, w32, append_bits]
  rfl

theorem decode_fields {n sum : Nat} {bytes : List UInt8} (good : Good n bytes)
    (bound : sum < 2 ^ 32)
    (summed : «checksum/2» (tag n) (bin bytes) = .ok (.integer sum)) :
    «decode/1» (ofBits (fields 1 n sum (toBits ⟨bytes.toArray⟩ 0))) =
      .ok (.tuple #[.atom "ok", sk (.integer n) (bin bytes)]) := by
  have small : n < 2 ^ 8 := Nat.lt_of_le_of_lt good.high (by decide)
  have f1 := fun tail => field 1347568204 32 tail (by decide)
  have f2 := fun tail => field 1 8 tail (by decide)
  have f3 := fun tail => field n 8 tail small
  have f4 := fun tail => field sum 32 tail bound
  simp only [Int.cast_ofNat_Int] at f1 f2 f3 f4
  have valid := valid_of_good good
  have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer ((2 ^ n : Nat) : Int)) := by
    rw [← good.length]; rfl
  have low := good.low
  have high := good.high
  unfold «decode/1» fields
  simp only [f1, f2, f3, f4, extract_some, ← bin_bits, matchTail_bin]
  simp [show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, size, bsl_one, summed, valid]

theorem valid_returns (n : Nat) (bytes : List UInt8) (low : 4 ≤ n) (high : n ≤ 16)
    (length : bytes.length = 2 ^ n) :
    (Good n bytes ∧ «valid?/1» (sk (.integer n) (bin bytes)) = .ok Term.true) ∨
      «valid?/1» (sk (.integer n) (bin bytes)) = .ok Term.false := by
  by_cases within : ∀ x ∈ bytes, x.toNat ≤ 59 - n
  · exact .inl ⟨⟨low, high, length, within⟩, valid_of_good ⟨low, high, length, within⟩⟩
  · right
    have ranks := ranks_within_returns bytes (59 - n)
    rw [ite_eq_right within, show ((59 - n : Nat) : Int) = 59 - n by omega] at ranks
    unfold «valid?/1»
    simp [Term.getMapKeys, Erlang.erlang.«byte_size/1», bsl_one, ByteArray.size, length, ranks,
      show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega]
