module

public import Lynx
public import Lynx.Modules.Erlang.binary

@[expose] public section

namespace BytesProof
open Lynx Lynx.Term.Bitstring

/-! Binaries as lists of bytes. -/

/-- A binary holding the given bytes. -/
abbrev bin (bytes : List UInt8) : Term := .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

theorem bin_bits (bytes : List UInt8) : bin bytes = ofBits (toBits ⟨bytes.toArray⟩ 0) :=
  (ofBits_toBits_aligned _).symm

/-- Whole bytes are a binary. -/
theorem bits_bin {bits : List Bool} (whole : bits.length % 8 = 0) :
    ∃ bytes : List UInt8, ofBits bits = bin bytes ∧ bytes.length * 8 = bits.length := by
  have whole' : (⟨bits.length % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 := Fin.ext whole
  refine ⟨(pack bits).data.toList, ?_, ?_⟩
  · unfold ofBits bin; congr
  · have size := pack_bitSize bits
    rw [whole'] at size
    unfold bitSize at size
    have same : (pack bits).data.toList.length = (pack bits).size := by
      rw [Array.length_toList]; rfl
    rw [same]
    split at size
    · omega
    · simpa using size

/-- Reading one byte. -/
theorem at_returns {bytes : List UInt8} {i : Nat} (inside : i < bytes.length) :
    Erlang.binary.«at/2» (bin bytes) (.integer i) = .ok (.integer (bytes.getD i 0).toNat) := by
  rw [Erlang.binary.at_binary bytes i inside, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem inside]
  rfl

end BytesProof
