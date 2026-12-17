module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Elixir.Probably.Codec
public import HLLShape

@[expose] public section

namespace CodecProof
open Lynx Lynx.Term.Bitstring HLLProof Elixir.Probably.Codec

/-! The format that all sketches share. -/

theorem bin_bits (bytes : List UInt8) : bin bytes = ofBits (toBits ⟨bytes.toArray⟩ 0) :=
  (ofBits_toBits_aligned _).symm

/-- The bits of an encoded sketch, as big-endian fields followed by its content. -/
def fields (kind : Int) (parameter sum : Nat) (content : List Bool) : List Bool :=
  integerBits 1347568204 32 false ++ (integerBits 1 8 false ++ (integerBits kind 8 false ++
    (integerBits 1 8 false ++ (integerBits parameter 8 false ++ (integerBits sum 32 false ++
      content)))))

theorem checksum_returns (n : Nat) (content : Term) :
    ∃ sum : Nat, «checksum/2» (.integer n) content = .ok (.integer sum) ∧ sum < 2 ^ 32 := by
  obtain ⟨sum, returns, bound⟩ := Erlang.erlang.phash2_range_bounded
    (.tuple #[.integer n, content]) (2 ^ 32) (by decide) (by decide)
  exact ⟨sum, returns, bound⟩

theorem field (value : Nat) (width : Nat) (tail : List Bool) (bound : value < 2 ^ width) :
    matchInteger (ofBits (integerBits value width false ++ tail)) (.integer width) 1
        Bool.false Bool.false = some (.integer value, ofBits tail) := by
  have := matchInteger_prefix (integerBits value width false) tail
  simpa [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt bound] using this

theorem segment (value : Int) (width : Nat) :
    integerSegment (.integer value) (.integer width) 1 Bool.false =
      .ok (ofBits (integerBits value width false)) := integerSegment_bits value width

theorem match_natural (input : Term) (width : Int) :
    matchInteger input (.integer width) 1 Bool.false Bool.false = none ∨
      ∃ (value : Nat) (rest : List Bool),
        matchInteger input (.integer width) 1 Bool.false Bool.false =
          some (.integer value, ofBits rest) := by
  cases input <;> try exact .inl rfl
  simp only [matchInteger]
  split
  · split
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- Whole bytes are a binary. -/
theorem bits_bin {bits : List Bool} (whole : matchTail (ofBits bits) (.atom "all") 8 = Bool.true) :
    ∃ bytes, ofBits bits = bin bytes := by
  have size : bits.length % 8 = 0 := by simpa [matchTail, ofBits, pack_bitSize] using whole
  have whole : (⟨bits.length % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 := Fin.ext size
  refine ⟨(pack bits).data.toList, ?_⟩
  unfold ofBits bin
  congr

end CodecProof
