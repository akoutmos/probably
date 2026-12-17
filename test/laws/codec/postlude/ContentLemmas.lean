module

public import FieldLemmas
public import BlocksBytes

@[expose] public section

namespace CodecProof
open Lynx Lynx.Term.Bitstring Elixir.Probably.Codec
open BlocksProof (Whole whole_segment whole_tail)

/-! Sketches that have no parameter, and read their own content. Their modules return either a
sketch or `:error`. -/

/-- The bits of an encoded sketch, with the number of its hash. -/
def contentFields (kind hash : Int) (sum : Nat) (content : List Bool) : List Bool :=
  integerBits 1347568204 32 false ++ (integerBits 1 8 false ++ (integerBits kind 8 false ++
    (integerBits hash 8 false ++ (integerBits 0 8 false ++ (integerBits sum 32 false ++
      content)))))

/-- What the checksum takes besides the content. -/
abbrev contentTag (kind : Int) : Term := .tuple #[.integer kind, .integer 0]

/-- What reading content may return: a sketch of the right kind, or an error. -/
def Reads (is : Term → Prop) (result : Except Exception Term) : Prop :=
  result = .ok (.atom "error") ∨ ∃ sketch, is sketch ∧ result = .ok (.tuple #[.atom "ok", sketch])

theorem byte_field (value : Int) (tail : List Bool) (low : 0 ≤ value) (high : value < 256) :
    matchInteger (ofBits (integerBits value 8 false ++ tail)) (.integer 8) 1 Bool.false
      Bool.false = some (.integer value, ofBits tail) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le low
  exact field n 8 tail (by omega)

theorem bits_some (bits : List Bool) : ofBits bits ≠ .atom "nil" := nofun

/-- Proves what encoding returns, from the bytes of the content and their checksum. -/
macro "encodes" written:term ", " summed:term ", " whole:term : tactic => `(tactic| (
  have w8 := fun v : Int => segment v 8
  have w32 := fun v : Int => segment v 32
  simp only [Int.cast_ofNat_Int] at w8 w32
  unfold Elixir.Probably.Codec.«encode/1»
  simp only [Term.getMapKeys]
  simp [$written:term, $summed:term, Except.bind]
  rw [whole_segment $whole]
  simp only [w8, w32, append_bits]
  rfl))

/-- Proves what decoding that returns, from what reading the content does. -/
macro "decodes" bound:term ", " summed:term ", " whole:term ", " read:term : tactic => `(tactic| (
  have f1 := fun tail => field 1347568204 32 tail (by decide)
  have f3 := fun tail => field _ 32 tail $bound
  simp only [Int.cast_ofNat_Int] at f1 f3
  unfold Elixir.Probably.Codec.«decode/1» contentFields
  simp only [f1, f3, byte_field, Int.reduceLE, Int.reduceLT, extract_some, whole_tail $whole]
  simp [$summed:term, $read:term, Elixir.Probably.Codec.«sketch_or_corrupt/1»]))

end CodecProof
