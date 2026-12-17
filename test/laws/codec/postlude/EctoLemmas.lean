module

public import DecodeLemmas
public import Elixir.Probably.HLL.Ecto
public import Elixir.Probably.Bloom.Ecto
public import Elixir.Probably.CountMin.Ecto
public import Elixir.Probably.MinHash.Ecto
public import Elixir.Probably.MisraGries.Ecto

@[expose] public section

namespace EctoProof
open Lynx Lynx.Term.Bitstring CodecProof Elixir.Probably.Codec
open HLLProof (sk bin)
open BlocksProof (Bits blockBits)
open BloomProof (filter Size)

/-! Columns. Every sketch has an Ecto type of its own, and all of them load and dump in
the same way. Neither looks at the options of the field. -/

/-- What loading a column may return. -/
def Loads (valid : Term → Prop) (column : Term) (result : Except Exception Term) : Prop :=
  (column = .atom "nil" ∧ result = .ok (.tuple #[.atom "ok", .atom "nil"])) ∨
    result = .ok (.atom "error") ∨
    ∃ sketch, valid sketch ∧ result = .ok (.tuple #[.atom "ok", sketch])

def IsHLL (sketch : Term) : Prop :=
  ∃ (n : Nat) (bytes : List UInt8), HLLProof.Good n bytes ∧
    sketch = sk (.integer n) (bin bytes)

theorem hll_loads (column : Term) {loader params : Term} :
    Loads IsHLL column (Elixir.Probably.HLL.Ecto.«load/3» column loader params) := by
  unfold Elixir.Probably.HLL.Ecto.«load/3»
  split
  · exact .inl ⟨rfl, rfl⟩
  · rcases decode_safe column with
      ⟨reason, failed⟩ | ⟨n, bytes, good, decoded⟩ | ⟨n, k, w, size, good, decoded⟩ |
      ⟨a, d, w, size, good, decoded⟩ | ⟨a, w, size, good, decoded⟩ |
      ⟨size, es, total, error, good, decoded⟩
    · exact .inr (.inl (by simp [failed]))
    · exact .inr (.inr ⟨_, ⟨n, bytes, good, rfl⟩, by simp [decoded, Term.getMapKeys]⟩)
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))

def IsBloom (sketch : Term) : Prop :=
  ∃ (n k : Nat) (w : Bits), Size n k ∧ BlocksProof.Good w ∧ sketch = filter n k w

theorem bloom_loads (column : Term) {loader params : Term} :
    Loads IsBloom column (Elixir.Probably.Bloom.Ecto.«load/3» column loader params) := by
  unfold Elixir.Probably.Bloom.Ecto.«load/3»
  split
  · exact .inl ⟨rfl, rfl⟩
  · rcases decode_safe column with
      ⟨reason, failed⟩ | ⟨n, bytes, good, decoded⟩ | ⟨n, k, w, size, good, decoded⟩ |
      ⟨a, d, w, size, good, decoded⟩ | ⟨a, w, size, good, decoded⟩ |
      ⟨size, es, total, error, good, decoded⟩
    · exact .inr (.inl (by simp [failed]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inr ⟨_, ⟨n, k, w, size, good, rfl⟩, by simp [decoded, Term.getMapKeys]⟩)
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))

def IsCountMin (sketch : Term) : Prop :=
  ∃ (a d : Nat) (w : Bits), CountMinProof.Size a d ∧ BlocksProof.Good w ∧
    sketch = CountMinProof.sketch a d w

theorem count_min_loads (column : Term) {loader params : Term} :
    Loads IsCountMin column (Elixir.Probably.CountMin.Ecto.«load/3» column loader params) := by
  unfold Elixir.Probably.CountMin.Ecto.«load/3»
  split
  · exact .inl ⟨rfl, rfl⟩
  · rcases decode_safe column with
      ⟨reason, failed⟩ | ⟨n, bytes, good, decoded⟩ | ⟨n, k, w, size, good, decoded⟩ |
      ⟨a, d, w, size, good, decoded⟩ | ⟨a, w, size, good, decoded⟩ |
      ⟨size, es, total, error, good, decoded⟩
    · exact .inr (.inl (by simp [failed]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inr ⟨_, ⟨a, d, w, size, good, rfl⟩, by simp [decoded, Term.getMapKeys]⟩)
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))

def IsMinHash (sketch : Term) : Prop :=
  ∃ (a : Nat) (w : Bits), MinHashProof.Size a ∧ BlocksProof.Good w ∧
    sketch = MinHashProof.sketch a w

theorem min_hash_loads (column : Term) {loader params : Term} :
    Loads IsMinHash column (Elixir.Probably.MinHash.Ecto.«load/3» column loader params) := by
  unfold Elixir.Probably.MinHash.Ecto.«load/3»
  split
  · exact .inl ⟨rfl, rfl⟩
  · rcases decode_safe column with
      ⟨reason, failed⟩ | ⟨n, bytes, good, decoded⟩ | ⟨n, k, w, size, good, decoded⟩ |
      ⟨a, d, w, size, good, decoded⟩ | ⟨a, w, size, good, decoded⟩ |
      ⟨size, es, total, error, good, decoded⟩
    · exact .inr (.inl (by simp [failed]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inr ⟨_, ⟨a, w, size, good, rfl⟩, by simp [decoded, Term.getMapKeys]⟩)
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))

def IsMisraGries (sketch : Term) : Prop :=
  ∃ (size : Nat) (es : EntriesProof.Entries) (total error : Nat),
    MisraGriesProof.Good size es total error ∧
      sketch = MisraGriesProof.sketch size (EntriesProof.enc es) total error

theorem misra_gries_loads (column : Term) {loader params : Term} :
    Loads IsMisraGries column (Elixir.Probably.MisraGries.Ecto.«load/3» column loader params) := by
  unfold Elixir.Probably.MisraGries.Ecto.«load/3»
  split
  · exact .inl ⟨rfl, rfl⟩
  · rcases decode_safe column with
      ⟨reason, failed⟩ | ⟨n, bytes, good, decoded⟩ | ⟨n, k, w, size, good, decoded⟩ |
      ⟨a, d, w, size, good, decoded⟩ | ⟨a, w, size, good, decoded⟩ |
      ⟨size, es, total, error, good, decoded⟩
    · exact .inr (.inl (by simp [failed]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inl (by simp [decoded, Term.getMapKeys]))
    · exact .inr (.inr ⟨_, ⟨size, es, total, error, good, rfl⟩, by simp [decoded, Term.getMapKeys]⟩)

theorem dump_hll {p registers dumper params encoded : Term}
    (encodes : «encode/1» (sk p registers) = .ok encoded) :
    Elixir.Probably.HLL.Ecto.«dump/3» (sk p registers) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  unfold Elixir.Probably.HLL.Ecto.«dump/3»
  simp [Term.getMapKeys, encodes]

theorem load_hll {p registers loader params encoded : Term}
    (some : encoded ≠ .atom "nil")
    (decoded : «decode/1» encoded = .ok (.tuple #[.atom "ok", sk p registers])) :
    Elixir.Probably.HLL.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", sk p registers]) := by
  unfold Elixir.Probably.HLL.Ecto.«load/3»
  split
  · exact absurd rfl some
  · simp [decoded, Term.getMapKeys]

theorem dump_bloom {n k : Nat} {w : Bits} {dumper params encoded : Term}
    (encodes : «encode/1» (filter n k w) = .ok encoded) :
    Elixir.Probably.Bloom.Ecto.«dump/3» (filter n k w) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  unfold Elixir.Probably.Bloom.Ecto.«dump/3»
  simp [Term.getMapKeys, encodes]

theorem load_bloom {n k : Nat} {w : Bits} {loader params encoded : Term}
    (some : encoded ≠ .atom "nil")
    (decoded : «decode/1» encoded = .ok (.tuple #[.atom "ok", filter n k w])) :
    Elixir.Probably.Bloom.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", filter n k w]) := by
  unfold Elixir.Probably.Bloom.Ecto.«load/3»
  split
  · exact absurd rfl some
  · simp [decoded, Term.getMapKeys]

theorem dump_count_min {a d : Nat} {w : Bits} {dumper params encoded : Term}
    (encodes : «encode/1» (CountMinProof.sketch a d w) = .ok encoded) :
    Elixir.Probably.CountMin.Ecto.«dump/3» (CountMinProof.sketch a d w) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  unfold Elixir.Probably.CountMin.Ecto.«dump/3»
  simp [Term.getMapKeys, encodes]

theorem load_count_min {a d : Nat} {w : Bits} {loader params encoded : Term}
    (some : encoded ≠ .atom "nil")
    (decoded : «decode/1» encoded = .ok (.tuple #[.atom "ok", CountMinProof.sketch a d w])) :
    Elixir.Probably.CountMin.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", CountMinProof.sketch a d w]) := by
  unfold Elixir.Probably.CountMin.Ecto.«load/3»
  split
  · exact absurd rfl some
  · simp [decoded, Term.getMapKeys]

theorem dump_min_hash {a : Nat} {w : Bits} {dumper params encoded : Term}
    (encodes : «encode/1» (MinHashProof.sketch a w) = .ok encoded) :
    Elixir.Probably.MinHash.Ecto.«dump/3» (MinHashProof.sketch a w) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  unfold Elixir.Probably.MinHash.Ecto.«dump/3»
  simp [Term.getMapKeys, encodes]

theorem load_min_hash {a : Nat} {w : Bits} {loader params encoded : Term}
    (some : encoded ≠ .atom "nil")
    (decoded : «decode/1» encoded = .ok (.tuple #[.atom "ok", MinHashProof.sketch a w])) :
    Elixir.Probably.MinHash.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", MinHashProof.sketch a w]) := by
  unfold Elixir.Probably.MinHash.Ecto.«load/3»
  split
  · exact absurd rfl some
  · simp [decoded, Term.getMapKeys]

theorem dump_misra_gries {size total error : Nat} {counts : List (Term × Term)}
    {dumper params encoded : Term}
    (encodes : «encode/1» (MisraGriesProof.sketch size counts total error) = .ok encoded) :
    Elixir.Probably.MisraGries.Ecto.«dump/3» (MisraGriesProof.sketch size counts total error) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  unfold Elixir.Probably.MisraGries.Ecto.«dump/3»
  simp [Term.getMapKeys, encodes]

theorem load_misra_gries {size total error : Nat} {counts : List (Term × Term)}
    {loader params encoded : Term}
    (some : encoded ≠ .atom "nil")
    (decoded : «decode/1» encoded = .ok (.tuple #[.atom "ok", MisraGriesProof.sketch size counts total error])) :
    Elixir.Probably.MisraGries.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", MisraGriesProof.sketch size counts total error]) := by
  unfold Elixir.Probably.MisraGries.Ecto.«load/3»
  split
  · exact absurd rfl some
  · simp [decoded, Term.getMapKeys]

/-- What was encoded is never mistaken for an empty column. -/
theorem bits_some (bits : List Bool) : ofBits bits ≠ .atom "nil" := nofun

end EctoProof
