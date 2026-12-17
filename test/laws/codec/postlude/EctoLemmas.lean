module

public import DecodeLemmas
public import Elixir.Probably.HLL.Ecto
public import Elixir.Probably.Bloom.Ecto
public import Elixir.Probably.CountMin.Ecto
public import Elixir.Probably.MinHash.Ecto
public import Elixir.Probably.MisraGries.Ecto
public import Elixir.Probably.Reservoir.Ecto
public import Elixir.Probably.KLL.Ecto
public import Elixir.Probably.IBLT.Ecto
public import Elixir.Probably.BinaryFuse.Ecto

@[expose] public section

namespace EctoProof
open Lynx CodecProof Elixir.Probably.Codec

/-! Columns. Every sketch has an Ecto type of its own, and all of them load and dump in
the same way. Neither looks at the options of the field. -/

/-- The struct of a module. -/
abbrev struct (module : String) (fields : List (Term × Term)) : Term :=
  .map ((.atom "__struct__", .atom module) :: fields)

/-- What loading a column may return: nothing for an empty one, an error, or a sketch. -/
def Loads (module : String) (column : Term) (result : Except Exception Term) : Prop :=
  (column = .atom "nil" ∧ result = .ok (.tuple #[.atom "ok", .atom "nil"])) ∨
    result = .ok (.atom "error") ∨
    ∃ sketch, Sketch module sketch ∧ result = .ok (.tuple #[.atom "ok", sketch])

/-- Proves what loading any column returns, which is never a sketch of another module. -/
macro "loads" load:ident ", " own:str ", " column:ident : tactic => `(tactic| (
  unfold $load
  split
  · exact .inl ⟨rfl, rfl⟩
  · rcases decode_safe $column with ⟨reason, failed⟩ | ⟨module, sketch, is, decoded⟩
    · exact .inr (.inl (by simp [failed]))
    · obtain ⟨fields, same⟩ := is.struct
      by_cases equal : module = $own
      · subst equal
        refine .inr (.inr ⟨sketch, is, ?_⟩)
        rw [same] at decoded ⊢
        simp [decoded, Term.getMapKeys]
      · refine .inr (.inl ?_)
        rw [same] at decoded
        simp [decoded, Term.getMapKeys, equal]))

/-- Proves that dumping gives the bytes. -/
macro "dumps" dump:ident ", " encodes:ident : tactic => `(tactic| (
  unfold $dump; simp [Term.getMapKeys, $encodes:ident]))

/-- Proves that loading the bytes of a sketch gives it back. -/
macro "reloads" load:ident ", " some:ident ", " decodes:ident : tactic => `(tactic| (
  unfold $load
  split
  · exact absurd rfl $some
  · simp [$decodes:ident, Term.getMapKeys]))

theorem hll_loads (column : Term) {loader params : Term} :
    Loads "Elixir.Probably.HLL" column
      (Elixir.Probably.HLL.Ecto.«load/3» column loader params) := by
  loads Elixir.Probably.HLL.Ecto.«load/3», "Elixir.Probably.HLL", column

theorem dump_hll {fields : List (Term × Term)} {dumper params encoded : Term}
    (encodes : «encode/1» (struct "Elixir.Probably.HLL" fields) = .ok encoded) :
    Elixir.Probably.HLL.Ecto.«dump/3» (struct "Elixir.Probably.HLL" fields) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  dumps Elixir.Probably.HLL.Ecto.«dump/3», encodes

theorem load_hll {fields : List (Term × Term)} {loader params encoded : Term}
    (some : encoded ≠ .atom "nil") (decodes : «decode/1» encoded =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.HLL" fields])) :
    Elixir.Probably.HLL.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.HLL" fields]) := by
  reloads Elixir.Probably.HLL.Ecto.«load/3», some, decodes

theorem bloom_loads (column : Term) {loader params : Term} :
    Loads "Elixir.Probably.Bloom" column
      (Elixir.Probably.Bloom.Ecto.«load/3» column loader params) := by
  loads Elixir.Probably.Bloom.Ecto.«load/3», "Elixir.Probably.Bloom", column

theorem dump_bloom {fields : List (Term × Term)} {dumper params encoded : Term}
    (encodes : «encode/1» (struct "Elixir.Probably.Bloom" fields) = .ok encoded) :
    Elixir.Probably.Bloom.Ecto.«dump/3» (struct "Elixir.Probably.Bloom" fields) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  dumps Elixir.Probably.Bloom.Ecto.«dump/3», encodes

theorem load_bloom {fields : List (Term × Term)} {loader params encoded : Term}
    (some : encoded ≠ .atom "nil") (decodes : «decode/1» encoded =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.Bloom" fields])) :
    Elixir.Probably.Bloom.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.Bloom" fields]) := by
  reloads Elixir.Probably.Bloom.Ecto.«load/3», some, decodes

theorem count_min_loads (column : Term) {loader params : Term} :
    Loads "Elixir.Probably.CountMin" column
      (Elixir.Probably.CountMin.Ecto.«load/3» column loader params) := by
  loads Elixir.Probably.CountMin.Ecto.«load/3», "Elixir.Probably.CountMin", column

theorem dump_count_min {fields : List (Term × Term)} {dumper params encoded : Term}
    (encodes : «encode/1» (struct "Elixir.Probably.CountMin" fields) = .ok encoded) :
    Elixir.Probably.CountMin.Ecto.«dump/3» (struct "Elixir.Probably.CountMin" fields) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  dumps Elixir.Probably.CountMin.Ecto.«dump/3», encodes

theorem load_count_min {fields : List (Term × Term)} {loader params encoded : Term}
    (some : encoded ≠ .atom "nil") (decodes : «decode/1» encoded =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.CountMin" fields])) :
    Elixir.Probably.CountMin.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.CountMin" fields]) := by
  reloads Elixir.Probably.CountMin.Ecto.«load/3», some, decodes

theorem min_hash_loads (column : Term) {loader params : Term} :
    Loads "Elixir.Probably.MinHash" column
      (Elixir.Probably.MinHash.Ecto.«load/3» column loader params) := by
  loads Elixir.Probably.MinHash.Ecto.«load/3», "Elixir.Probably.MinHash", column

theorem dump_min_hash {fields : List (Term × Term)} {dumper params encoded : Term}
    (encodes : «encode/1» (struct "Elixir.Probably.MinHash" fields) = .ok encoded) :
    Elixir.Probably.MinHash.Ecto.«dump/3» (struct "Elixir.Probably.MinHash" fields) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  dumps Elixir.Probably.MinHash.Ecto.«dump/3», encodes

theorem load_min_hash {fields : List (Term × Term)} {loader params encoded : Term}
    (some : encoded ≠ .atom "nil") (decodes : «decode/1» encoded =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.MinHash" fields])) :
    Elixir.Probably.MinHash.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.MinHash" fields]) := by
  reloads Elixir.Probably.MinHash.Ecto.«load/3», some, decodes

theorem misra_gries_loads (column : Term) {loader params : Term} :
    Loads "Elixir.Probably.MisraGries" column
      (Elixir.Probably.MisraGries.Ecto.«load/3» column loader params) := by
  loads Elixir.Probably.MisraGries.Ecto.«load/3», "Elixir.Probably.MisraGries", column

theorem dump_misra_gries {fields : List (Term × Term)} {dumper params encoded : Term}
    (encodes : «encode/1» (struct "Elixir.Probably.MisraGries" fields) = .ok encoded) :
    Elixir.Probably.MisraGries.Ecto.«dump/3» (struct "Elixir.Probably.MisraGries" fields) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  dumps Elixir.Probably.MisraGries.Ecto.«dump/3», encodes

theorem load_misra_gries {fields : List (Term × Term)} {loader params encoded : Term}
    (some : encoded ≠ .atom "nil") (decodes : «decode/1» encoded =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.MisraGries" fields])) :
    Elixir.Probably.MisraGries.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.MisraGries" fields]) := by
  reloads Elixir.Probably.MisraGries.Ecto.«load/3», some, decodes

theorem reservoir_loads (column : Term) {loader params : Term} :
    Loads "Elixir.Probably.Reservoir" column
      (Elixir.Probably.Reservoir.Ecto.«load/3» column loader params) := by
  loads Elixir.Probably.Reservoir.Ecto.«load/3», "Elixir.Probably.Reservoir", column

theorem dump_reservoir {fields : List (Term × Term)} {dumper params encoded : Term}
    (encodes : «encode/1» (struct "Elixir.Probably.Reservoir" fields) = .ok encoded) :
    Elixir.Probably.Reservoir.Ecto.«dump/3» (struct "Elixir.Probably.Reservoir" fields) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  dumps Elixir.Probably.Reservoir.Ecto.«dump/3», encodes

theorem load_reservoir {fields : List (Term × Term)} {loader params encoded : Term}
    (some : encoded ≠ .atom "nil") (decodes : «decode/1» encoded =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.Reservoir" fields])) :
    Elixir.Probably.Reservoir.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.Reservoir" fields]) := by
  reloads Elixir.Probably.Reservoir.Ecto.«load/3», some, decodes

theorem kll_loads (column : Term) {loader params : Term} :
    Loads "Elixir.Probably.KLL" column
      (Elixir.Probably.KLL.Ecto.«load/3» column loader params) := by
  loads Elixir.Probably.KLL.Ecto.«load/3», "Elixir.Probably.KLL", column

theorem dump_kll {fields : List (Term × Term)} {dumper params encoded : Term}
    (encodes : «encode/1» (struct "Elixir.Probably.KLL" fields) = .ok encoded) :
    Elixir.Probably.KLL.Ecto.«dump/3» (struct "Elixir.Probably.KLL" fields) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  dumps Elixir.Probably.KLL.Ecto.«dump/3», encodes

theorem load_kll {fields : List (Term × Term)} {loader params encoded : Term}
    (some : encoded ≠ .atom "nil") (decodes : «decode/1» encoded =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.KLL" fields])) :
    Elixir.Probably.KLL.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.KLL" fields]) := by
  reloads Elixir.Probably.KLL.Ecto.«load/3», some, decodes

theorem iblt_loads (column : Term) {loader params : Term} :
    Loads "Elixir.Probably.IBLT" column
      (Elixir.Probably.IBLT.Ecto.«load/3» column loader params) := by
  loads Elixir.Probably.IBLT.Ecto.«load/3», "Elixir.Probably.IBLT", column

theorem dump_iblt {fields : List (Term × Term)} {dumper params encoded : Term}
    (encodes : «encode/1» (struct "Elixir.Probably.IBLT" fields) = .ok encoded) :
    Elixir.Probably.IBLT.Ecto.«dump/3» (struct "Elixir.Probably.IBLT" fields) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  dumps Elixir.Probably.IBLT.Ecto.«dump/3», encodes

theorem load_iblt {fields : List (Term × Term)} {loader params encoded : Term}
    (some : encoded ≠ .atom "nil") (decodes : «decode/1» encoded =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.IBLT" fields])) :
    Elixir.Probably.IBLT.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.IBLT" fields]) := by
  reloads Elixir.Probably.IBLT.Ecto.«load/3», some, decodes

theorem binary_fuse_loads (column : Term) {loader params : Term} :
    Loads "Elixir.Probably.BinaryFuse" column
      (Elixir.Probably.BinaryFuse.Ecto.«load/3» column loader params) := by
  loads Elixir.Probably.BinaryFuse.Ecto.«load/3», "Elixir.Probably.BinaryFuse", column

theorem dump_binary_fuse {fields : List (Term × Term)} {dumper params encoded : Term}
    (encodes : «encode/1» (struct "Elixir.Probably.BinaryFuse" fields) = .ok encoded) :
    Elixir.Probably.BinaryFuse.Ecto.«dump/3» (struct "Elixir.Probably.BinaryFuse" fields) dumper params =
      .ok (.tuple #[.atom "ok", encoded]) := by
  dumps Elixir.Probably.BinaryFuse.Ecto.«dump/3», encodes

theorem load_binary_fuse {fields : List (Term × Term)} {loader params encoded : Term}
    (some : encoded ≠ .atom "nil") (decodes : «decode/1» encoded =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.BinaryFuse" fields])) :
    Elixir.Probably.BinaryFuse.Ecto.«load/3» encoded loader params =
      .ok (.tuple #[.atom "ok", struct "Elixir.Probably.BinaryFuse" fields]) := by
  reloads Elixir.Probably.BinaryFuse.Ecto.«load/3», some, decodes

end EctoProof
