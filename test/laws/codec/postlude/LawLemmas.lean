module

public import EctoLemmas
public import Elixir.Probably.CodecLawsTest

@[expose] public section

namespace Elixir.Probably.CodecLawsTest
open Lynx HLLProof CodecProof

/-! What the helpers of the laws return. -/

theorem hll_eq (p registers : Term) : «hll/2» p registers = .ok (sk p registers) := rfl

theorem bloom_eq (blocks hashes t : Term) : «bloom/3» blocks hashes t =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Probably.Bloom"), (.atom "blocks", blocks),
      (.atom "hashes", hashes), (.atom "tree", t)]) := rfl

theorem count_min_eq (width depth t : Term) : «count_min/3» width depth t =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Probably.CountMin"), (.atom "width", width),
      (.atom "depth", depth), (.atom "tree", t)]) := rfl

theorem min_hash_eq (slots t : Term) : «min_hash/2» slots t =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Probably.MinHash"), (.atom "slots", slots),
      (.atom "tree", t)]) := rfl

theorem misra_gries_eq (size counts total error : Term) :
    «misra_gries/4» size counts total error =
      .ok (.map [(.atom "__struct__", .atom "Elixir.Probably.MisraGries"), (.atom "size", size),
        (.atom "counts", counts), (.atom "total", total), (.atom "error", error)]) := rfl

theorem reservoir_eq (size total count entries : Term) : «reservoir/4» size total count entries =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Probably.Reservoir"), (.atom "size", size),
      (.atom "total", total), (.atom "count", count), (.atom "entries", entries)]) := rfl

theorem kll_eq (size total low high over under room levels : Term) :
    «kll/8» size total low high over under room levels =
      .ok (KLLProof.struct size total low high over under room levels) := rfl

theorem iblt_eq (width cells : Term) : «iblt/2» width cells =
    .ok (IBLTProof.struct width cells) := rfl

theorem binary_fuse_eq (bits seed wide segments table rest : Term) :
    «binary_fuse/6» bits seed wide segments table rest =
      .ok (FuseProof.struct bits seed wide segments table rest) := rfl

/-- `===` for what loading returns, when the map of cells is in another order. -/
theorem same_found {width : Nat} {es fs : List (Term × Term)} {content : IBLTProof.Content}
    (left : IBLTProof.Good width es content) (right : IBLTProof.Good width fs content) :
    Erlang.erlang.«=:=/2» (.tuple #[.atom "ok", IBLTProof.table width es])
      (.tuple #[.atom "ok", IBLTProof.table width fs]) = .ok Term.true := by
  have same := IBLTProof.same_table left right (.refl _)
  refine MisraGriesProof.equal_of_same ?_
  unfold EntriesProof.Same at same ⊢
  rw [Term.compareExact_tuple]
  simp [List.compareLex_cons_cons, List.compareLex_nil_nil, same]

/-- `===` for what loading returns, when the map of counters is in another order. -/
theorem found_equal {size total error : Nat} {es fs : EntriesProof.Entries}
    (distinct : EntriesProof.Distinct es) (perm : fs.Perm es) :
    Erlang.erlang.«=:=/2»
        (.tuple #[.atom "ok", MisraGriesProof.sketch size (EntriesProof.enc fs) total error])
        (.tuple #[.atom "ok", MisraGriesProof.sketch size (EntriesProof.enc es) total error]) =
      .ok Term.true := by
  have same := (MisraGriesProof.same_sketch (size := size) (total := total) (error := error)
    distinct perm).symm
  refine MisraGriesProof.equal_of_same ?_
  unfold EntriesProof.Same at same ⊢
  rw [Term.compareExact_tuple]
  simp [List.compareLex_cons_cons, List.compareLex_nil_nil, same]

theorem valid_sketch {module : String} {sketch : Term} (is : Sketch module sketch) :
    «valid?/1» sketch = .ok Term.true := by
  unfold «valid?/1»
  cases is with
  | hll good => simp [Term.getMapKeys, HLLProof.valid_of_good good]
  | bloom size good => simp [Term.getMapKeys, BloomProof.valid_of_good size good]
  | count_min size good => simp [Term.getMapKeys, CountMinProof.valid_of_good size good]
  | min_hash size good => simp [Term.getMapKeys, MinHashProof.valid_of_good size good]
  | misra_gries is =>
    obtain ⟨_, _, _, _, good, rfl⟩ := is
    simp [Term.getMapKeys, MisraGriesProof.valid_of_good good]
  | reservoir is =>
    obtain ⟨_, _, _, good, rfl⟩ := is
    simp [Term.getMapKeys, ReservoirProof.valid_of_good good]
  | kll is =>
    obtain ⟨_, _, _, _, _, _, _, good, rfl⟩ := is
    simp [Term.getMapKeys, KLLProof.valid_of_good good]
  | iblt is =>
    obtain ⟨_, _, _, good, rfl⟩ := is
    simp [Term.getMapKeys, IBLTProof.valid_of_good good]
  | binary_fuse is =>
    obtain ⟨_, _, _, _, _, _, good, rfl⟩ := is
    simp [Term.getMapKeys, FuseProof.valid_of_good good]

/-! The helpers for columns call the Ecto type of a sketch. -/

/-- Proves that loading any column is safe, from what it may return. -/
macro "safely" eq:ident ", " loads:term : tactic => `(tactic| (
  unfold «loads_safely?/2»
  rw [$eq:ident]
  rcases $loads:term with ⟨same, loaded⟩ | loaded | ⟨sketch, is, loaded⟩
  · subst same; simp [loaded]
  · simp [loaded, Term.true]
  · have valid := valid_sketch is
    obtain ⟨fields, same⟩ := is.struct
    rw [same] at valid loaded
    simp [loaded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true, valid]))

theorem dump_hll_eq (sketch : Term) : «dump/2» (.atom "Elixir.Probably.HLL") sketch =
    Elixir.Probably.HLL.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_hll_eq (column : Term) : «load/2» (.atom "Elixir.Probably.HLL") column =
    Elixir.Probably.HLL.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem loads_safely_hll (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.HLL") column = .ok Term.true := by
  safely load_hll_eq, EctoProof.hll_loads column (loader := .atom "nil") (params := .atom "nil")

theorem dump_bloom_eq (sketch : Term) : «dump/2» (.atom "Elixir.Probably.Bloom") sketch =
    Elixir.Probably.Bloom.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_bloom_eq (column : Term) : «load/2» (.atom "Elixir.Probably.Bloom") column =
    Elixir.Probably.Bloom.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem loads_safely_bloom (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.Bloom") column = .ok Term.true := by
  safely load_bloom_eq, EctoProof.bloom_loads column (loader := .atom "nil") (params := .atom "nil")

theorem dump_count_min_eq (sketch : Term) : «dump/2» (.atom "Elixir.Probably.CountMin") sketch =
    Elixir.Probably.CountMin.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_count_min_eq (column : Term) : «load/2» (.atom "Elixir.Probably.CountMin") column =
    Elixir.Probably.CountMin.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem loads_safely_count_min (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.CountMin") column = .ok Term.true := by
  safely load_count_min_eq, EctoProof.count_min_loads column (loader := .atom "nil") (params := .atom "nil")

theorem dump_min_hash_eq (sketch : Term) : «dump/2» (.atom "Elixir.Probably.MinHash") sketch =
    Elixir.Probably.MinHash.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_min_hash_eq (column : Term) : «load/2» (.atom "Elixir.Probably.MinHash") column =
    Elixir.Probably.MinHash.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem loads_safely_min_hash (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.MinHash") column = .ok Term.true := by
  safely load_min_hash_eq, EctoProof.min_hash_loads column (loader := .atom "nil") (params := .atom "nil")

theorem dump_misra_gries_eq (sketch : Term) : «dump/2» (.atom "Elixir.Probably.MisraGries") sketch =
    Elixir.Probably.MisraGries.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_misra_gries_eq (column : Term) : «load/2» (.atom "Elixir.Probably.MisraGries") column =
    Elixir.Probably.MisraGries.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem loads_safely_misra_gries (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.MisraGries") column = .ok Term.true := by
  safely load_misra_gries_eq, EctoProof.misra_gries_loads column (loader := .atom "nil") (params := .atom "nil")

theorem dump_reservoir_eq (sketch : Term) : «dump/2» (.atom "Elixir.Probably.Reservoir") sketch =
    Elixir.Probably.Reservoir.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_reservoir_eq (column : Term) : «load/2» (.atom "Elixir.Probably.Reservoir") column =
    Elixir.Probably.Reservoir.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem loads_safely_reservoir (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.Reservoir") column = .ok Term.true := by
  safely load_reservoir_eq, EctoProof.reservoir_loads column (loader := .atom "nil") (params := .atom "nil")

theorem dump_kll_eq (sketch : Term) : «dump/2» (.atom "Elixir.Probably.KLL") sketch =
    Elixir.Probably.KLL.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_kll_eq (column : Term) : «load/2» (.atom "Elixir.Probably.KLL") column =
    Elixir.Probably.KLL.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem loads_safely_kll (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.KLL") column = .ok Term.true := by
  safely load_kll_eq, EctoProof.kll_loads column (loader := .atom "nil") (params := .atom "nil")

theorem dump_iblt_eq (sketch : Term) : «dump/2» (.atom "Elixir.Probably.IBLT") sketch =
    Elixir.Probably.IBLT.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_iblt_eq (column : Term) : «load/2» (.atom "Elixir.Probably.IBLT") column =
    Elixir.Probably.IBLT.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem loads_safely_iblt (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.IBLT") column = .ok Term.true := by
  safely load_iblt_eq, EctoProof.iblt_loads column (loader := .atom "nil") (params := .atom "nil")

theorem dump_binary_fuse_eq (sketch : Term) : «dump/2» (.atom "Elixir.Probably.BinaryFuse") sketch =
    Elixir.Probably.BinaryFuse.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_binary_fuse_eq (column : Term) : «load/2» (.atom "Elixir.Probably.BinaryFuse") column =
    Elixir.Probably.BinaryFuse.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem loads_safely_binary_fuse (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.BinaryFuse") column = .ok Term.true := by
  safely load_binary_fuse_eq, EctoProof.binary_fuse_loads column (loader := .atom "nil") (params := .atom "nil")

end Elixir.Probably.CodecLawsTest
