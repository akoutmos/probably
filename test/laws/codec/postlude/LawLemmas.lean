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

theorem valid_hll {n : Nat} {bytes : List UInt8} (good : HLLProof.Good n bytes) :
    «valid?/1» (sk (.integer n) (bin bytes)) = .ok Term.true := by
  unfold «valid?/1»
  simp [Term.getMapKeys, valid_of_good good]

theorem valid_bloom {n k : Nat} {w : BlocksProof.Bits} (size : BloomProof.Size n k)
    (good : BlocksProof.Good w) : «valid?/1» (BloomProof.filter n k w) = .ok Term.true := by
  unfold «valid?/1»
  simp [Term.getMapKeys, BloomProof.valid_of_good size good]

theorem valid_count_min {a d : Nat} {w : BlocksProof.Bits} (size : CountMinProof.Size a d)
    (good : BlocksProof.Good w) :
    «valid?/1» (CountMinProof.sketch a d w) = .ok Term.true := by
  unfold «valid?/1»
  simp [Term.getMapKeys, CountMinProof.valid_of_good size good]

theorem valid_min_hash {a : Nat} {w : BlocksProof.Bits} (size : MinHashProof.Size a)
    (good : BlocksProof.Good w) : «valid?/1» (MinHashProof.sketch a w) = .ok Term.true := by
  unfold «valid?/1»
  simp [Term.getMapKeys, MinHashProof.valid_of_good size good]

theorem valid_misra_gries {size total error : Nat} {es : EntriesProof.Entries}
    (good : MisraGriesProof.Good size es total error) :
    «valid?/1» (MisraGriesProof.sketch size (EntriesProof.enc es) total error) =
      .ok Term.true := by
  unfold «valid?/1»
  simp [Term.getMapKeys, MisraGriesProof.valid_of_good good]

/-! The helpers for columns call the Ecto type of a sketch. -/

theorem dump_hll_eq (sketch : Term) :
    «dump/2» (.atom "Elixir.Probably.HLL") sketch =
      Elixir.Probably.HLL.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_hll_eq (column : Term) :
    «load/2» (.atom "Elixir.Probably.HLL") column =
      Elixir.Probably.HLL.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem dump_bloom_eq (sketch : Term) :
    «dump/2» (.atom "Elixir.Probably.Bloom") sketch =
      Elixir.Probably.Bloom.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_bloom_eq (column : Term) :
    «load/2» (.atom "Elixir.Probably.Bloom") column =
      Elixir.Probably.Bloom.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem dump_count_min_eq (sketch : Term) :
    «dump/2» (.atom "Elixir.Probably.CountMin") sketch =
      Elixir.Probably.CountMin.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_count_min_eq (column : Term) :
    «load/2» (.atom "Elixir.Probably.CountMin") column =
      Elixir.Probably.CountMin.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem dump_min_hash_eq (sketch : Term) :
    «dump/2» (.atom "Elixir.Probably.MinHash") sketch =
      Elixir.Probably.MinHash.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_min_hash_eq (column : Term) :
    «load/2» (.atom "Elixir.Probably.MinHash") column =
      Elixir.Probably.MinHash.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem dump_misra_gries_eq (sketch : Term) :
    «dump/2» (.atom "Elixir.Probably.MisraGries") sketch =
      Elixir.Probably.MisraGries.Ecto.«dump/3» sketch (.atom "nil") (.atom "nil") := rfl

theorem load_misra_gries_eq (column : Term) :
    «load/2» (.atom "Elixir.Probably.MisraGries") column =
      Elixir.Probably.MisraGries.Ecto.«load/3» column (.atom "nil") (.atom "nil") := rfl

theorem loads_safely_hll (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.HLL") column = .ok Term.true := by
  unfold «loads_safely?/2»
  rw [load_hll_eq]
  rcases EctoProof.hll_loads column (loader := .atom "nil") (params := .atom "nil") with
    ⟨rfl, loaded⟩ | loaded | ⟨_, ⟨n, bytes, good, rfl⟩, loaded⟩
  · simp [loaded]
  · simp [loaded, Term.true]
  · simp [loaded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true, valid_hll good]

theorem loads_safely_bloom (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.Bloom") column = .ok Term.true := by
  unfold «loads_safely?/2»
  rw [load_bloom_eq]
  rcases EctoProof.bloom_loads column (loader := .atom "nil") (params := .atom "nil") with
    ⟨rfl, loaded⟩ | loaded | ⟨_, ⟨n, k, w, size, good, rfl⟩, loaded⟩
  · simp [loaded]
  · simp [loaded, Term.true]
  · simp [loaded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true, valid_bloom size good]

theorem loads_safely_count_min (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.CountMin") column = .ok Term.true := by
  unfold «loads_safely?/2»
  rw [load_count_min_eq]
  rcases EctoProof.count_min_loads column (loader := .atom "nil") (params := .atom "nil") with
    ⟨rfl, loaded⟩ | loaded | ⟨_, ⟨a, d, w, size, good, rfl⟩, loaded⟩
  · simp [loaded]
  · simp [loaded, Term.true]
  · simp [loaded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true, valid_count_min size good]

theorem loads_safely_min_hash (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.MinHash") column = .ok Term.true := by
  unfold «loads_safely?/2»
  rw [load_min_hash_eq]
  rcases EctoProof.min_hash_loads column (loader := .atom "nil") (params := .atom "nil") with
    ⟨rfl, loaded⟩ | loaded | ⟨_, ⟨a, w, size, good, rfl⟩, loaded⟩
  · simp [loaded]
  · simp [loaded, Term.true]
  · simp [loaded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true, valid_min_hash size good]

theorem loads_safely_misra_gries (column : Term) :
    «loads_safely?/2» (.atom "Elixir.Probably.MisraGries") column = .ok Term.true := by
  unfold «loads_safely?/2»
  rw [load_misra_gries_eq]
  rcases EctoProof.misra_gries_loads column (loader := .atom "nil") (params := .atom "nil") with
    ⟨rfl, loaded⟩ | loaded | ⟨_, ⟨size, es, total, error, good, rfl⟩, loaded⟩
  · simp [loaded]
  · simp [loaded, Term.true]
  · simp [loaded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true, valid_misra_gries good]

end Elixir.Probably.CodecLawsTest
