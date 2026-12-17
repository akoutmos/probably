module

public import DecodeLemmas
public import Elixir.Probably.Ecto

@[expose] public section

namespace EctoProof
open Lynx Lynx.Term.Bitstring CodecProof Elixir.Probably.Codec Elixir.Probably.Ecto
open HLLProof (sk bin)
open BlocksProof (Bits blockBits)
open BloomProof (filter Size)

/-! Columns of any sketch. Loading and dumping only look at which one the
options of the field name. -/

abbrev options (kind : Term) : Term := .map [(.atom "sketch", kind)]
abbrev hll : Term := .atom "Elixir.Probably.HLL"
abbrev bloom : Term := .atom "Elixir.Probably.Bloom"
abbrev countMin : Term := .atom "Elixir.Probably.CountMin"
abbrev minHash : Term := .atom "Elixir.Probably.MinHash"
abbrev misraGries : Term := .atom "Elixir.Probably.MisraGries"

theorem dump_hll {p registers dumper encoded : Term}
    (encodes : «encode/1» (sk p registers) = .ok encoded) :
    «dump/3» (sk p registers) dumper (options hll) = .ok (.tuple #[.atom "ok", encoded]) := by
  unfold «dump/3»
  simp [Term.getMapKeys, encodes, Erlang.erlang.«and/2», Term.true]

theorem dump_bloom {n k : Nat} {w : Bits} {dumper encoded : Term}
    (encodes : «encode/1» (filter n k w) = .ok encoded) :
    «dump/3» (filter n k w) dumper (options bloom) = .ok (.tuple #[.atom "ok", encoded]) := by
  unfold «dump/3»
  simp [Term.getMapKeys, encodes, Erlang.erlang.«and/2», Term.true]

theorem dump_count_min {a d : Nat} {w : Bits} {dumper encoded : Term}
    (encodes : «encode/1» (CountMinProof.sketch a d w) = .ok encoded) :
    «dump/3» (CountMinProof.sketch a d w) dumper (options countMin) =
      .ok (.tuple #[.atom "ok", encoded]) := by
  unfold «dump/3»
  simp [Term.getMapKeys, encodes, Erlang.erlang.«and/2», Term.true]

theorem dump_min_hash {a : Nat} {w : Bits} {dumper encoded : Term}
    (encodes : «encode/1» (MinHashProof.sketch a w) = .ok encoded) :
    «dump/3» (MinHashProof.sketch a w) dumper (options minHash) =
      .ok (.tuple #[.atom "ok", encoded]) := by
  unfold «dump/3»
  simp [Term.getMapKeys, encodes, Erlang.erlang.«and/2», Term.true]

theorem dump_misra_gries {size total error : Nat} {counts : List (Term × Term)}
    {dumper encoded : Term}
    (encodes : «encode/1» (MisraGriesProof.sketch size counts total error) = .ok encoded) :
    «dump/3» (MisraGriesProof.sketch size counts total error) dumper (options misraGries) =
      .ok (.tuple #[.atom "ok", encoded]) := by
  unfold «dump/3»
  simp [Term.getMapKeys, encodes, Erlang.erlang.«and/2», Term.true]

/-- What loading a column of a given kind may return. -/
def Loads (kind column : Term) (result : Except Exception Term) : Prop :=
  (column = .atom "nil" ∧ result = .ok (.tuple #[.atom "ok", .atom "nil"])) ∨
    result = .ok (.atom "error") ∨
    (∃ (n : Nat) (bytes : List UInt8), kind = hll ∧ HLLProof.Good n bytes ∧
      result = .ok (.tuple #[.atom "ok", sk (.integer n) (bin bytes)])) ∨
    (∃ (n k : Nat) (w : Bits), kind = bloom ∧ Size n k ∧ BlocksProof.Good w ∧
      result = .ok (.tuple #[.atom "ok", filter n k w])) ∨
    (∃ (a d : Nat) (w : Bits), kind = countMin ∧ CountMinProof.Size a d ∧ BlocksProof.Good w ∧
      result = .ok (.tuple #[.atom "ok", CountMinProof.sketch a d w])) ∨
    (∃ (a : Nat) (w : Bits), kind = minHash ∧ MinHashProof.Size a ∧ BlocksProof.Good w ∧
      result = .ok (.tuple #[.atom "ok", MinHashProof.sketch a w])) ∨
    ∃ (size : Nat) (es : EntriesProof.Entries) (total error : Nat), kind = misraGries ∧
      MisraGriesProof.Good size es total error ∧ result =
        .ok (.tuple #[.atom "ok", MisraGriesProof.sketch size (EntriesProof.enc es) total error])

theorem other_kind {name : String} {kind : Term} (other : ¬kind = .atom name) :
    Erlang.erlang.«=:=/2» (.atom name) kind = .ok Term.false := by
  simp [Erlang.erlang.«=:=/2», other]

theorem load_safe (kind column : Term) {loader : Term} :
    Loads kind column («load/3» column loader (options kind)) := by
  by_cases none : column = .atom "nil"
  · subst none; exact .inl ⟨rfl, by simp [«load/3»]⟩
  · rcases decode_safe column with
      ⟨reason, failed⟩ | ⟨n, bytes, good, decoded⟩ | ⟨n, k, w, size, good, decoded⟩ |
      ⟨a, d, w, size, good, decoded⟩ | ⟨a, w, size, good, decoded⟩ |
      ⟨size, es, total, error, good, decoded⟩
    · refine .inr (.inl ?_)
      unfold «load/3»
      split
      · rename_i eq; simp_all
      · simp [failed, Term.getMapKeys]
    · by_cases same : kind = hll
      · refine .inr (.inr (.inl ⟨n, bytes, same, good, ?_⟩))
        subst same
        unfold «load/3»
        split
        · rename_i eq; simp_all
        · simp [decoded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true]
      · refine .inr (.inl ?_)
        unfold «load/3»
        split
        · rename_i eq; simp_all
        · simp [decoded, Term.getMapKeys, other_kind same, Erlang.erlang.«and/2», Term.true,
            Term.false]
    · by_cases same : kind = bloom
      · refine .inr (.inr (.inr (.inl ⟨n, k, w, same, size, good, ?_⟩)))
        subst same
        unfold «load/3»
        split
        · rename_i eq; simp_all
        · simp [decoded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true]
      · refine .inr (.inl ?_)
        unfold «load/3»
        split
        · rename_i eq; simp_all
        · simp [decoded, Term.getMapKeys, other_kind same, Erlang.erlang.«and/2», Term.true,
            Term.false]

    · by_cases same : kind = countMin
      · refine .inr (.inr (.inr (.inr (.inl ⟨a, d, w, same, size, good, ?_⟩))))
        subst same
        unfold «load/3»
        split
        · rename_i eq; simp_all
        · simp [decoded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true]
      · refine .inr (.inl ?_)
        unfold «load/3»
        split
        · rename_i eq; simp_all
        · simp [decoded, Term.getMapKeys, other_kind same, Erlang.erlang.«and/2», Term.true,
            Term.false]

    · by_cases same : kind = minHash
      · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨a, w, same, size, good, ?_⟩)))))
        subst same
        unfold «load/3»
        split
        · rename_i eq; simp_all
        · simp [decoded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true]
      · refine .inr (.inl ?_)
        unfold «load/3»
        split
        · rename_i eq; simp_all
        · simp [decoded, Term.getMapKeys, other_kind same, Erlang.erlang.«and/2», Term.true,
            Term.false]

    · by_cases same : kind = misraGries
      · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨size, es, total, error, same, good, ?_⟩)))))
        subst same
        unfold «load/3»
        split
        · rename_i eq; simp_all
        · simp [decoded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true]
      · refine .inr (.inl ?_)
        unfold «load/3»
        split
        · rename_i eq; simp_all
        · simp [decoded, Term.getMapKeys, other_kind same, Erlang.erlang.«and/2», Term.true,
            Term.false]

theorem load_hll {n sum : Nat} {bytes : List UInt8} {loader : Term} (good : HLLProof.Good n bytes)
    (bound : sum < 2 ^ 32)
    (summed : «checksum/2» (HLLProof.tag n) (bin bytes) = .ok (.integer sum)) :
    «load/3» (ofBits (fields 1 n sum (toBits ⟨bytes.toArray⟩ 0))) loader (options hll) =
      .ok (.tuple #[.atom "ok", sk (.integer n) (bin bytes)]) := by
  have decoded := HLLProof.decode_fields good bound summed
  unfold «load/3»
  unfold ofBits at decoded ⊢
  simp [decoded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true]

theorem load_bloom {n k sum : Nat} {w : Bits} {loader : Term} (size : Size n k)
    (good : BlocksProof.Good w) (bound : sum < 2 ^ 32)
    (summed : «checksum/2» (BloomProof.tag k) (ofBits (blockBits w 0 n)) = .ok (.integer sum)) :
    «load/3» (ofBits (fields 2 k sum (blockBits w 0 n))) loader (options bloom) =
      .ok (.tuple #[.atom "ok", filter n k w]) := by
  have decoded := BloomProof.decode_fields size good bound summed
  unfold «load/3»
  unfold ofBits at decoded ⊢
  simp [decoded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true]

theorem load_count_min {a d sum : Nat} {w : Bits} {loader : Term} (size : CountMinProof.Size a d)
    (good : BlocksProof.Good w) (bound : sum < 2 ^ 32)
    (summed : «checksum/2» (CountMinProof.tag d) (ofBits (blockBits w 0 (a * d))) = .ok (.integer sum)) :
    «load/3» (ofBits (fields 3 d sum (blockBits w 0 (a * d)))) loader (options countMin) =
      .ok (.tuple #[.atom "ok", CountMinProof.sketch a d w]) := by
  have decoded := CountMinProof.decode_fields size good bound summed
  unfold «load/3»
  unfold ofBits at decoded ⊢
  simp [decoded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true]

theorem load_min_hash {a sum : Nat} {w : Bits} {loader : Term} (size : MinHashProof.Size a)
    (good : BlocksProof.Good w) (bound : sum < 2 ^ 32)
    (summed : «checksum/2» MinHashProof.tag (ofBits (blockBits w 0 a)) = .ok (.integer sum)) :
    «load/3» (ofBits (fields 4 0 sum (blockBits w 0 a))) loader (options minHash) =
      .ok (.tuple #[.atom "ok", MinHashProof.sketch a w]) := by
  have decoded := MinHashProof.decode_fields size good bound summed
  unfold «load/3»
  unfold ofBits at decoded ⊢
  simp [decoded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true]

theorem load_misra_gries {size total error : Nat} {counts : List (Term × Term)}
    {loader encoded : Term} (some : encoded ≠ .atom "nil")
    (decoded : «decode/1» encoded =
      .ok (.tuple #[.atom "ok", MisraGriesProof.sketch size counts total error])) :
    «load/3» encoded loader (options misraGries) =
      .ok (.tuple #[.atom "ok", MisraGriesProof.sketch size counts total error]) := by
  unfold «load/3»
  split
  · rename_i eq; exact absurd rfl some
  · simp [decoded, Term.getMapKeys, Erlang.erlang.«and/2», Term.true]

end EctoProof
