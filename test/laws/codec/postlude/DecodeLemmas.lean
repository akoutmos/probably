module

public import HLLCodecLemmas
public import BloomCodecLemmas
public import CountMinCodecLemmas
public import MinHashCodecLemmas
public import MisraGriesCodecLemmas
public import ReservoirCodecLemmas
public import KLLCodecLemmas
public import IBLTCodecLemmas
public import FuseCodecLemmas
public meta import Lean.Elab.Tactic

@[expose] public section

namespace CodecProof
open Lynx Lynx.Term.Bitstring Elixir.Probably.Codec
open HLLProof (sk bin bsl_one valid_returns)
open BlocksProof (Bits blockBits)
open BloomProof (filter Size)

/-- A valid sketch, and the module it belongs to. -/
inductive Sketch : String → Term → Prop
  | hll {n : Nat} {bytes : List UInt8} (good : HLLProof.Good n bytes) :
    Sketch "Elixir.Probably.HLL" (sk (.integer n) (bin bytes))
  | bloom {n k : Nat} {w : Bits} (size : Size n k) (good : BlocksProof.Good w) :
    Sketch "Elixir.Probably.Bloom" (filter n k w)
  | count_min {a d : Nat} {w : Bits} (size : CountMinProof.Size a d)
    (good : BlocksProof.Good w) :
    Sketch "Elixir.Probably.CountMin" (CountMinProof.sketch a d w)
  | min_hash {a : Nat} {w : Bits} (size : MinHashProof.Size a) (good : BlocksProof.Good w) :
    Sketch "Elixir.Probably.MinHash" (MinHashProof.sketch a w)
  | misra_gries {t : Term} (is : MisraGriesProof.Is t) : Sketch "Elixir.Probably.MisraGries" t
  | reservoir {t : Term} (is : ReservoirProof.Is t) : Sketch "Elixir.Probably.Reservoir" t
  | kll {t : Term} (is : KLLProof.Is t) : Sketch "Elixir.Probably.KLL" t
  | iblt {t : Term} (is : IBLTProof.Is t) : Sketch "Elixir.Probably.IBLT" t
  | binary_fuse {t : Term} (is : FuseProof.Is t) : Sketch "Elixir.Probably.BinaryFuse" t

/-- Every sketch is a struct of its module. -/
theorem Sketch.struct {module : String} {sketch : Term} (is : Sketch module sketch) :
    ∃ fields, sketch = .map ((.atom "__struct__", .atom module) :: fields) := by
  cases is with
  | misra_gries is => obtain ⟨_, _, _, _, _, rfl⟩ := is; exact ⟨_, rfl⟩
  | reservoir is => obtain ⟨_, _, _, _, rfl⟩ := is; exact ⟨_, rfl⟩
  | kll is => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := is; exact ⟨_, rfl⟩
  | iblt is => obtain ⟨_, _, _, _, rfl⟩ := is; exact ⟨_, rfl⟩
  | binary_fuse is => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := is; exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- What decoding may return: an error with a reason, or a valid sketch. -/
def Safe (result : Except Exception Term) : Prop :=
  (∃ reason, result = .ok (.tuple #[.atom "error", .atom reason])) ∨
    ∃ module sketch, Sketch module sketch ∧ result = .ok (.tuple #[.atom "ok", sketch])

theorem safe_error (reason : String) :
    Safe (.ok (.tuple #[.atom "error", .atom reason])) := .inl ⟨reason, rfl⟩

/-- Clauses tried in order are safe when the first is, whenever what it falls through to is,
and the later ones are. -/
theorem safe_clauses (first : (Unit → Except Exception Term) → Except Exception Term)
    (others : Unit → Except Exception Term)
    (safe : ∀ next : Unit → Except Exception Term, Safe (next ()) → Safe (first next))
    (rest : Safe (others ())) : Safe (first others) := safe others rest

/-- Apply `safe_clauses` to the two arguments of the translated clauses, which
unification alone would not tell apart. The goals are the first clause, and the others. -/
elab "clauses" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let arguments := (← goal.getType).appArg!.getAppArgs
  let goals ← goal.apply
    (Lean.mkAppN (Lean.mkConst ``safe_clauses) #[arguments[1]!, arguments[2]!])
  Lean.Elab.Tactic.replaceMainGoal goals

theorem safe_extract {input : Term} {width : Int} {body : Term → Term → Except Exception Term}
    {next : Unit → Except Exception Term} (rest : Safe (next ()))
    (safe : ∀ (value : Nat) (bits : List Bool), Safe (body (.integer value) (ofBits bits))) :
    Safe (extract (matchInteger input (.integer width) 1 Bool.false Bool.false) body next) := by
  rcases match_natural input width with none | ⟨value, bits, some⟩
  · simpa [none] using rest
  · simpa [some] using safe value bits

/-- A field that must have one value, and goes to the next clause when it has not. -/
macro "constant" rest:ident : tactic => `(tactic| (
  apply safe_extract $rest; intro _ _; split; rotate_left; exact $rest))

/-- The fields every sketch starts with: the name of the format, its version, the sketch and
its hash. -/
macro "start" rest:ident : tactic => `(tactic| (
  constant $rest; constant $rest; constant $rest; constant $rest))

theorem no_is_not_yes : Erlang.erlang.«=:=/2» (.atom "false") (.atom "true") =
    .ok (.atom "false") := by
  simp [Erlang.erlang.«=:=/2»]

/-- A clause of a sketch that reads its own content. -/
macro "content" rest:ident ", " tag:term ", " reads:term ", " is:term : tactic => `(tactic| (
  start $rest
  constant $rest
  apply safe_extract $rest
  intro sum bits
  split
  rotate_left
  exact $rest
  obtain ⟨found, summed, _⟩ := checksum_returns $tag (ofBits bits)
  have compare : ((found : Int) = sum) = (found = sum) := by apply propext; omega
  by_cases equal : found = sum
  case neg => simpa [summed, compare, equal] using safe_error _
  rcases $reads bits with failed | ⟨sketch, valid, read⟩
  · simpa [summed, compare, equal, failed, «sketch_or_corrupt/1»] using safe_error _
  · exact .inr ⟨_, _, $is valid, by simp [summed, equal, read, «sketch_or_corrupt/1»]⟩))

theorem decode_safe (input : Term) : Safe («decode/1» input) := by
  unfold «decode/1»
  clauses
  · -- A HyperLogLog sketch.
    intro next rest
    start rest
    apply safe_extract rest
    intro n b4
    apply safe_extract rest
    intro sum b5
    split
    case h_2 => exact rest
    rename_i whole
    obtain ⟨bytes, eq⟩ := bits_bin whole
    simp only [eq]
    by_cases low : 4 ≤ n
    case neg => simpa [show ¬ (4 : Int) ≤ n by omega] using rest
    by_cases high : n ≤ 16
    case neg => simpa [show (4 : Int) ≤ n by omega, show ¬ (n : Int) ≤ 16 by omega] using rest
    have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
    by_cases length : bytes.length = 2 ^ n
    case neg =>
      have length' : ¬ (bytes.length : Int) = 2 ^ n := by exact_mod_cast length
      simpa [show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, size, bsl_one, length']
        using rest
    obtain ⟨found, summed, _⟩ := checksum_returns (HLLProof.tag n) (bin bytes)
    by_cases same : found = sum
    case neg =>
      have same' : ¬ (found : Int) = sum := by omega
      simpa [show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, size, bsl_one, length,
        summed, same', Term.isMember] using safe_error _
    subst same
    rcases valid_returns n bytes low high length with ⟨good, valid⟩ | invalid
    · refine .inr ⟨_, _, .hll good, ?_⟩
      simp [show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, size, bsl_one, length,
        summed, valid]
    · simpa [show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, size, bsl_one, length,
        summed, invalid, Term.isMember] using safe_error _
  clauses
  · -- A Bloom filter.
    intro next rest
    start rest
    apply safe_extract rest
    intro k b4
    apply safe_extract rest
    intro sum b5
    split
    case h_2 => exact rest
    rename_i whole
    have aligned : b5.length % 8 = 0 := by simpa [matchTail, ofBits, pack_bitSize] using whole
    have bytes := BloomProof.bytes_size (bits := b5) (n := b5.length / 8) (by omega)
    have remainder := Erlang.erlang.«rem/2_nonneg» (b5.length / 8 : Nat) 112 (by omega) (by decide)
    have quotient := Erlang.erlang.«div/2_nonneg» (b5.length / 8 : Nat) 112 (by omega) (by decide)
    generalize size : b5.length / 8 = m at bytes remainder quotient
    rw [show (m : Int) % 112 = ((m % 112 : Nat) : Int) by omega] at remainder
    rw [show (m : Int) / 112 = ((m / 112 : Nat) : Int) by omega] at quotient
    simp only [bytes, BlocksProof.ok_bind, remainder, quotient]
    by_cases one : 1 ≤ k
    case neg => simpa [show ¬ (1 : Int) ≤ k by omega] using rest
    by_cases many : k ≤ 32
    case neg => simpa [show (1 : Int) ≤ k by omega, show ¬ (k : Int) ≤ 32 by omega] using rest
    by_cases some : 112 ≤ m
    case neg =>
      simpa [show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega,
        show ¬ (112 : Int) ≤ m by omega] using rest
    by_cases most : m ≤ 3758096384
    case neg =>
      simpa [show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega,
        show (112 : Int) ≤ m by omega, show ¬ (m : Int) ≤ 3758096384 by omega] using rest
    by_cases blocks : m % 112 = 0
    case neg =>
      simpa [show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega,
        show (112 : Int) ≤ m by omega, show (m : Int) ≤ 3758096384 by omega,
        show ¬ (m : Int) % 112 = 0 by omega] using rest
    have shape : Size (m / 112) k := ⟨⟨by omega, by omega⟩, one, many⟩
    obtain ⟨w, good, same⟩ := BlocksProof.bits_are_blocks (m / 112) b5 (by omega)
    have read := BloomProof.from_bytes_returns shape good
    rw [← same] at read
    obtain ⟨found, summed, _⟩ := checksum_returns (BloomProof.tag k) (ofBits b5)
    by_cases equal : found = sum
    case neg =>
      have equal' : ¬ (found : Int) = sum := by omega
      simpa [show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega,
        show (112 : Int) ≤ m by omega, show (m : Int) ≤ 3758096384 by omega, blocks, summed,
        equal', Term.isMember] using safe_error _
    subst equal
    refine .inr ⟨_, _, .bloom shape good, ?_⟩
    simp [show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega,
      show (112 : Int) ≤ m by omega, show (m : Int) ≤ 3758096384 by omega, blocks, summed, read,
      -Int.natCast_ediv]
  clauses
  · -- A Count-Min sketch.
    intro next rest
    start rest
    apply safe_extract rest
    intro d b4
    apply safe_extract rest
    intro sum b5
    split
    case h_2 => exact rest
    rename_i whole
    have aligned : b5.length % 8 = 0 := by simpa [matchTail, ofBits, pack_bitSize] using whole
    have bytes := BloomProof.bytes_size (bits := b5) (n := b5.length / 8) (by omega)
    generalize size : b5.length / 8 = m at bytes
    simp only [bytes, BlocksProof.ok_bind, Erlang.erlang.«*/2_integers»]
    by_cases one : 1 ≤ d
    case neg => simpa [show ¬ (1 : Int) ≤ d by omega] using rest
    have nonzero : (112 * (d : Int)) ≠ 0 := by omega
    have quotient := Erlang.erlang.«div/2_nonneg» (m : Int) (112 * d) (by omega) nonzero
    have remainder := Erlang.erlang.«rem/2_nonneg» (m : Int) (112 * d) (by omega) nonzero
    simp only [quotient, remainder]
    by_cases many : d ≤ 32
    case neg => simpa [show (1 : Int) ≤ d by omega, show ¬ (d : Int) ≤ 32 by omega] using rest
    by_cases some : 112 ≤ m
    case neg =>
      simpa [show (1 : Int) ≤ d by omega, show (d : Int) ≤ 32 by omega,
        show ¬ (112 : Int) ≤ m by omega] using rest
    by_cases most : m ≤ 3758096384
    case neg =>
      simpa [show (1 : Int) ≤ d by omega, show (d : Int) ≤ 32 by omega,
        show (112 : Int) ≤ m by omega, show ¬ (m : Int) ≤ 3758096384 by omega] using rest
    by_cases rows : (m : Int) % (112 * d) = 0
    case neg =>
      simpa [show (1 : Int) ≤ d by omega, show (d : Int) ≤ 32 by omega,
        show (112 : Int) ≤ m by omega, show (m : Int) ≤ 3758096384 by omega, rows] using rest
    obtain ⟨a, length⟩ := CountMinProof.rows_split rows
    obtain ⟨_, across, _⟩ := CountMinProof.split_rows one length
    have shape : CountMinProof.Size a d := ⟨⟨by omega, by omega⟩, one, many⟩
    obtain ⟨w, good, same⟩ := BlocksProof.bits_are_blocks (a * d) b5 (by omega)
    have read := CountMinProof.from_bytes_returns shape good
    rw [← same] at read
    obtain ⟨found, summed, _⟩ := checksum_returns (CountMinProof.tag d) (ofBits b5)
    by_cases equal : found = sum
    case neg =>
      have equal' : ¬ (found : Int) = sum := by omega
      simpa [show (1 : Int) ≤ d by omega, show (d : Int) ≤ 32 by omega,
        show (112 : Int) ≤ m by omega, show (m : Int) ≤ 3758096384 by omega, rows, summed,
        equal', Term.isMember] using safe_error _
    subst equal
    refine .inr ⟨_, _, .count_min shape good, ?_⟩
    simp [show (1 : Int) ≤ d by omega, show (d : Int) ≤ 32 by omega,
      show (112 : Int) ≤ m by omega, show (m : Int) ≤ 3758096384 by omega, rows, across,
      summed, read]
  clauses
  · -- A MinHash sketch.
    intro next rest
    start rest
    constant rest
    apply safe_extract rest
    intro sum b5
    split
    case h_2 => exact rest
    rename_i whole
    have aligned : b5.length % 8 = 0 := by simpa [matchTail, ofBits, pack_bitSize] using whole
    have bytes := BloomProof.bytes_size (bits := b5) (n := b5.length / 8) (by omega)
    generalize size : b5.length / 8 = m at bytes
    have quotient := Erlang.erlang.«div/2_nonneg» (m : Int) 112 (by omega) (by decide)
    have remainder := Erlang.erlang.«rem/2_nonneg» (m : Int) 112 (by omega) (by decide)
    simp only [bytes, BlocksProof.ok_bind, quotient, remainder]
    by_cases some : 112 ≤ m
    case neg => simpa [show ¬ (112 : Int) ≤ m by omega, no_is_not_yes] using rest
    by_cases most : m ≤ 458752
    case neg =>
      simpa [show (112 : Int) ≤ m by omega, show ¬ (m : Int) ≤ 458752 by omega,
        no_is_not_yes] using rest
    by_cases blocks : (m : Int) % 112 = 0
    case neg =>
      simpa [show (112 : Int) ≤ m by omega, show (m : Int) ≤ 458752 by omega, blocks,
        no_is_not_yes] using rest
    obtain ⟨a, rfl⟩ : ∃ a, m = 112 * a := ⟨m / 112, by omega⟩
    have across : ((112 * a : Nat) : Int) / 112 = a := by omega
    have shape : MinHashProof.Size a := ⟨by omega, by omega⟩
    obtain ⟨w, good, same⟩ := BlocksProof.bits_are_blocks a b5 (by omega)
    have read := MinHashProof.from_bytes_returns shape good
    rw [← same] at read
    obtain ⟨found, summed, _⟩ := checksum_returns MinHashProof.tag (ofBits b5)
    rw [across]
    by_cases equal : found = sum
    case neg =>
      have equal' : ¬ (found : Int) = sum := by omega
      simpa [-Int.natCast_mul, show (112 : Int) ≤ ((112 * a : Nat) : Int) by omega,
        show ((112 * a : Nat) : Int) ≤ 458752 by omega, blocks, summed, equal',
        Term.isMember] using safe_error _
    subst equal
    refine .inr ⟨_, _, .min_hash shape good, ?_⟩
    simp [-Int.natCast_mul, show (112 : Int) ≤ ((112 * a : Nat) : Int) by omega,
      show ((112 * a : Nat) : Int) ≤ 458752 by omega, blocks, summed, read]
  clauses
  · -- A Misra-Gries sketch.
    intro next rest
    content rest, (contentTag 5), MisraGriesProof.from_bytes_safe, Sketch.misra_gries
  clauses
  · -- A reservoir.
    intro next rest
    content rest, (contentTag 6), ReservoirProof.from_bytes_safe, Sketch.reservoir
  clauses
  · -- A KLL sketch.
    intro next rest
    content rest, (contentTag 7), KLLProof.from_bytes_safe, Sketch.kll
  clauses
  · -- An IBLT.
    intro next rest
    content rest, (contentTag 8), IBLTProof.from_bytes_safe, Sketch.iblt
  clauses
  · -- A binary fuse filter.
    intro next rest
    content rest, (contentTag 9), FuseProof.from_bytes_safe, Sketch.binary_fuse
  clauses
  · intro next rest
    constant rest
    apply safe_extract rest
    intro version bits
    split
    · by_cases one : (version : Int) = 1
      · simpa [one] using rest
      · simpa [one] using safe_error _
    · exact rest
  clauses
  · intro next rest
    apply safe_extract rest
    intro magic bits
    split
    · split
      · exact safe_error _
      · exact rest
    · exact rest
  exact safe_error _

end CodecProof
