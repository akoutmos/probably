module

public import HLLCodecLemmas
public import BloomCodecLemmas
public import CountMinCodecLemmas
public import MinHashCodecLemmas
public import MisraGriesCodecLemmas
public meta import Lean.Elab.Tactic

@[expose] public section

namespace CodecProof
open Lynx Lynx.Term.Bitstring Elixir.Probably.Codec
open HLLProof (sk bin bsl_one valid_returns)
open BlocksProof (Bits blockBits)
open BloomProof (filter Size)

/-- What decoding may return: an error with a reason, or a valid sketch. -/
def Safe (result : Except Exception Term) : Prop :=
  (∃ reason, result = .ok (.tuple #[.atom "error", .atom reason])) ∨
    (∃ (n : Nat) (bytes : List UInt8), HLLProof.Good n bytes ∧
      result = .ok (.tuple #[.atom "ok", sk (.integer n) (bin bytes)])) ∨
    (∃ (n k : Nat) (w : Bits), Size n k ∧ BlocksProof.Good w ∧
      result = .ok (.tuple #[.atom "ok", filter n k w])) ∨
    (∃ (a d : Nat) (w : Bits), CountMinProof.Size a d ∧ BlocksProof.Good w ∧
      result = .ok (.tuple #[.atom "ok", CountMinProof.sketch a d w])) ∨
    (∃ (a : Nat) (w : Bits), MinHashProof.Size a ∧ BlocksProof.Good w ∧
      result = .ok (.tuple #[.atom "ok", MinHashProof.sketch a w])) ∨
    ∃ (size : Nat) (es : EntriesProof.Entries) (total error : Nat),
      MisraGriesProof.Good size es total error ∧ result =
        .ok (.tuple #[.atom "ok", MisraGriesProof.sketch size (EntriesProof.enc es) total error])

theorem safe_error (reason : String) :
    Safe (.ok (.tuple #[.atom "error", .atom reason])) := .inl ⟨reason, rfl⟩

/-- Clauses tried in order are safe when the later ones are, and the first is
whenever what it falls through to is. -/
theorem safe_clauses (first : (Unit → Except Exception Term) → Except Exception Term)
    (others : Unit → Except Exception Term) (rest : Safe (others ()))
    (safe : ∀ next : Unit → Except Exception Term, Safe (next ()) → Safe (first next)) :
    Safe (first others) := safe others rest

/-- Apply `safe_clauses` to the two arguments of the translated clauses, which
unification alone would not tell apart. -/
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

theorem no_is_not_yes : Erlang.erlang.«=:=/2» (.atom "false") (.atom "true") =
    .ok (.atom "false") := by
  simp [Erlang.erlang.«=:=/2»]

theorem decode_safe (input : Term) : Safe («decode/1» input) := by
  unfold «decode/1»
  clauses
  · clauses
    · clauses
      · clauses
        · clauses
          · clauses
            · clauses
              · exact safe_error _
              · intro next rest
                apply safe_extract rest
                intro magic bits
                split
                · split
                  · exact safe_error _
                  · exact rest
                · exact rest
            · intro next rest
              apply safe_extract rest
              intro magic bits
              split
              · apply safe_extract rest
                intro version bits
                split
                · by_cases one : (version : Int) = 1
                  · simpa [one] using rest
                  · simpa [one] using safe_error _
                · exact rest
              · exact rest
          · -- A Misra-Gries sketch.
            intro next rest
            apply safe_extract rest
            intro magic b0
            split
            case h_2 => exact rest
            apply safe_extract rest
            intro version b1
            split
            case h_2 => exact rest
            apply safe_extract rest
            intro kind b2
            split
            case h_2 => exact rest
            apply safe_extract rest
            intro hash b3
            split
            case h_2 => exact rest
            apply safe_extract rest
            intro none b4
            split
            case h_2 => exact rest
            apply safe_extract rest
            intro sum b5
            split
            case h_2 => exact rest
            obtain ⟨found, summed, _⟩ := checksum_returns MisraGriesProof.tag (ofBits b5)
            have compare : ((found : Int) = sum) = (found = sum) := by apply propext; omega
            by_cases equal : found = sum
            case neg => simpa [summed, compare, equal] using safe_error _
            rcases MisraGriesProof.from_bytes_safe b5 with
              failed | ⟨size, es, total, error, good, read⟩
            · simpa [summed, compare, equal, failed, «sketch_or_corrupt/1»] using safe_error _
            · refine .inr (.inr (.inr (.inr (.inr ⟨size, es, total, error, good, ?_⟩))))
              simp [summed, equal, read, «sketch_or_corrupt/1»]
        · -- A MinHash sketch.
          intro next rest
          apply safe_extract rest
          intro magic b0
          split
          case h_2 => exact rest
          apply safe_extract rest
          intro version b1
          split
          case h_2 => exact rest
          apply safe_extract rest
          intro kind b2
          split
          case h_2 => exact rest
          apply safe_extract rest
          intro hash b3
          split
          case h_2 => exact rest
          apply safe_extract rest
          intro none b4
          split
          case h_2 => exact rest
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
          refine .inr (.inr (.inr (.inr (.inl ⟨a, w, shape, good, ?_⟩))))
          simp [-Int.natCast_mul, show (112 : Int) ≤ ((112 * a : Nat) : Int) by omega,
            show ((112 * a : Nat) : Int) ≤ 458752 by omega, blocks, summed, read]
      · -- A Count-Min sketch.
        intro next rest
        apply safe_extract rest
        intro magic b0
        split
        case h_2 => exact rest
        apply safe_extract rest
        intro version b1
        split
        case h_2 => exact rest
        apply safe_extract rest
        intro kind b2
        split
        case h_2 => exact rest
        apply safe_extract rest
        intro hash b3
        split
        case h_2 => exact rest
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
        refine .inr (.inr (.inr (.inl ⟨a, d, w, shape, good, ?_⟩)))
        simp [show (1 : Int) ≤ d by omega, show (d : Int) ≤ 32 by omega,
          show (112 : Int) ≤ m by omega, show (m : Int) ≤ 3758096384 by omega, rows, across,
          summed, read]
    · -- A Bloom filter.
      intro next rest
      apply safe_extract rest
      intro magic b0
      split
      case h_2 => exact rest
      apply safe_extract rest
      intro version b1
      split
      case h_2 => exact rest
      apply safe_extract rest
      intro kind b2
      split
      case h_2 => exact rest
      apply safe_extract rest
      intro hash b3
      split
      case h_2 => exact rest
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
      refine .inr (.inr (.inl ⟨m / 112, k, w, shape, good, ?_⟩))
      simp [show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega,
        show (112 : Int) ≤ m by omega, show (m : Int) ≤ 3758096384 by omega, blocks, summed, read,
        -Int.natCast_ediv]
  · intro next rest
    apply safe_extract rest
    intro magic b0
    split
    case h_2 => exact rest
    apply safe_extract rest
    intro version b1
    split
    case h_2 => exact rest
    apply safe_extract rest
    intro kind b2
    split
    case h_2 => exact rest
    apply safe_extract rest
    intro hash b3
    split
    case h_2 => exact rest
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
    · refine .inr (.inl ⟨n, bytes, good, ?_⟩)
      simp [show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, size, bsl_one, length,
        summed, valid]
    · simpa [show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, size, bsl_one, length,
        summed, invalid, Term.isMember] using safe_error _

end CodecProof
