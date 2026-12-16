module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Elixir.Probably.Codec
public import HLLLemmas
public meta import Lean.Elab.Tactic

@[expose] public section

namespace HLLProof
open Lynx Lynx.Term.Bitstring Elixir.Probably.HLL Elixir.Probably.Codec

theorem bin_bits (bytes : List UInt8) : bin bytes = ofBits (toBits ⟨bytes.toArray⟩ 0) :=
  (ofBits_toBits_aligned _).symm

/-- The bits of an encoded sketch, as big-endian fields followed by the registers. -/
def fields (n sum : Nat) (bytes : List UInt8) : List Bool :=
  integerBits 1347568204 32 false ++ (integerBits 1 8 false ++ (integerBits 1 8 false ++
    (integerBits 1 8 false ++ (integerBits n 8 false ++ (integerBits sum 32 false ++
      toBits ⟨bytes.toArray⟩ 0)))))

theorem checksum_returns (n : Nat) (bytes : List UInt8) :
    ∃ sum : Nat, «checksum/2» (.integer n) (bin bytes) = .ok (.integer sum) ∧ sum < 2 ^ 32 := by
  obtain ⟨sum, returns, bound⟩ := Erlang.erlang.phash2_range_bounded
    (.tuple #[.integer n, bin bytes]) (2 ^ 32) (by decide) (by decide)
  exact ⟨sum, returns, bound⟩

theorem field (value : Nat) (width : Nat) (tail : List Bool) (bound : value < 2 ^ width) :
    matchInteger (ofBits (integerBits value width false ++ tail)) (.integer width) 1
        Bool.false Bool.false = some (.integer value, ofBits tail) := by
  have := matchInteger_prefix (integerBits value width false) tail
  simpa [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt bound] using this

theorem segment (value : Int) (width : Nat) :
    integerSegment (.integer value) (.integer width) 1 Bool.false =
      .ok (ofBits (integerBits value width false)) := integerSegment_bits value width

theorem encode_returns {n sum : Nat} {bytes : List UInt8}
    (summed : «checksum/2» (.integer n) (bin bytes) = .ok (.integer sum)) :
    «encode/1» (sk (.integer n) (bin bytes)) = .ok (ofBits (fields n sum bytes)) := by
  have w8 := fun v : Int => segment v 8
  have w32 := fun v : Int => segment v 32
  simp only [Int.cast_ofNat_Int] at w8 w32
  unfold «encode/1»
  simp [Term.getMapKeys, summed, Except.bind]
  rw [bin_segment, bin_bits]
  simp only [w8, w32, append_bits]
  rfl

theorem decode_fields {n sum : Nat} {bytes : List UInt8} (good : Good n bytes)
    (bound : sum < 2 ^ 32)
    (summed : «checksum/2» (.integer n) (bin bytes) = .ok (.integer sum)) :
    «decode/1» (ofBits (fields n sum bytes)) =
      .ok (.tuple #[.atom "ok", sk (.integer n) (bin bytes)]) := by
  have small : n < 2 ^ 8 := Nat.lt_of_le_of_lt good.high (by decide)
  have f1 := fun tail => field 1347568204 32 tail (by decide)
  have f2 := fun tail => field 1 8 tail (by decide)
  have f3 := fun tail => field n 8 tail small
  have f4 := fun tail => field sum 32 tail bound
  simp only [Int.cast_ofNat_Int] at f1 f2 f3 f4
  have valid := valid_of_good good
  have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer ((2 ^ n : Nat) : Int)) := by
    rw [← good.length]; rfl
  have low := good.low
  have high := good.high
  unfold «decode/1» fields
  simp only [f1, f2, f3, f4, extract_some, ← bin_bits, matchTail_bin]
  simp [show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, size, bsl_one, summed, valid]

/-- What decoding may return: an error with a reason, or a valid sketch. -/
def Safe (result : Except Exception Term) : Prop :=
  (∃ reason, result = .ok (.tuple #[.atom "error", .atom reason])) ∨
    ∃ (n : Nat) (bytes : List UInt8), Good n bytes ∧
      result = .ok (.tuple #[.atom "ok", sk (.integer n) (bin bytes)])

theorem safe_error (reason : String) :
    Safe (.ok (.tuple #[.atom "error", .atom reason])) := .inl ⟨reason, rfl⟩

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

theorem valid_returns (n : Nat) (bytes : List UInt8) (low : 4 ≤ n) (high : n ≤ 16)
    (length : bytes.length = 2 ^ n) :
    (Good n bytes ∧ «valid?/1» (sk (.integer n) (bin bytes)) = .ok Term.true) ∨
      «valid?/1» (sk (.integer n) (bin bytes)) = .ok Term.false := by
  by_cases within : ∀ x ∈ bytes, x.toNat ≤ 59 - n
  · exact .inl ⟨⟨low, high, length, within⟩, valid_of_good ⟨low, high, length, within⟩⟩
  · right
    have ranks := ranks_within_returns bytes (59 - n)
    rw [ite_eq_right within, show ((59 - n : Nat) : Int) = 59 - n by omega] at ranks
    unfold «valid?/1»
    simp [Term.getMapKeys, Erlang.erlang.«byte_size/1», bsl_one, ByteArray.size, length, ranks,
      show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega]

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

theorem decode_safe (input : Term) : Safe («decode/1» input) := by
  unfold «decode/1»
  clauses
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
    obtain ⟨found, summed, _⟩ := checksum_returns n bytes
    by_cases same : found = sum
    case neg =>
      have same' : ¬ (found : Int) = sum := by omega
      simpa [show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, size, bsl_one, length,
        summed, same', Term.isMember] using safe_error _
    subst same
    rcases valid_returns n bytes low high length with ⟨good, valid⟩ | invalid
    · refine .inr ⟨n, bytes, good, ?_⟩
      simp [show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, size, bsl_one, length,
        summed, valid]
    · simpa [show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, size, bsl_one, length,
        summed, invalid, Term.isMember] using safe_error _

end HLLProof
