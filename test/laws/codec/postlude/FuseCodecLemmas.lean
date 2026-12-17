module

public import ContentLemmas
public import FuseShape

@[expose] public section

namespace FuseProof
open Lynx Lynx.Term.Bitstring Elixir.Probably.BinaryFuse
open BytesProof (bin bin_bits bits_bin)
open BlocksProof (Whole whole_segment whole_tail)
open CodecProof (field segment checksum_returns contentFields contentTag Reads)

/-! Binary fuse filters as bytes: four numbers, the table, and the hashes it misses. -/

theorem bytes_whole (bytes : List UInt8) : Whole (toBits ⟨bytes.toArray⟩ 0) := by
  unfold Whole; rw [toBits_length_aligned]; omega

theorem bytes_length (bytes : List UInt8) :
    (toBits ⟨bytes.toArray⟩ 0).length = bytes.length * 8 := by
  rw [toBits_length_aligned]; rfl

/-! The hashes at the end. -/

def restBits (rest : List Nat) : List Bool := rest.flatMap fun h : Nat => integerBits h 64 false

theorem rest_whole (rest : List Nat) : Whole (restBits rest) := by
  induction rest with
  | nil => rfl
  | cons h rest ih =>
    simp only [restBits, List.flatMap_cons, Whole, List.length_append, integerBits_length] at *
    omega

theorem write_returns (rest : List Nat) : ∀ bits : List Bool, Whole bits →
    «write/2» (numbers rest) (ofBits bits) = .ok (ofBits (bits ++ restBits rest)) := by
  have w64 := fun v : Int => segment v 64
  simp only [Int.cast_ofNat_Int] at w64
  induction rest with
  | nil => intro bits _; rw [«write/2».eq_def]; simp [numbers, restBits]
  | cons h rest ih =>
    intro bits whole
    have more := ih (bits ++ integerBits h 64 false) (by
      simp only [Whole, List.length_append, integerBits_length] at *; omega)
    rw [show numbers (h :: rest) = .cons (.integer h) (numbers rest) from rfl, «write/2».eq_def]
    simp only [whole_segment whole, w64, Except.bind, append_bits, ok_bind, more]
    simp [restBits]

theorem numbers_not_error (hs : List Nat) : numbers hs ≠ .atom "error" := by
  cases hs <;> exact nofun

theorem read_returns (rest : List Nat) : (∀ h ∈ rest, h < 2 ^ 58) →
    «read/1» (ofBits (restBits rest)) = .ok (numbers rest) := by
  induction rest with
  | nil =>
    intro _
    have nothing : matchInteger (ofBits []) (.integer 64) 1 Bool.false Bool.false = none := by
      simp [matchInteger, ofBits]
      decide
    rw [show restBits [] = [] from rfl, «read/1».eq_def]
    simp only [nothing, extract_none, matchEnd_bits]
    rfl
  | cons h rest ih =>
    intro small
    have more := ih fun k mem => small k (List.mem_cons_of_mem _ mem)
    have f := fun tail => field h 64 tail (by have := small h List.mem_cons_self; omega)
    simp only [Int.cast_ofNat_Int] at f
    rw [show restBits (h :: rest) = integerBits h 64 false ++ restBits rest by simp [restBits],
      «read/1».eq_def]
    simp only [f, extract_some, whole_tail (rest_whole rest), more, ok_bind]
    split
    · rename_i same; exact absurd same (numbers_not_error _)
    · rfl

theorem read_safe (n : Nat) : ∀ bits : List Bool, bits.length ≤ n →
    «read/1» (ofBits bits) = .ok (.atom "error") ∨
      ∃ hs : List Nat, «read/1» (ofBits bits) = .ok (numbers hs) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro bits short
    rw [«read/1».eq_def]
    have last : ∀ t, (match matchEnd t with
        | Bool.true => pure Term.nil
        | _ => pure (.atom "error") : Except Exception Term) = .ok (.atom "error") ∨
        ∃ hs : List Nat, (match matchEnd t with
          | Bool.true => pure Term.nil
          | _ => pure (.atom "error") : Except Exception Term) = .ok (numbers hs) := by
      intro t
      split
      · exact .inr ⟨[], rfl⟩
      · exact .inl rfl
    rcases CodecProof.match_front bits 64 with none | ⟨value, left, _, length, same⟩
    · simp only [Int.cast_ofNat_Int] at none
      simp only [none, extract_none]
      exact last _
    · simp only [Int.cast_ofNat_Int] at same
      simp only [same, extract_some]
      split
      case h_2 => exact last _
      rcases ih left.length (by omega) left (Nat.le_refl _) with failed | ⟨hs, read⟩
      · simp only [failed, ok_bind]; exact .inl rfl
      · simp only [read, ok_bind]
        split
        · exact .inl rfl
        · exact .inr ⟨value :: hs, rfl⟩

/-! Whole filters. -/

def headerBits (bits seed wide segments : Nat) : List Bool :=
  integerBits bits 8 false ++ (integerBits seed 8 false ++ (integerBits wide 8 false ++
    integerBits segments 32 false))

def filterBits (bits seed wide segments : Nat) (table : List UInt8) (rest : List Nat) : List Bool :=
  headerBits bits seed wide segments ++ (toBits ⟨table.toArray⟩ 0 ++ restBits rest)

theorem filter_whole (bits seed wide segments : Nat) (table : List UInt8) (rest : List Nat) :
    Whole (filterBits bits seed wide segments table rest) := by
  have first := bytes_length table
  have second := rest_whole rest
  simp only [filterBits, headerBits, Whole, List.length_append, integerBits_length, first] at *
  omega

theorem to_bytes_returns (bits seed wide segments : Nat) (table : List UInt8) (rest : List Nat) :
    «to_bytes/1» (filter bits seed wide segments table rest) =
      .ok (ofBits (filterBits bits seed wide segments table rest)) := by
  have w8 := fun v : Int => segment v 8
  have w32 := fun v : Int => segment v 32
  simp only [Int.cast_ofNat_Int] at w8 w32
  have written := write_returns rest
    (headerBits bits seed wide segments ++ toBits ⟨table.toArray⟩ 0) (by
      have := bytes_length table
      simp only [headerBits, Whole, List.length_append, integerBits_length, this] at *
      omega)
  have whole : binarySegment (bin table) (.atom "all") 8 =
      .ok (ofBits (toBits ⟨table.toArray⟩ 0)) := by
    rw [bin_bits]; exact whole_segment (bytes_whole table)
  unfold «to_bytes/1»
  simp only [Term.getMapKeys]
  simp [w8, w32, whole, Except.bind, append_bits]
  simpa [filterBits, headerBits, List.append_assoc] using written

theorem checked_returns (bits seed wide segments : Nat) (table : List UInt8) (rest : List Nat) :
    (Good bits seed wide segments table rest ∧
      «checked/1» (filter bits seed wide segments table rest) =
        .ok (.tuple #[.atom "ok", filter bits seed wide segments table rest])) ∨
    (¬ Good bits seed wide segments table rest ∧
      «checked/1» (filter bits seed wide segments table rest) = .ok (.atom "error")) := by
  unfold «checked/1»
  rcases valid_returns bits seed wide segments table rest with ⟨good, valid⟩ | ⟨bad, valid⟩
  · exact .inl ⟨good, by rw [valid, ok_bind]; simp [Term.true, Term.isMember]⟩
  · exact .inr ⟨bad, by rw [valid, ok_bind]; simp [Term.false, Term.isMember]⟩

theorem part_returns (bytes : List UInt8) (start length : Nat)
    (inside : start + length ≤ bytes.length) :
    Erlang.erlang.«binary_part/3» (bin bytes) (.integer start) (.integer length) =
      .ok (bin ((bytes.drop start).take length)) := by
  have size : (ByteArray.mk bytes.toArray).size = bytes.length := rfl
  have low : ¬ (length : Int) < 0 := by omega
  have high : (start : Int) + length ≤ bytes.length := by omega
  have stop : ((start : Int) + length).toNat = start + length := by omega
  have same : (ByteArray.mk bytes.toArray).extract start (start + length) =
      ByteArray.mk ((bytes.drop start).take length).toArray := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    simp [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  simp only [Erlang.erlang.«binary_part/3», low, ite_false, size, stop, Int.toNat_natCast]
  rw [ite_eq_left ⟨by omega, by omega, high⟩]
  simp only [same]

/-- What a table of these sizes takes. -/
def space (bits wide segments : Nat) : Nat := bits / 8 * cells wide segments

/-- What `from_bytes/1` makes of four numbers and what follows them. -/
theorem from_bytes_gives (b s w g : Nat) (smallB : b < 2 ^ 8) (smallS : s < 2 ^ 8)
    (smallW : w < 2 ^ 8) (smallG : g < 2 ^ 32) (bytes : List UInt8) :
    «from_bytes/1» (ofBits (headerBits b s w g ++ toBits ⟨bytes.toArray⟩ 0)) =
        .ok (.atom "error") ∧
          ¬ ((b = 8 ∨ b = 16) ∧ w ≤ 16 ∧ g ≤ 65536 ∧ space b w g ≤ bytes.length) ∨
      ((b = 8 ∨ b = 16) ∧
        «from_bytes/1» (ofBits (headerBits b s w g ++ toBits ⟨bytes.toArray⟩ 0)) = (do
          let rest ← «read/1» (bin (bytes.drop (space b w g)))
          match rest with
          | .atom "error" => pure (.atom "error")
          | rest => «checked/1» (struct (.integer b) (.integer s) (.integer w) (.integer g)
              (bin (bytes.take (space b w g))) rest))) := by
  have f1 := fun tail => field b 8 tail smallB
  have f2 := fun tail => field s 8 tail smallS
  have f3 := fun tail => field w 8 tail smallW
  have f4 := fun tail => field g 32 tail smallG
  simp only [Int.cast_ofNat_Int] at f1 f2 f3 f4
  have no : Erlang.erlang.«=:=/2» (.atom "false") (.atom "true") = .ok (.atom "false") := by
    simp [Erlang.erlang.«=:=/2»]
  have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
  have eighth : Erlang.erlang.«div/2» (.integer b) (.integer 8) = .ok (.integer (b / 8 : Nat)) := by
    rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by omega)]; simp
  have two : (g : Int) + 2 = ((g + 2 : Nat) : Int) := by omega
  have product : ((b / 8 : Nat) : Int) * (((g + 2) * 2 ^ w : Nat) : Int) = (space b w g : Nat) := by
    unfold space cells; rw [Int.natCast_mul (b / 8)]
  unfold «from_bytes/1» headerBits
  simp only [List.append_assoc, f1, f2, f3, f4, extract_some, whole_tail (bytes_whole bytes)]
  simp only [← bin_bits, size, eighth, ok_bind, Erlang.erlang.«+/2_integers», two, bsl_returns,
    Erlang.erlang.«*/2_integers», product]
  by_cases either : b = 8 ∨ b = 16
  case neg =>
    have b1 : ¬ (b : Int) = 8 := by omega
    have b2 : ¬ (b : Int) = 16 := by omega
    exact .inl ⟨by simp [Term.isMember, b1, b2, no], fun all => either all.1⟩
  have member : Term.isMember (.integer b) [.integer 8, .integer 16] = .atom "true" := by
    rcases either with rfl | rfl <;> simp [Term.isMember]
  by_cases wide : w ≤ 16
  case neg =>
    exact .inl ⟨by simp [member, show ¬ (w : Int) ≤ 16 by omega, no], fun all => wide all.2.1⟩
  have wide' : (w : Int) ≤ 16 := by omega
  by_cases most : g ≤ 65536
  case neg =>
    exact .inl ⟨by simp [member, wide', show ¬ (g : Int) ≤ 65536 by omega, no],
      fun all => most all.2.2.1⟩
  have most' : (g : Int) ≤ 65536 := by omega
  by_cases fits : space b w g ≤ bytes.length
  case neg =>
    exact .inl ⟨by simp [member, wide', most', Int.ofNat_le, fits, no], fun all => fits all.2.2.2⟩
  refine .inr ⟨either, ?_⟩
  have left : (bytes.length : Int) - space b w g = ((bytes.length - space b w g : Nat) : Int) := by
    omega
  have back := part_returns bytes (space b w g) (bytes.length - space b w g) (by omega)
  have front := part_returns bytes 0 (space b w g) (by omega)
  rw [List.take_of_length_le (by rw [List.length_drop]; omega)] at back
  rw [List.drop_zero] at front
  simp only [Int.natCast_zero] at front
  simp only [member, wide', most', Int.ofNat_le, fits, Erlang.erlang.«=</2_integers»,
    Erlang.erlang.«>=/2_integers», Except.andAlso_true, ite_true, ok_bind, left, back, front,
    Erlang.erlang.«-/2_integers»]
  have yes : Erlang.erlang.«=:=/2» (.atom "true") (.atom "true") = .ok (.atom "true") :=
    Erlang.erlang.«=:=/2_self» _
  simp only [Term.true, Except.andAlso_true, ok_bind, yes, pure, Except.pure]
  rfl

theorem space_eight {bits wide segments : Nat} (either : bits = 8 ∨ bits = 16) :
    8 * space bits wide segments = bits * cells wide segments := by
  unfold space
  rcases either with rfl | rfl <;> omega

theorem from_bytes_returns {bits seed wide segments : Nat} {table : List UInt8} {rest : List Nat}
    (good : Good bits seed wide segments table rest) :
    «from_bytes/1» (ofBits (filterBits bits seed wide segments table rest)) =
      .ok (.tuple #[.atom "ok", filter bits seed wide segments table rest]) := by
  obtain ⟨more, same, _⟩ := bits_bin (rest_whole rest)
  have length : table.length = space bits wide segments := by
    have := good.size
    have := space_eight (wide := wide) (segments := segments) good.either
    omega
  have joined : toBits ⟨table.toArray⟩ 0 ++ restBits rest = toBits ⟨(table ++ more).toArray⟩ 0 := by
    have bits_of : ∀ a b : List Bool, ofBits a = ofBits b → a = b := fun a b equal => by
      rw [← ofBits_toBits a, ← ofBits_toBits b, equal]
    apply bits_of
    have := append_bytes table more
    rw [show (Term.bitstring ⟨table.toArray⟩ 0 _ : Term) = bin table from rfl,
      show (Term.bitstring ⟨more.toArray⟩ 0 _ : Term) = bin more from rfl, ← same, bin_bits,
      append_bits] at this
    rw [← bin_bits]
    exact Except.ok.inj this
  have read := read_returns rest good.small
  rw [same] at read
  have either := good.either
  have early := good.early
  have shape := good.shape
  rcases from_bytes_gives bits seed wide segments (by omega) (by omega)
    (by have := shape.high; omega) (by have := shape.most; omega) (table ++ more) with
    ⟨_, bad⟩ | ⟨_, gives⟩
  · exact absurd ⟨either, shape.high, shape.most, by rw [List.length_append]; omega⟩ bad
  · unfold filterBits
    rw [joined, gives, ← length, List.drop_left, List.take_left, read, ok_bind]
    split
    · rename_i wrong; exact absurd wrong (numbers_not_error _)
    · rcases checked_returns bits seed wide segments table rest with ⟨_, checked⟩ | ⟨bad, _⟩
      · exact checked
      · exact absurd good bad

/-- A valid filter. -/
def Is (t : Term) : Prop := ∃ (bits seed wide segments : Nat) (table : List UInt8)
  (rest : List Nat), Good bits seed wide segments table rest ∧
    t = filter bits seed wide segments table rest

/-- Any bytes give a valid filter or an error. -/
theorem from_bytes_safe (bits : List Bool) : Reads Is («from_bytes/1» (ofBits bits)) := by
  by_cases header : ∃ (b s w g : Nat) (tail : List Bool), b < 2 ^ 8 ∧ s < 2 ^ 8 ∧ w < 2 ^ 8 ∧
      g < 2 ^ 32 ∧ matchTail (ofBits tail) (.atom "all") 8 = Bool.true ∧
      «from_bytes/1» (ofBits bits) = «from_bytes/1» (ofBits (headerBits b s w g ++ tail))
  · obtain ⟨b, s, w, g, tail, smallB, smallS, smallW, smallG, whole, same⟩ := header
    have whole' : tail.length % 8 = 0 := by simpa [matchTail, ofBits, pack_bitSize] using whole
    obtain ⟨bytes, is, _⟩ := bits_bin whole'
    have is' : tail = toBits ⟨bytes.toArray⟩ 0 := by
      rw [← ofBits_toBits tail, is]
    rw [same, is']
    rcases from_bytes_gives b s w g smallB smallS smallW smallG bytes with ⟨failed, _⟩ | ⟨_, gives⟩
    · exact .inl failed
    · rw [gives, bin_bits]
      rcases read_safe _ (toBits ⟨(bytes.drop (space b w g)).toArray⟩ 0) (Nat.le_refl _) with
        failed | ⟨hs, read⟩
      · rw [failed]; exact .inl rfl
      · rw [read, ok_bind]
        split
        · exact .inl rfl
        · rcases checked_returns b s w g (bytes.take (space b w g)) hs with
            ⟨good, checked⟩ | ⟨_, checked⟩
          · exact .inr ⟨_, ⟨b, s, w, g, _, hs, good, rfl⟩, checked⟩
          · exact .inl checked
  · -- A number is missing, or something is left over.
    refine .inl ?_
    rcases CodecProof.match_front bits 8 with none | ⟨b, b1, smallB, _, m1⟩
    · simp only [Int.cast_ofNat_Int] at none
      unfold «from_bytes/1»; simp [none]
    rcases CodecProof.match_front b1 8 with none | ⟨s, b2, smallS, _, m2⟩
    · simp only [Int.cast_ofNat_Int] at none m1
      unfold «from_bytes/1»; simp [m1, none]
    rcases CodecProof.match_front b2 8 with none | ⟨w, b3, smallW, _, m3⟩
    · simp only [Int.cast_ofNat_Int] at none m1 m2
      unfold «from_bytes/1»; simp [m1, m2, none]
    rcases CodecProof.match_front b3 32 with none | ⟨g, b4, smallG, _, m4⟩
    · simp only [Int.cast_ofNat_Int] at none m1 m2 m3
      unfold «from_bytes/1»; simp [m1, m2, m3, none]
    simp only [Int.cast_ofNat_Int] at m1 m2 m3 m4
    by_cases whole : matchTail (ofBits b4) (.atom "all") 8 = Bool.true
    · refine absurd ⟨b, s, w, g, b4, smallB, smallS, smallW, smallG, whole, ?_⟩ header
      have f1 := fun tail => field b 8 tail smallB
      have f2 := fun tail => field s 8 tail smallS
      have f3 := fun tail => field w 8 tail smallW
      have f4 := fun tail => field g 32 tail smallG
      simp only [Int.cast_ofNat_Int] at f1 f2 f3 f4
      unfold «from_bytes/1» headerBits
      simp only [List.append_assoc, f1, f2, f3, f4, m1, m2, m3, m4, extract_some]
    · unfold «from_bytes/1»; simp [m1, m2, m3, m4, whole]

theorem round_trip {bits seed wide segments : Nat} {table : List UInt8} {rest : List Nat}
    (good : Good bits seed wide segments table rest) : ∃ encoded : Term,
      Elixir.Probably.Codec.«encode/1» (filter bits seed wide segments table rest) = .ok encoded ∧
      Elixir.Probably.Codec.«decode/1» encoded =
        .ok (.tuple #[.atom "ok", filter bits seed wide segments table rest]) ∧
      encoded ≠ .atom "nil" := by
  have written := to_bytes_returns bits seed wide segments table rest
  have read := from_bytes_returns good
  obtain ⟨sum, summed, bound⟩ :=
    checksum_returns (contentTag 9) (ofBits (filterBits bits seed wide segments table rest))
  have whole := filter_whole bits seed wide segments table rest
  generalize filterBits bits seed wide segments table rest = content at *
  refine ⟨ofBits (contentFields 9 1 sum content), ?_, ?_, CodecProof.bits_some _⟩
  · encodes written, summed, whole
  · decodes bound, summed, whole, read

end FuseProof
