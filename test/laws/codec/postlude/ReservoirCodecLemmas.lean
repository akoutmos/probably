module

public import KeptBytes
public import ContentLemmas
public import ReservoirShape
public import Lynx.Modules.Erlang.lists

@[expose] public section

namespace ReservoirProof
open Lynx Lynx.Term.Bitstring Elixir.Probably.Reservoir
open BlocksProof (Whole whole_segment whole_tail)
open CodecProof (field segment checksum_returns contentFields contentTag Reads)
open EntriesProof (Entries pairs)
open KeptProof (contentBits content_whole write_returns read_returns read_safe Read ok_bind)

/-! Reservoirs as bytes. -/

/-- Draws the other way around, as `Probably.Item` reads and writes them. -/
def turn (es : Draws) : Entries := es.map fun e => (e.2, e.1)

/-- The size, the total and the entries. -/
def sketchBits (size total : Nat) (es : Draws) : List Bool :=
  integerBits size 16 false ++ (integerBits total 64 false ++ contentBits (turn es))

theorem All.items {es : Draws} (all : All es) : KeptProof.Items (turn es) := by
  intro e mem
  obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
  exact (all d inside).item

theorem sketch_whole {size total : Nat} {es : Draws} (all : All es) :
    Whole (sketchBits size total es) := by
  have := content_whole all.items
  simp only [sketchBits, Whole, List.length_append, integerBits_length] at *
  omega

theorem numbered_returns (es : Draws) : «numbered/1» (enc es) = .ok (pairs (turn es)) := by
  induction es with
  | nil => rw [«numbered/1».eq_def]; rfl
  | cons e es ih =>
    rw [enc_cons, «numbered/1».eq_def]
    simp only [ih, ok_bind]
    rfl

theorem to_bytes_returns {size total : Nat} {es : Draws} (good : Good size total es) :
    «to_bytes/1» (sketch size total es) = .ok (ofBits (sketchBits size total es)) := by
  have w16 := fun v : Int => segment v 16
  have w64 := fun v : Int => segment v 64
  simp only [Int.cast_ofNat_Int] at w16 w64
  have header : Whole (integerBits size 16 false ++ integerBits total 64 false) := by
    simp [Whole]
  have written := write_returns (turn es) _ good.ranked.all.items header
  unfold «to_bytes/1»
  simp only [Term.getMapKeys]
  simp [numbered_returns, w16, w64, Except.bind, append_bits]
  simpa [sketchBits, List.append_assoc] using written

theorem drawn_returns (fs : Entries) : ∀ es : Draws,
    «drawn/2» (pairs fs) (enc es) = .ok (enc (fs.reverse.map (fun f => (f.2, f.1)) ++ es)) := by
  induction fs with
  | nil => intro es; rw [«drawn/2».eq_def]; rfl
  | cons f fs ih =>
    intro es
    rw [«drawn/2».eq_def]
    simp only [pairs, List.map_cons, Term.list] at ih ⊢
    have := ih ((f.2, f.1) :: es)
    rw [enc_cons] at this
    simp only [this]
    simp

theorem checked_returns (size total : Nat) (es : Draws) :
    (Good size total es ∧ «checked/3» (.integer size) (.integer total) (enc es) =
      .ok (.tuple #[.atom "ok", sketch size total es])) ∨
      (¬ Good size total es ∧ «checked/3» (.integer size) (.integer total) (enc es) =
        .ok (.atom "error")) := by
  unfold «checked/3»
  simp only [length_returns, ok_bind]
  rcases valid_returns size total es with ⟨good, valid⟩ | ⟨bad, valid⟩
  · exact .inl ⟨good, by simp only [pure, Except.pure, valid, ok_bind]; simp [Term.true, Term.isMember]⟩
  · exact .inr ⟨bad, by simp only [pure, Except.pure, valid, ok_bind]; simp [Term.false, Term.isMember]⟩

theorem turn_turn (es : Draws) : (turn es).map (fun f => (f.2, f.1)) = es := by
  simp [turn, Function.comp_def]

theorem from_bytes_returns {size total : Nat} {es : Draws} (good : Good size total es) :
    «from_bytes/1» (ofBits (sketchBits size total es)) =
      .ok (.tuple #[.atom "ok", sketch size total es]) := by
  have most := good.most
  have under := good.under
  have f1 := fun tail => field size 16 tail (by omega)
  have f2 := fun tail => field total 64 tail (by omega)
  simp only [Int.cast_ofNat_Int] at f1 f2
  have read := read_returns (turn es) [] good.ranked.all.items fun e mem => by
    obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
    have := (good.ranked.all d inside).small
    simp only; omega
  rw [List.append_nil] at read
  have read' : Elixir.Probably.Item.«read/2» (ofBits (contentBits (turn es))) .nil =
      .ok (pairs (turn es).reverse) := read
  have back := drawn_returns (turn es).reverse []
  rw [List.reverse_reverse, turn_turn, List.append_nil] at back
  have back' : «drawn/2» (pairs (turn es).reverse) .nil = .ok (enc es) := back
  unfold «from_bytes/1» sketchBits
  simp only [f1, f2, extract_some, whole_tail (content_whole good.ranked.all.items), read', ok_bind]
  split
  · rename_i same; exact absurd same (KeptProof.pairs_not_error _)
  rcases checked_returns size total es with ⟨_, checked⟩ | ⟨bad, _⟩
  · simp [back', checked]
  · exact absurd good bad

/-- A valid sketch. -/
def Is (t : Term) : Prop :=
  ∃ (size total : Nat) (es : Draws), Good size total es ∧ t = sketch size total es

/-- Any bytes give a valid sketch or an error. -/
theorem from_bytes_safe (bits : List Bool) : Reads Is («from_bytes/1» (ofBits bits)) := by
  have cases := fun (input : List Bool) (width : Int) =>
    CodecProof.match_natural (ofBits input) width
  unfold «from_bytes/1»
  rcases cases bits 16 with none | ⟨size, b1, found⟩
  · exact .inl (by simp [none])
  simp only [found, extract_some]
  rcases cases b1 64 with none | ⟨total, b2, found⟩
  · exact .inl (by simp [none])
  simp only [found, extract_some]
  by_cases whole : matchTail (ofBits b2) (.atom "all") 8 = Bool.true
  case neg => exact .inl (by simp [whole])
  simp only [whole]
  have reads : Read (Elixir.Probably.Item.«read/2» (ofBits b2) .nil) :=
    read_safe b2.length b2 [] (Nat.le_refl _)
  rcases reads with failed | ⟨fs, read⟩
  · exact .inl (by rw [failed]; rfl)
  · have back := drawn_returns fs []
    rw [List.append_nil] at back
    have back' : «drawn/2» (pairs fs) .nil = _ := back
    simp only [read, ok_bind]
    split
    · exact .inl rfl
    rcases checked_returns size total (fs.reverse.map fun f => (f.2, f.1)) with
      ⟨good, checked⟩ | ⟨_, checked⟩
    · exact .inr ⟨_, ⟨size, total, _, good, rfl⟩, by simp only [back', ok_bind, checked]⟩
    · exact .inl (by simp only [back', ok_bind, checked])

theorem round_trip {size total : Nat} {es : Draws} (good : Good size total es) :
    ∃ encoded : Term, Elixir.Probably.Codec.«encode/1» (sketch size total es) = .ok encoded ∧
      Elixir.Probably.Codec.«decode/1» encoded =
        .ok (.tuple #[.atom "ok", sketch size total es]) ∧ encoded ≠ .atom "nil" := by
  have written := to_bytes_returns good
  have read := from_bytes_returns good
  obtain ⟨sum, summed, bound⟩ :=
    checksum_returns (contentTag 6) (ofBits (sketchBits size total es))
  have whole := sketch_whole (size := size) (total := total) good.ranked.all
  generalize sketchBits size total es = content at *
  refine ⟨ofBits (contentFields 6 0 sum content), ?_, ?_, CodecProof.bits_some _⟩
  · encodes written, summed, whole
  · decodes bound, summed, whole, read

end ReservoirProof
