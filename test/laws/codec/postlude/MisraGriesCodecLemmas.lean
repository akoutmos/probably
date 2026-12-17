module

public import KeptBytes
public import ContentLemmas
public import MapLemmas

@[expose] public section

namespace MisraGriesProof
open Lynx Lynx.Term.Bitstring EntriesProof Elixir.Probably.MisraGries
open BlocksProof (Whole whole_segment whole_tail)
open CodecProof (field segment checksum_returns contentFields contentTag Reads)
open KeptProof (contentBits content_whole write_returns read_returns read_safe Read)

/-! Whole sketches as bytes. -/

theorem Counters.items {es : Entries} (counters : Counters es) : KeptProof.Items es :=
  fun e mem => (counters e mem).1

/-- The size, the total, the error and the entries. -/
def sketchBits (size total error : Nat) (es : Entries) : List Bool :=
  integerBits size 16 false ++ (integerBits total 64 false ++ (integerBits error 64 false ++
    contentBits es))

theorem sum_member {es : Entries} {e : Term × Nat} (mem : e ∈ es) : e.2 ≤ sum es := by
  induction es with
  | nil => cases mem
  | cons f es ih =>
    rw [sum, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · have := ih mem
      unfold sum at this; omega

theorem Good.error_small {size total error : Nat} {es : Entries}
    (good : Good size es total error) : error < 2 ^ 64 := by
  have := good.share
  have := good.under
  have : 1 * error ≤ (size + 1) * error := Nat.mul_le_mul_right _ (by omega)
  omega

theorem Good.perm {size total error : Nat} {es fs : Entries} (good : Good size es total error)
    (perm : fs.Perm es) : Good size fs total error :=
  ⟨good.some, good.most, good.distinct.perm perm, good.counters.perm perm,
    by rw [perm.length_eq]; exact good.few, by rw [sum_perm perm]; exact good.share, good.under⟩

theorem sketch_whole {size total error : Nat} {es : Entries} (counters : Counters es) :
    Whole (sketchBits size total error es) := by
  have := content_whole counters.items
  simp only [sketchBits, Whole, List.length_append, integerBits_length] at *
  omega

theorem to_bytes_returns {size total error : Nat} {es : Entries}
    (good : Good size es total error) : ∃ fs : Entries, fs.Perm es ∧
      «to_bytes/1» (sketch size (enc es) total error) =
        .ok (ofBits (sketchBits size total error fs)) := by
  have w16 := fun v : Int => segment v 16
  have w64 := fun v : Int => segment v 64
  simp only [Int.cast_ofNat_Int] at w16 w64
  obtain ⟨gs, perm, listed⟩ := to_list_returns good.distinct
  let pair : Term × Nat → Term := fun e => .tuple #[e.1, .integer e.2]
  let back : Term → Term × Nat := fun t =>
    match t with
    | .tuple ⟨[item, .integer n]⟩ => (item, n.toNat)
    | _ => (t, 0)
  have undo : ∀ e, back (pair e) = e := by intro e; simp [back, pair]
  have sorted := Term.sort_perm (gs.map pair)
  have same : Term.sort (gs.map pair) = ((Term.sort (gs.map pair)).map back).map pair := by
    rw [List.map_map]
    refine ((List.map_id _).symm.trans (List.map_congr_left fun t mem => ?_))
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp (sorted.mem_iff.mp mem)
    simp [undo]
  have perm' : ((Term.sort (gs.map pair)).map back).Perm gs := by
    have := sorted.map back
    rwa [List.map_map, show back ∘ pair = id from funext undo, List.map_id] at this
  generalize (Term.sort (gs.map pair)).map back = fs at *
  have counters := good.counters.perm (perm'.trans perm)
  refine ⟨fs, perm'.trans perm, ?_⟩
  have sort : Erlang.lists.«sort/1» (pairs gs) = .ok (pairs fs) := by
    have : Erlang.lists.«sort/1» (Term.list (gs.map pair)) = .ok (Term.list (fs.map pair)) := by
      simp [Erlang.lists.«sort/1», same]
    exact this
  have header : Whole (integerBits size 16 false ++ (integerBits total 64 false ++
      integerBits error 64 false)) := by simp [Whole]
  have written := write_returns fs _ counters.items header
  unfold «to_bytes/1»
  simp only [Term.getMapKeys]
  simp [listed, sort, w16, w64, Except.bind, append_bits]
  simpa [sketchBits, List.append_assoc] using written

/-- What reading back gives: the same counters, in some order. -/
theorem from_bytes_returns {size total error : Nat} {es : Entries}
    (good : Good size es total error) : ∃ fs : Entries, fs.Perm es ∧
      «from_bytes/1» (ofBits (sketchBits size total error es)) =
        .ok (.tuple #[.atom "ok", sketch size (enc fs) total error]) := by
  have most := good.most
  have under := good.under
  have f1 := fun tail => field size 16 tail (by omega)
  have f2 := fun tail => field total 64 tail (by omega)
  have f3 := fun tail => field error 64 tail good.error_small
  simp only [Int.cast_ofNat_Int] at f1 f2 f3
  have perm : es.reverse.Perm es := List.reverse_perm es
  have read := read_returns es [] good.counters.items fun e mem => by
    have := sum_member mem; have := good.share; omega
  have made := from_list_returns es.reverse
  rw [putAll_new _ [] (by simpa using good.distinct.perm perm), List.nil_append] at made
  rw [List.append_nil] at read
  have valid := valid_of_good (good.perm perm)
  refine ⟨es.reverse, perm, ?_⟩
  unfold «from_bytes/1» sketchBits
  simp only [f1, f2, f3, extract_some, whole_tail (content_whole good.counters.items)]
  have read' : Elixir.Probably.Item.«read/2» (ofBits (contentBits es)) .nil =
      .ok (pairs es.reverse) := read
  simp only [read', ok_bind]
  split
  · rename_i same; exact absurd same (KeptProof.pairs_not_error _)
  simp only [made, ok_bind, pure, Except.pure, «checked/1», valid]
  simp [Term.true, Term.isMember]

/-- A valid sketch. -/
def Is (t : Term) : Prop := ∃ (size : Nat) (es : Entries) (total error : Nat),
  Good size es total error ∧ t = sketch size (enc es) total error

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
  rcases cases b2 64 with none | ⟨error, b3, found⟩
  · exact .inl (by simp [none])
  simp only [found, extract_some]
  by_cases whole : matchTail (ofBits b3) (.atom "all") 8 = Bool.true
  case neg => exact .inl (by simp [whole])
  simp only [whole]
  have reads : Read (Elixir.Probably.Item.«read/2» (ofBits b3) .nil) :=
    read_safe b3.length b3 [] (Nat.le_refl _)
  rcases reads with failed | ⟨es, read⟩
  · exact .inl (by rw [failed]; rfl)
  · have distinct : Distinct (putAll [] es) := by
      have keep : ∀ (fs es : Entries), Distinct es → Distinct (putAll es fs) := by
        intro fs
        induction fs with
        | nil => intro es distinct; exact distinct
        | cons f fs ih => intro es distinct; exact ih _ (distinct_put distinct)
      exact keep es [] List.Pairwise.nil
    have made := from_list_returns es
    simp only [read, ok_bind]
    split
    · rename_i same; exact absurd same (KeptProof.pairs_not_error _)
    rcases valid_cases (size := size) (total := total) (error := error)
      (distinct_enc.mpr distinct) with ⟨fs, same, good, valid⟩ | ⟨_, invalid⟩
    · refine .inr ⟨_, ⟨size, fs, total, error, good, rfl⟩, ?_⟩
      rw [← same]
      simp only [made, ok_bind, pure, Except.pure, «checked/1», valid]
      simp [Term.true, Term.isMember]
    · refine .inl ?_
      simp only [made, ok_bind, pure, Except.pure, «checked/1», invalid]
      simp [Term.false, Term.isMember]

/-- Encoding and decoding gives the same counters, in some order. -/
theorem round_trip {size total error : Nat} {es : Entries} (good : Good size es total error) :
    ∃ (encoded : Term) (fs : Entries), fs.Perm es ∧
      Elixir.Probably.Codec.«encode/1» (sketch size (enc es) total error) = .ok encoded ∧
      Elixir.Probably.Codec.«decode/1» encoded =
        .ok (.tuple #[.atom "ok", sketch size (enc fs) total error]) ∧
      encoded ≠ .atom "nil" := by
  obtain ⟨gs, perm, written⟩ := to_bytes_returns good
  have good' := good.perm perm
  obtain ⟨fs, perm', read⟩ := from_bytes_returns good'
  obtain ⟨sum, summed, bound⟩ :=
    checksum_returns (contentTag 5) (ofBits (sketchBits size total error gs))
  have whole := sketch_whole (size := size) (total := total) (error := error) good'.counters
  generalize sketchBits size total error gs = content at *
  refine ⟨ofBits (contentFields 5 0 sum content), fs, perm'.trans perm, ?_, ?_,
    CodecProof.bits_some _⟩
  · encodes written, summed, whole
  · decodes bound, summed, whole, read

end MisraGriesProof
