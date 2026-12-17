module

public import MisraGriesBytes

@[expose] public section

namespace MisraGriesProof
open Lynx Lynx.Term.Bitstring EntriesProof Elixir.Probably.MisraGries
open BlocksProof (Whole whole_segment whole_tail)
open CodecProof (field segment checksum_returns)

/-! Whole sketches as bytes. -/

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
  have := content_whole counters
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
  have written := write_returns fs _ counters header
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
  have read := read_returns es [] good.counters fun e mem => by
    have := sum_member mem; have := good.share; omega
  rw [List.append_nil, putAll_new _ [] (by simpa using good.distinct.perm perm), List.nil_append]
    at read
  have valid := valid_of_good (good.perm perm)
  refine ⟨es.reverse, perm, ?_⟩
  unfold «from_bytes/1» sketchBits
  simp only [f1, f2, f3, extract_some, whole_tail (content_whole good.counters)]
  have read' : «read/2» (ofBits (contentBits es)) .nil = .ok (.map (enc es.reverse)) := read
  simp only [read', ok_bind, pure, Except.pure, «checked/1», valid]
  simp [Term.true, Term.isMember]

/-- Any bytes give a valid sketch or an error. -/
theorem from_bytes_safe (bits : List Bool) :
    «from_bytes/1» (ofBits bits) = .ok (.atom "error") ∨
      ∃ (size : Nat) (es : Entries) (total error : Nat), Good size es total error ∧
        «from_bytes/1» (ofBits bits) =
          .ok (.tuple #[.atom "ok", sketch size (enc es) total error]) := by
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
  have reads : Read («read/2» (ofBits b3) .nil) := read_safe b3.length b3 [] (Nat.le_refl _)
  rcases reads with failed | ⟨es, read⟩
  · exact .inl (by rw [failed]; rfl)
  · have distinct : Distinct (putAll [] es) := by
      have keep : ∀ (fs es : Entries), Distinct es → Distinct (putAll es fs) := by
        intro fs
        induction fs with
        | nil => intro es distinct; exact distinct
        | cons f fs ih => intro es distinct; exact ih _ (distinct_put distinct)
      exact keep es [] List.Pairwise.nil
    rcases valid_cases (size := size) (total := total) (error := error)
      (distinct_enc.mpr distinct) with ⟨fs, same, good, valid⟩ | ⟨_, invalid⟩
    · refine .inr ⟨size, fs, total, error, good, ?_⟩
      rw [← same]
      simp only [read, ok_bind, pure, Except.pure, «checked/1», valid]
      simp [Term.true, Term.isMember]
    · refine .inl ?_
      simp only [read, ok_bind, pure, Except.pure, «checked/1», invalid]
      simp [Term.false, Term.isMember]

/-! The format around them, which says that there is no hash. -/

def wholeBits (sum : Nat) (content : List Bool) : List Bool :=
  integerBits 1347568204 32 false ++ (integerBits 1 8 false ++ (integerBits 5 8 false ++
    (integerBits 0 8 false ++ (integerBits 0 8 false ++ (integerBits sum 32 false ++ content)))))

/-- What the checksum takes besides the content. -/
abbrev tag : Term := .tuple #[.integer 5, .integer 0]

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
  obtain ⟨sum, summed, bound⟩ := checksum_returns tag (ofBits (sketchBits size total error gs))
  have whole := sketch_whole (size := size) (total := total) (error := error) good'.counters
  generalize sketchBits size total error gs = content at *
  refine ⟨ofBits (wholeBits sum content), fs, perm'.trans perm, ?_, ?_, by simp [ofBits]⟩
  · have w8 := fun v : Int => segment v 8
    have w32 := fun v : Int => segment v 32
    simp only [Int.cast_ofNat_Int] at w8 w32
    unfold Elixir.Probably.Codec.«encode/1»
    simp only [Term.getMapKeys]
    simp [written, summed, Except.bind]
    rw [whole_segment whole]
    simp only [w8, w32, append_bits]
    rfl
  · have f1 := fun tail => field 1347568204 32 tail (by decide)
    have f2 := fun tail => field 1 8 tail (by decide)
    have f3 := fun tail => field 5 8 tail (by decide)
    have f4 := fun tail => field 0 8 tail (by decide)
    have f5 := fun tail => field sum 32 tail bound
    simp only [Int.cast_ofNat_Int] at f1 f2 f3 f4 f5
    have f4' : ∀ tail, matchInteger (ofBits (integerBits 0 8 false ++ tail)) (.integer 8) 1
        Bool.false Bool.false = some (.integer 0, ofBits tail) := f4
    unfold Elixir.Probably.Codec.«decode/1» wholeBits
    simp only [f1, f2, f3, f4', f5, extract_some, whole_tail whole]
    simp [summed, read, Elixir.Probably.Codec.«sketch_or_corrupt/1»]

end MisraGriesProof
