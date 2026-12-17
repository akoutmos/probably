module

public import ContentLemmas
public import IBLTShape
public import SizeLemmas
public import Lynx.Modules.Erlang.lists

@[expose] public section

namespace IBLTProof
open Lynx Lynx.Term.Bitstring EntriesProof Elixir.Probably.IBLT
open BlocksProof (Whole whole_segment whole_tail)
open CodecProof (field segment checksum_returns contentFields contentTag Reads extract_safe safe_first)

/-! IBLTs as bytes: the cells that are in use, in order. -/

abbrev Cells := List (Nat × Cell)

/-- Cells as the entries of a map. -/
def raw (cs : Cells) : List (Term × Term) := cs.map fun e => (.integer (e.1 : Nat), term e.2)

theorem raw_of {size : Nat} {es : List (Term × Term)} (all : ∀ e ∈ es, Fits size e) :
    ∃ cs : Cells, es = raw cs ∧ ∀ e ∈ cs, e.1 < size ∧ e.2.Small := by
  induction es with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨p, c, rfl, inside, _, small⟩ := all e List.mem_cons_self
    obtain ⟨cs, rfl, fit⟩ := ih fun f mem => all f (List.mem_cons_of_mem _ mem)
    refine ⟨(p, c) :: cs, rfl, fun f mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨inside, small⟩
    · exact fit f mem

theorem pairs_cons (p : Nat) (c : Cell) (cs : Cells) : pairs (raw ((p, c) :: cs)) =
    .cons (.tuple #[.integer p, term c]) (pairs (raw cs)) := rfl

def sign (s : Int) : Nat := if s < 0 then 1 else 0

def cellBits (e : Nat × Cell) : List Bool :=
  integerBits e.1 32 false ++ (integerBits (e.2.count + half) 56 false ++
    (integerBits (e.2.check + half) 56 false ++ (integerBits (sign e.2.sum) 8 false ++
      (integerBits (size e.2.sum.natAbs) 16 false ++
        integerBits e.2.sum.natAbs (size e.2.sum.natAbs * 8) false))))

def cellsBits (cs : Cells) : List Bool := cs.flatMap cellBits

theorem cell_whole (e : Nat × Cell) : Whole (cellBits e) := by
  simp only [cellBits, Whole, List.length_append, integerBits_length]; omega

theorem cells_whole (cs : Cells) : Whole (cellsBits cs) := by
  induction cs with
  | nil => rfl
  | cons e cs ih =>
    have first := cell_whole e
    simp only [cellsBits, List.flatMap_cons, Whole, List.length_append] at *
    omega

theorem abs_returns (n : Int) : Erlang.erlang.«abs/1» (.integer n) =
    .ok (.integer (n.natAbs : Nat)) := by
  simp [Erlang.erlang.«abs/1»]

theorem write_returns (cs : Cells) : ∀ bits : List Bool, Whole bits →
    «write/2» (pairs (raw cs)) (ofBits bits) = .ok (ofBits (bits ++ cellsBits cs)) := by
  have w8 := fun v : Int => segment v 8
  have w16 := fun v : Int => segment v 16
  have w32 := fun v : Int => segment v 32
  have w56 := fun v : Int => segment v 56
  simp only [Int.cast_ofNat_Int] at w8 w16 w32 w56
  induction cs with
  | nil => intro bits _; rw [«write/2».eq_def]; simp [raw, pairs, cellsBits]
  | cons e cs ih =>
    intro bits whole
    obtain ⟨p, c⟩ := e
    have first := cell_whole (p, c)
    have more : Whole (bits ++ cellBits (p, c)) := by
      simp only [Whole, List.length_append] at *; omega
    have rest := ih _ more
    rw [pairs_cons, «write/2».eq_def]
    by_cases negative : c.sum < 0
    · have one : sign c.sum = 1 := by simp [sign, negative]
      simp only [cellBits, one, half] at rest
      have rest' := rest
      simp only [Int.cast_ofNat_Int] at rest'
      simp only [abs_returns, ok_bind, bytes_returns, Erlang.erlang.«</2_integers», negative,
        ite_true, Term.true, pure, Except.pure, Erlang.erlang.«+/2_integers», whole_segment whole,
        w8, w16, w32, w56, segment_bytes, Except.bind, append_bits, rest']
      simp [cellsBits, cellBits, one]
    · have none : sign c.sum = 0 := by simp [sign, negative]
      simp only [cellBits, none, half] at rest
      have rest' := rest
      simp only [Int.natCast_zero] at rest'
      simp only [abs_returns, ok_bind, bytes_returns, Erlang.erlang.«</2_integers», negative,
        ite_false, Term.false, pure, Except.pure, Erlang.erlang.«+/2_integers», whole_segment whole,
        w8, w16, w32, w56, segment_bytes, Except.bind, append_bits, rest']
      simp [cellsBits, cellBits, none]

/-! Reading. -/

/-- The sum of a cell fits in the bytes that its size says, and that size in 2 bytes. -/
theorem sum_small {c : Cell} (small : c.Small) : c.sum.natAbs < 2 ^ (size c.sum.natAbs * 8) ∧
    size c.sum.natAbs < 2 ^ 16 := by
  constructor
  · rw [pow_bytes]; exact size_under _
  · have bound : c.sum.natAbs ≤ 2 ^ 2111 := by
      obtain ⟨_, _, low, high⟩ := small
      unfold halfSum at low high
      generalize (2 ^ 2111 : Nat) = top at *
      omega
    have room : 2 ^ 2111 < 256 ^ 264 := by decide +kernel
    have := size_most 264 _ (Nat.lt_of_le_of_lt bound room)
    omega

theorem sum_back (s : Int) : (1 - 2 * (sign s : Int)) * s.natAbs = s := by
  unfold sign
  split <;> simp <;> omega

theorem read_cell {p : Nat} {c : Cell} (fits : p < 2 ^ 32) (small : c.Small) {tail : List Bool}
    (whole : Whole tail) (entries : Term) :
    «read/2» (ofBits (cellBits (p, c) ++ tail)) entries =
      «read/2» (ofBits tail) (.cons (.tuple #[.integer p, term c]) entries) := by
  obtain ⟨under, short⟩ := sum_small small
  obtain ⟨⟨l1, h1⟩, ⟨l2, h2⟩, _⟩ := small
  obtain ⟨a, countIs⟩ : ∃ a : Nat, c.count + half = a := ⟨(c.count + half).toNat, by omega⟩
  obtain ⟨b, checkIs⟩ : ∃ b : Nat, c.check + half = b := ⟨(c.check + half).toNat, by omega⟩
  have f1 := fun tail => field p 32 tail fits
  have f2 := fun tail => field a 56 tail (by simp only [half] at *; omega)
  have f3 := fun tail => field b 56 tail (by simp only [half] at *; omega)
  have f4 := fun tail => field (sign c.sum) 8 tail (by unfold sign; split <;> omega)
  have f5 := fun tail => field (size c.sum.natAbs) 16 tail short
  have f6 := fun tail => field c.sum.natAbs (size c.sum.natAbs * 8) tail under
  simp only [Int.cast_ofNat_Int] at f1 f2 f3 f4 f5
  have backA : (a : Int) - 36028797018963968 = c.count := by simp only [half] at countIs; omega
  have backB : (b : Int) - 36028797018963968 = c.check := by simp only [half] at checkIs; omega
  have few : (sign c.sum : Int) ≤ 1 := by unfold sign; split <;> omega
  rw [«read/2».eq_def]
  simp only [cellBits, countIs, checkIs, List.append_assoc, f1, f2, f3, f4, f5, extract_some,
    matchTail_bits, match_bytes, f6, whole_tail whole, Erlang.erlang.«=</2_integers», few, ite_true,
    Except.guard_ok, Term.true, Erlang.erlang.«-/2_integers», Erlang.erlang.«*/2_integers», ok_bind,
    backA, backB, sum_back]
  rfl

theorem read_returns (cs : Cells) : ∀ read : Cells, (∀ e ∈ cs, e.1 < 2 ^ 32 ∧ e.2.Small) →
    «read/2» (ofBits (cellsBits cs)) (pairs (raw read)) =
      .ok (pairs (raw (cs.reverse ++ read))) := by
  induction cs with
  | nil =>
    intro read _
    have nothing : matchInteger (ofBits []) (.integer 32) 1 Bool.false Bool.false =
        Option.none := by
      simp [matchInteger, ofBits]
      decide
    rw [show cellsBits [] = [] from rfl, «read/2».eq_def]
    simp only [nothing, extract_none]
    rfl
  | cons e cs ih =>
    intro read all
    obtain ⟨fits, small⟩ := all e List.mem_cons_self
    have rest := ih (e :: read) fun f mem => all f (List.mem_cons_of_mem _ mem)
    rw [show cellsBits (e :: cs) = cellBits e ++ cellsBits cs by simp [cellsBits],
      read_cell fits small (cells_whole cs)]
    rw [List.reverse_cons, List.append_assoc]
    exact rest

theorem pairs_not_error (es : List (Term × Term)) : pairs es ≠ .atom "error" := by
  cases es <;> exact nofun

/-- Building a map from entries that are all different. -/
theorem putAll_new (fs : List (Term × Term)) : ∀ es : List (Term × Term), Distinct (es ++ fs) →
    Term.mapPutAll es fs = es ++ fs := by
  induction fs with
  | nil => intro es _; simp [Term.mapPutAll]
  | cons f fs ih =>
    intro es distinct
    have fresh : Term.mapPut f.1 f.2 es = es ++ [f] := by
      have apart := (List.pairwise_append.mp distinct).2.2
      clear ih
      induction es with
      | nil => rfl
      | cons e es inner =>
        have other : ¬ Same f.1 e.1 := fun same =>
          apart e List.mem_cons_self f List.mem_cons_self same.symm
        rw [Term.mapPut_cons_other other, inner (List.pairwise_cons.mp distinct).2
          fun g mem => apart g (List.mem_cons_of_mem _ mem)]
        rfl
    show Term.mapPutAll (Term.mapPut f.1 f.2 es) fs = _
    rw [fresh, ih _ (by simpa using distinct)]; simp

theorem putAll_distinct (fs : List (Term × Term)) : ∀ es : List (Term × Term), Distinct es →
    Distinct (Term.mapPutAll es fs) := by
  induction fs with
  | nil => intro es distinct; exact distinct
  | cons f fs ih => intro es distinct; exact ih _ (distinct_put _ _ distinct)

theorem from_list_returns (es : List (Term × Term)) :
    Erlang.maps.«from_list/1» (pairs es) = .ok (.map (Term.mapPutAll [] es)) := by
  have listed := Term.pairList?_list es
  simp only [Erlang.maps.«from_list/1», pairs, listed]

/-! Whole tables. -/

def tableBits (width : Nat) (cs : Cells) : List Bool :=
  integerBits width 32 false ++ cellsBits cs

theorem table_whole (width : Nat) (cs : Cells) : Whole (tableBits width cs) := by
  have := cells_whole cs
  simp only [tableBits, Whole, List.length_append, integerBits_length] at *
  omega

theorem to_bytes_returns {width : Nat} {es : List (Term × Term)} {content : Content}
    (good : Good width es content) : ∃ cs : Cells, (raw cs).Perm es ∧
      (∀ e ∈ cs, e.1 < 4 * width ∧ e.2.Small) ∧
        «to_bytes/1» (table width es) = .ok (ofBits (tableBits width cs)) := by
  have w32 := fun v : Int => segment v 32
  simp only [Int.cast_ofNat_Int] at w32
  let pair : Term × Term → Term := fun e => .tuple #[e.1, e.2]
  let back : Term → Term × Term := fun t => match t with | .tuple ⟨[a, b]⟩ => (a, b) | _ => (t, t)
  have undo : ∀ e, back (pair e) = e := by intro e; simp [back, pair]
  have perm := enumerate_raw good.holds.distinct
  have listed : Erlang.maps.«to_list/1» (.map es) =
      .ok (Term.list ((Term.mapEntries es).map pair)) := rfl
  generalize Term.mapEntries es = fs at *
  have sorted := Term.sort_perm (fs.map pair)
  have same : Term.sort (fs.map pair) = ((Term.sort (fs.map pair)).map back).map pair := by
    rw [List.map_map]
    refine ((List.map_id _).symm.trans (List.map_congr_left fun t mem => ?_))
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp (sorted.mem_iff.mp mem)
    simp [undo]
  have perm' : ((Term.sort (fs.map pair)).map back).Perm fs := by
    have := sorted.map back
    rwa [List.map_map, show back ∘ pair = id from funext undo, List.map_id] at this
  have sort : Erlang.lists.«sort/1» (Term.list (fs.map pair)) =
      .ok (Term.list (Term.sort (fs.map pair))) := by simp [Erlang.lists.«sort/1»]
  rw [same] at sort
  generalize (Term.sort (fs.map pair)).map back = gs at *
  obtain ⟨cs, rfl, fit⟩ := raw_of fun e mem =>
    good.holds.typed e (perm.mem_iff.mp (perm'.mem_iff.mp mem))
  refine ⟨cs, perm'.trans perm, fit, ?_⟩
  have written := write_returns cs (integerBits width 32 false) (by simp [Whole])
  unfold «to_bytes/1»
  simp only [Term.getMapKeys]
  simp [listed, sort, w32]
  exact written

theorem checked_returns {width : Nat} {es : List (Term × Term)} (distinct : Distinct es) :
    ((∃ content, Good width es content) ∧ «checked/1» (table width es) =
      .ok (.tuple #[.atom "ok", table width es])) ∨
    ((¬ ∃ content, Good width es content) ∧ «checked/1» (table width es) =
      .ok (.atom "error")) := by
  unfold «checked/1»
  rcases table_valid (width := width) distinct with ⟨good, valid⟩ | ⟨bad, valid⟩
  · exact .inl ⟨good, by rw [valid, ok_bind]; simp [Term.true, Term.isMember]⟩
  · exact .inr ⟨bad, by rw [valid, ok_bind]; simp [Term.false, Term.isMember]⟩

/-- Reading back gives the same cells, in some order. -/
theorem from_bytes_returns {width : Nat} {cs : Cells} {content : Content}
    (good : Good width (raw cs) content) (fit : ∀ e ∈ cs, e.1 < 4 * width ∧ e.2.Small) :
    ∃ es, Good width es content ∧ «from_bytes/1» (ofBits (tableBits width cs)) =
      .ok (.tuple #[.atom "ok", table width es]) := by
  have most := good.most
  have f1 := fun tail => field width 32 tail (by omega)
  simp only [Int.cast_ofNat_Int] at f1
  have read := read_returns cs [] fun e mem => ⟨by have := (fit e mem).1; omega, (fit e mem).2⟩
  rw [List.append_nil] at read
  have perm : (raw cs.reverse).Perm (raw cs) := (List.reverse_perm cs).map _
  have good' : Good width (raw cs.reverse) content :=
    ⟨good.some, good.most, good.holds.perm perm⟩
  have made := from_list_returns (raw cs.reverse)
  rw [putAll_new _ [] (by simpa using good'.holds.distinct), List.nil_append] at made
  refine ⟨raw cs.reverse, good', ?_⟩
  have read' : «read/2» (ofBits (cellsBits cs)) .nil = .ok (pairs (raw cs.reverse)) := read
  unfold «from_bytes/1» tableBits
  simp only [f1, extract_some, whole_tail (cells_whole cs), read', ok_bind]
  split
  · rename_i same; exact absurd same (pairs_not_error _)
  simp only [made, ok_bind, pure, Except.pure]
  rcases checked_returns (width := width) good'.holds.distinct with ⟨_, checked⟩ | ⟨bad, _⟩
  · exact checked
  · exact absurd ⟨content, good'⟩ bad

/-- What reading may return: entries of any kind, or an error. -/
def ReadCells (result : Except Exception Term) : Prop :=
  result = .ok (.atom "error") ∨ ∃ es : List (Term × Term), result = .ok (pairs es)

theorem read_safe (n : Nat) : ∀ (bits : List Bool) (es : List (Term × Term)), bits.length ≤ n →
    ReadCells («read/2» (ofBits bits) (pairs es)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro bits es short
    rw [«read/2».eq_def]
    have last : ReadCells (match ofBits bits, pairs es with
        | .bitstring ⟨⟨[]⟩⟩ 0 _, cells => pure cells
        | _, _ => pure (.atom "error")) := by
      split
      · exact .inr ⟨es, rfl⟩
      · exact .inl rfl
    refine safe_first _ _ ReadCells last fun next rest => ?_
    refine extract_safe (width := 32) _ rest fun place b1 _ l1 => ?_
    refine extract_safe (width := 56) _ rest fun count b2 _ l2 => ?_
    refine extract_safe (width := 56) _ rest fun check b3 _ l3 => ?_
    refine extract_safe (width := 8) _ rest fun mark b4 _ l4 => ?_
    refine extract_safe (width := 16) _ rest fun size b5 _ l5 => ?_
    split
    case h_2 => exact rest
    simp only [match_bytes]
    refine extract_safe (width := size * 8) _ rest fun sum b6 _ l6 => ?_
    split
    case h_2 => exact rest
    by_cases few : (mark : Int) ≤ 1
    · simp only [Erlang.erlang.«=</2_integers», few, ite_true, Except.guard_ok, Term.true,
        Erlang.erlang.«-/2_integers», Erlang.erlang.«*/2_integers», ok_bind, pure, Except.pure]
      exact ih b6.length (by omega) b6 ((.integer place, .tuple #[.integer _, .integer _,
        .integer _]) :: es) (Nat.le_refl _)
    · simp only [Erlang.erlang.«=</2_integers», few, ite_false, Except.guard_ok, Term.false]
      exact rest

/-- A valid table. -/
def Is (t : Term) : Prop := ∃ (width : Nat) (es : List (Term × Term)) (content : Content),
  Good width es content ∧ t = table width es

/-- Any bytes give a valid table or an error. -/
theorem from_bytes_safe (bits : List Bool) : Reads Is («from_bytes/1» (ofBits bits)) := by
  unfold «from_bytes/1»
  rcases CodecProof.match_natural (ofBits bits) 32 with none | ⟨width, b1, found⟩
  · exact .inl (by simp [none])
  simp only [found, extract_some]
  by_cases whole : matchTail (ofBits b1) (.atom "all") 8 = Bool.true
  case neg => exact .inl (by simp [whole])
  simp only [whole]
  rcases read_safe b1.length b1 [] (Nat.le_refl _) with failed | ⟨es, read⟩
  · have failed' : «read/2» (ofBits b1) .nil = _ := failed
    exact .inl (by rw [failed']; rfl)
  · have read' : «read/2» (ofBits b1) .nil = _ := read
    simp only [read', ok_bind]
    split
    · exact .inl rfl
    simp only [from_list_returns, ok_bind, pure, Except.pure]
    rcases checked_returns (width := width) (putAll_distinct es [] List.Pairwise.nil) with
      ⟨⟨content, good⟩, checked⟩ | ⟨_, checked⟩
    · exact .inr ⟨_, ⟨width, _, content, good, rfl⟩, checked⟩
    · exact .inl checked

theorem round_trip {width : Nat} {es : List (Term × Term)} {content : Content}
    (good : Good width es content) : ∃ (encoded : Term) (fs : List (Term × Term)),
      Good width fs content ∧
      Elixir.Probably.Codec.«encode/1» (table width es) = .ok encoded ∧
      Elixir.Probably.Codec.«decode/1» encoded = .ok (.tuple #[.atom "ok", table width fs]) ∧
      encoded ≠ .atom "nil" := by
  obtain ⟨cs, perm, fit, written⟩ := to_bytes_returns good
  obtain ⟨fs, good', read⟩ := from_bytes_returns (cs := cs)
    ⟨good.some, good.most, good.holds.perm perm⟩ fit
  obtain ⟨sum, summed, bound⟩ := checksum_returns (contentTag 8) (ofBits (tableBits width cs))
  have whole := table_whole width cs
  generalize tableBits width cs = content' at *
  refine ⟨ofBits (contentFields 8 1 sum content'), fs, good', ?_, ?_, CodecProof.bits_some _⟩
  · encodes written, summed, whole
  · decodes bound, summed, whole, read

end IBLTProof
