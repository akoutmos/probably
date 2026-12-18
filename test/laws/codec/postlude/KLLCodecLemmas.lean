module

public import ContentLemmas
public import CapacityLemmas

@[expose] public section

namespace KLLProof
open Lynx Lynx.Term.Bitstring Elixir.Probably.KLL
open BlocksProof (Whole whole_segment whole_tail)
open CodecProof (field segment checksum_returns contentFields contentTag Reads)

/-! KLL sketches as bytes: lists of items, of which the first has the bounds. -/

/-- A float as an integer of 64 bits. -/
def floatCode (f : Term.FiniteFloat) : Nat :=
  (if f.negative then 2 ^ 63 else 0) + f.exponent.val * 2 ^ 52 + f.fraction.val

theorem floatCode_small (f : Term.FiniteFloat) : floatCode f < 2 ^ 64 := by
  have := f.exponent.isLt
  have := f.fraction.isLt
  unfold floatCode
  split <;> omega

theorem float_segment (f : Term.FiniteFloat) :
    floatSegment (.float f) 64 Bool.false = .ok (ofBits (integerBits (floatCode f) 64 false)) :=
  rfl

theorem floatCode_parts (f : Term.FiniteFloat) :
    floatCode f / 2 ^ 63 = (if f.negative then 1 else 0) ∧
      floatCode f / 2 ^ 52 % 2048 = f.exponent.val ∧ floatCode f % 2 ^ 52 = f.fraction.val := by
  have frac := f.fraction.isLt
  have exp := f.exponent.isLt
  unfold floatCode
  cases f.negative <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- The float with a code, if it is one. -/
def decoded (value : Nat) (finite : value / 2 ^ 52 % 2048 < 2047) : Term.FiniteFloat :=
  ⟨value / 2 ^ 63 != 0, ⟨value / 2 ^ 52 % 2048, finite⟩,
    ⟨value % 2 ^ 52, Nat.mod_lt _ (by decide)⟩⟩

theorem decoded_code (f : Term.FiniteFloat) (finite : floatCode f / 2 ^ 52 % 2048 < 2047) :
    decoded (floatCode f) finite = f := by
  obtain ⟨sign, exponent, fraction⟩ := floatCode_parts f
  unfold decoded
  generalize floatCode f = code at *
  obtain ⟨negative, e, r⟩ := f
  simp only at sign exponent fraction
  rw [Term.FiniteFloat.mk.injEq]
  refine ⟨?_, Fin.ext exponent, Fin.ext fraction⟩
  rw [sign]; cases negative <;> rfl

/-- What matching a float does, once its 64 bits are there. -/
theorem float_step {input : Term} {value : Nat} {rest : Term}
    (found : matchInteger input (.integer 64) 1 Bool.false Bool.false =
      some (.integer value, rest)) :
    matchFloat input 64 Bool.false =
      if finite : value / 2 ^ 52 % 2048 < 2047 then some (.float (decoded value finite), rest)
      else none := by
  unfold matchFloat
  rw [found]
  rfl

theorem float_field (f : Term.FiniteFloat) (tail : List Bool) :
    matchFloat (ofBits (integerBits (floatCode f) 64 false ++ tail)) 64 Bool.false =
      some (.float f, ofBits tail) := by
  have found := field (floatCode f) 64 tail (floatCode_small f)
  have finite : floatCode f / 2 ^ 52 % 2048 < 2047 := by
    rw [(floatCode_parts f).2.1]; exact f.exponent.isLt
  rw [float_step found, dite_eq_left finite, decoded_code]

/-- What is safe whatever a float is, and when there is none, is safe. -/
theorem float_safe (safe : Except Exception Term → Prop) {bits : List Bool}
    {body : Term → Term → Except Exception Term} {next : Unit → Except Exception Term}
    (rest : safe (next ()))
    (found : ∀ (f : Term.FiniteFloat) (left : List Bool), left.length + 64 = bits.length →
      safe (body (.float f) (ofBits left))) :
    safe (extract (matchFloat (ofBits bits) 64 Bool.false) body next) := by
  rcases CodecProof.match_front bits 64 with missing | ⟨value, left, _, length, same⟩
  · have missing : matchInteger (ofBits bits) (.integer 64) 1 Bool.false Bool.false = none :=
      missing
    have nothing : matchFloat (ofBits bits) 64 Bool.false = none := by
      unfold matchFloat; rw [missing]; rfl
    rw [nothing]; exact rest
  · by_cases finite : value / 2 ^ 52 % 2048 < 2047
    · rw [float_step same, dite_eq_left finite, extract_some]; exact found _ left length
    · rw [float_step same, dite_eq_right finite]; exact rest

/-! Writing. -/

def itemBits : Term → List Bool
  | .integer n => integerBits 0 8 false ++ integerBits (n + 9223372036854775808) 64 false
  | .float f => integerBits 1 8 false ++ integerBits (floatCode f) 64 false
  | _ => []

def listBits (l : List Term) : List Bool := integerBits l.length 32 false ++ l.flatMap itemBits

def listsBits (ls : Levels) : List Bool := ls.flatMap listBits

def AllItems (ls : Levels) : Prop := Within IsItem ls

theorem item_whole {x : Term} (is : IsItem x) : Whole (itemBits x) := by
  rcases is with ⟨f, rfl⟩ | ⟨n, rfl, _⟩ <;> simp [itemBits, Whole]

theorem items_whole {l : List Term} (all : ∀ x ∈ l, IsItem x) : Whole (l.flatMap itemBits) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have first := item_whole (all x List.mem_cons_self)
    have rest := ih fun y mem => all y (List.mem_cons_of_mem _ mem)
    simp only [List.flatMap_cons, Whole, List.length_append] at *
    omega

theorem list_whole {l : List Term} (all : ∀ x ∈ l, IsItem x) : Whole (listBits l) := by
  have := items_whole all
  simp only [listBits, Whole, List.length_append, integerBits_length] at *
  omega

theorem lists_whole {ls : Levels} (all : AllItems ls) : Whole (listsBits ls) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have first := list_whole (all l List.mem_cons_self)
    have rest := ih fun k mem => all k (List.mem_cons_of_mem _ mem)
    simp only [listsBits, List.flatMap_cons, Whole, List.length_append] at *
    omega

theorem write_items_returns (l : List Term) : ∀ bits : List Bool, (∀ x ∈ l, IsItem x) →
    Whole bits → «write_items/2» (Term.list l) (ofBits bits) =
      .ok (ofBits (bits ++ l.flatMap itemBits)) := by
  have w8 := fun v : Int => segment v 8
  have w64 := fun v : Int => segment v 64
  simp only [Int.cast_ofNat_Int] at w8 w64
  induction l with
  | nil => intro bits _ _; rw [«write_items/2».eq_def]; simp
  | cons x l ih =>
    intro bits all whole
    have is := all x List.mem_cons_self
    have first := item_whole is
    have more : Whole (bits ++ itemBits x) := by
      simp only [Whole, List.length_append] at *; omega
    have rest := ih _ (fun y mem => all y (List.mem_cons_of_mem _ mem)) more
    rw [show Term.list (x :: l) = .cons x (Term.list l) from rfl, «write_items/2».eq_def]
    rcases is with ⟨f, rfl⟩ | ⟨n, rfl, _⟩
    · simp only [itemBits] at rest
      simp only [whole_segment whole, w8, float_segment, Except.bind, append_bits, ok_bind, rest,
        List.flatMap_cons, itemBits, List.append_assoc]
    · simp only [itemBits] at rest
      simp only [Erlang.erlang.«+/2_integers», whole_segment whole, w8, w64, Except.bind,
        append_bits, ok_bind, rest, List.flatMap_cons, itemBits, List.append_assoc]

theorem write_returns (ls : Levels) : ∀ bits : List Bool, AllItems ls → Whole bits →
    «write/2» (enc ls) (ofBits bits) = .ok (ofBits (bits ++ listsBits ls)) := by
  have w32 := fun v : Int => segment v 32
  simp only [Int.cast_ofNat_Int] at w32
  induction ls with
  | nil => intro bits _ _; rw [«write/2».eq_def]; simp [enc, Term.list, listsBits]
  | cons l ls ih =>
    intro bits all whole
    have here := all l List.mem_cons_self
    have header : Whole (bits ++ integerBits l.length 32 false) := by
      simp only [Whole, List.length_append, integerBits_length] at *; omega
    have written := write_items_returns l _ here header
    have whole' : Whole ((bits ++ integerBits l.length 32 false) ++ l.flatMap itemBits) := by
      have := items_whole here
      simp only [Whole, List.length_append] at *; omega
    have rest := ih _ (fun k mem => all k (List.mem_cons_of_mem _ mem)) whole'
    rw [enc_cons, «write/2».eq_def]
    simp only [length_returns, ok_bind, whole_segment whole, w32, Except.bind, append_bits,
      written, rest]
    simp [listsBits, listBits]

/-! Reading. -/

theorem read_items_returns (l : List Term) : ∀ tail : List Bool, (∀ x ∈ l, IsItem x) →
    Whole tail → «read_items/2» (ofBits (l.flatMap itemBits ++ tail)) (.integer l.length) =
      .ok (.tuple #[Term.list l, ofBits tail]) := by
  induction l with
  | nil => intro tail _ _; rw [«read_items/2».eq_def]; rfl
  | cons x l ih =>
    intro tail all whole
    have is := all x List.mem_cons_self
    have all' : ∀ y ∈ l, IsItem y := fun y mem => all y (List.mem_cons_of_mem _ mem)
    have rest := ih tail all' whole
    have whole' : Whole (l.flatMap itemBits ++ tail) := by
      have := items_whole all'
      simp only [Whole, List.length_append] at *; omega
    have less : ((l.length + 1 : Nat) : Int) - 1 = l.length := by omega
    have f0 := fun tail => field 0 8 tail (by decide)
    have f1 := fun tail => field 1 8 tail (by decide)
    simp only [Int.cast_ofNat_Int] at f0 f1
    have f0' : ∀ tail, matchInteger (ofBits (integerBits 0 8 false ++ tail)) (.integer 8) 1
        Bool.false Bool.false = some (.integer 0, ofBits tail) := f0
    rw [«read_items/2».eq_def]
    simp only [List.length_cons]
    rcases is with ⟨f, rfl⟩ | ⟨n, rfl, low, high⟩
    · simp only [List.flatMap_cons, itemBits, List.append_assoc, f1, extract_some, float_field,
        whole_tail whole', Erlang.erlang.«-/2_integers», less, ok_bind, rest]
      rfl
    · obtain ⟨v, natural⟩ : ∃ v : Nat, n + 9223372036854775808 = v :=
        ⟨(n + 9223372036854775808).toNat, by omega⟩
      have back : (v : Int) - 9223372036854775808 = n := by omega
      have f64 := fun tail => field v 64 tail (by omega)
      simp only [Int.cast_ofNat_Int] at f64
      simp only [List.flatMap_cons, itemBits, natural, List.append_assoc, f0', f64, extract_some,
        whole_tail whole', Erlang.erlang.«-/2_integers», less, back, ok_bind, rest]
      rfl

theorem enc_not_error (ls : Levels) : enc ls ≠ .atom "error" := by
  cases ls <;> exact nofun

theorem before_returns (l : List Term) (ls : Levels) :
    «before/2» (Term.list l) (enc ls) = .ok (enc (l :: ls)) := by
  unfold «before/2»
  split
  · rename_i same; exact absurd same (enc_not_error ls)
  · rfl

theorem read_returns (ls : Levels) : AllItems ls → (∀ l ∈ ls, l.length < 2 ^ 32) →
    «read/1» (ofBits (listsBits ls)) = .ok (enc ls) := by
  induction ls with
  | nil =>
    intro _ _
    have none : matchInteger (ofBits []) (.integer 32) 1 Bool.false Bool.false = none := by
      simp [matchInteger, ofBits]
      decide
    rw [show listsBits [] = [] from rfl, «read/1».eq_def]
    simp only [none, extract_none]
    rfl
  | cons l ls ih =>
    intro all short
    have here := all l List.mem_cons_self
    have all' : AllItems ls := fun k mem => all k (List.mem_cons_of_mem _ mem)
    have whole := lists_whole all'
    have whole' : Whole (l.flatMap itemBits ++ listsBits ls) := by
      have := items_whole here
      simp only [Whole, List.length_append] at *; omega
    have f32 := fun tail => field l.length 32 tail (short l List.mem_cons_self)
    simp only [Int.cast_ofNat_Int] at f32
    have items := read_items_returns l (listsBits ls) here whole
    have rest := ih all' fun k mem => short k (List.mem_cons_of_mem _ mem)
    rw [show listsBits (l :: ls) = integerBits l.length 32 false ++
      (l.flatMap itemBits ++ listsBits ls) by simp [listsBits, listBits], «read/1».eq_def]
    simp only [f32, extract_some, whole_tail whole', items, ok_bind, rest, before_returns]

/-! Reading any bytes at all. -/

/-- What reading items may return. -/
def ReadItems (limit : Nat) (result : Except Exception Term) : Prop :=
  result = .ok (.atom "error") ∨ ∃ (l : List Term) (rest : List Bool), rest.length ≤ limit ∧
    result = .ok (.tuple #[Term.list l, ofBits rest])

theorem prepend_safe {limit : Nat} {x : Term} {result : Except Exception Term}
    (safe : ReadItems limit result) : ReadItems limit (do
      let items ← result
      «prepend/2» x items) := by
  rcases safe with rfl | ⟨l, rest, short, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨x :: l, rest, short, rfl⟩

theorem read_items_safe (n : Nat) : ∀ (bits : List Bool) (length : Int), bits.length ≤ n →
    ReadItems bits.length («read_items/2» (ofBits bits) (.integer length)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro bits length short
    by_cases zero : length = 0
    · subst zero
      rw [«read_items/2».eq_def]
      exact .inr ⟨[], bits, Nat.le_refl _, rfl⟩
    have widen : ∀ {a b : Nat} {result : Except Exception Term}, a ≤ b → ReadItems a result →
        ReadItems b result := by
      intro a b result le safe
      rcases safe with failed | ⟨l, rest, under, read⟩
      · exact .inl failed
      · exact .inr ⟨l, rest, Nat.le_trans under le, read⟩
    have last : ReadItems bits.length (pure (.atom "error")) := .inl rfl
    rw [«read_items/2».eq_def]
    split
    · rename_i same; injection same with same; exact absurd same zero
    refine CodecProof.safe_first _ _ (ReadItems bits.length) ?_ fun next rest => ?_
    · refine CodecProof.safe_first _ _ (ReadItems bits.length) last fun next rest => ?_
      refine CodecProof.extract_safe (width := 8) _ rest fun kind b1 _ l1 => ?_
      split
      case h_2 => exact rest
      refine float_safe _ rest fun f b2 l2 => ?_
      split
      case h_2 => exact rest
      simp only [Erlang.erlang.«-/2_integers», ok_bind]
      exact prepend_safe (widen (by omega) (ih b2.length (by omega) b2 _ (Nat.le_refl _)))
    · refine CodecProof.extract_safe (width := 8) _ rest fun kind b1 _ l1 => ?_
      split
      case h_2 => exact rest
      refine CodecProof.extract_safe (width := 64) _ rest fun item b2 _ l2 => ?_
      split
      case h_2 => exact rest
      simp only [Erlang.erlang.«-/2_integers», ok_bind]
      exact prepend_safe (widen (by omega) (ih b2.length (by omega) b2 _ (Nat.le_refl _)))

/-- What reading lists may return. -/
def ReadLists (result : Except Exception Term) : Prop :=
  result = .ok (.atom "error") ∨ ∃ ls : Levels, result = .ok (enc ls)

theorem read_safe (n : Nat) : ∀ bits : List Bool, bits.length ≤ n →
    ReadLists («read/1» (ofBits bits)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro bits short
    rw [«read/1».eq_def]
    refine CodecProof.safe_first _ _ ReadLists ?_ fun next rest => ?_
    · refine CodecProof.safe_first _ _ ReadLists (.inl rfl) fun next rest => ?_
      split
      · exact .inr ⟨[], rfl⟩
      · exact rest
    · refine CodecProof.extract_safe (width := 32) _ rest fun length b1 _ l1 => ?_
      split
      case h_2 => exact rest
      simp only
      rcases read_items_safe b1.length b1 length (Nat.le_refl _) with
        failed | ⟨l, left, under, read⟩
      · rw [failed]; exact .inl rfl
      · rw [read]
        rcases ih left.length (by omega) left (Nat.le_refl _) with failed | ⟨ls, rest⟩
        · simp only [ok_bind, failed]
          exact .inl (by unfold «before/2»; rfl)
        · simp only [ok_bind, rest, before_returns]
          exact .inr ⟨_, rfl⟩

/-! Whole sketches. -/

/-- The bounds as a list of items: both, or none. -/
def bounds (total : Nat) (low high : Term) : List Term := if total = 0 then [] else [low, high]

def sketchBits (size total : Nat) (low high : Term) (over under : Nat) (ls : Levels) :
    List Bool :=
  integerBits size 16 false ++ (integerBits total 64 false ++ (integerBits over 64 false ++
    (integerBits under 64 false ++ listsBits (bounds total low high :: ls))))

theorem Good.lists {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) : AllItems (bounds total low high :: ls) ∧
      ∀ l ∈ bounds total low high :: ls, l.length < 2 ^ 32 := by
  cases good with
  | empty => simp [bounds, AllItems, Within]
  | full full =>
    have some : total ≠ 0 := by have := full.positive; omega
    have part : ∀ (ls : Levels) (l : List Term), l ∈ ls → l.length ≤ held ls := by
      intro ls
      induction ls with
      | nil => intro _ mem; cases mem
      | cons k ls ih =>
        intro l mem
        simp only [held]
        rcases List.mem_cons.mp mem with rfl | mem
        · omega
        · have := ih l mem; omega
    refine ⟨fun l mem x inside => ?_, fun l mem => ?_⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · simp only [bounds, some, ite_false, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl
        · exact full.lowest
        · exact full.highest
      · exact (full.within l mem x inside).1
    · rcases List.mem_cons.mp mem with rfl | mem
      · simp [bounds, some]
      · exact Nat.lt_of_le_of_lt (part ls l mem) full.held

theorem Good.off {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) : over + under < 2 ^ 64 := by
  cases good with
  | empty => simp
  | full full => exact full.off

theorem bounds_returns {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) :
    «bounds/2» low high = .ok (Term.list (bounds total low high)) := by
  cases good with
  | empty => rfl
  | full full =>
    have some : total ≠ 0 := by have := full.positive; omega
    unfold «bounds/2»
    split
    · have := full.lowest
      rcases this with ⟨_, same⟩ | ⟨_, same, _⟩ <;> cases same
    · simp only [bounds, some, ite_false]; rfl

theorem sketch_whole {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) :
    Whole (sketchBits size total low high over under ls) := by
  have := lists_whole good.lists.1
  simp only [sketchBits, Whole, List.length_append, integerBits_length] at *
  omega

theorem to_bytes_returns {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) :
    «to_bytes/1» (sketch size total low high over under ls) =
      .ok (ofBits (sketchBits size total low high over under ls)) := by
  have w16 := fun v : Int => segment v 16
  have w64 := fun v : Int => segment v 64
  simp only [Int.cast_ofNat_Int] at w16 w64
  have header : Whole (integerBits size 16 false ++ (integerBits total 64 false ++
      (integerBits over 64 false ++ integerBits under 64 false))) := by simp [Whole]
  have written := write_returns (bounds total low high :: ls) _ good.lists.1 header
  rw [enc_cons] at written
  unfold «to_bytes/1»
  simp only [Term.getMapKeys]
  simp [w16, w64, Except.bind, append_bits, bounds_returns good]
  simpa [sketchBits, List.append_assoc] using written

theorem checked_returns (size total : Nat) (low high : Term) (over under : Nat) (ls : Levels) :
    (Good size total low high over under ls ∧
      «checked/7» (.integer size) (.integer total) low high (.integer over) (.integer under)
        (enc ls) = .ok (.tuple #[.atom "ok", sketch size total low high over under ls])) ∨
      (¬ Good size total low high over under ls ∧
        «checked/7» (.integer size) (.integer total) low high (.integer over) (.integer under)
          (enc ls) = .ok (.atom "error")) := by
  unfold «checked/7»
  simp only [capacities_returns, sum_returns, held_returns, ok_bind, Erlang.erlang.«-/2_integers»]
  rcases valid_either size total low high over under ls with ⟨good, valid⟩ | ⟨bad, valid⟩
  · refine .inl ⟨good, ?_⟩
    simp only [sketch, limit] at valid
    simp only [pure, Except.pure, ok_bind, valid]
    simp [Term.true, Term.isMember, limit]
  · refine .inr ⟨bad, ?_⟩
    simp only [sketch, limit] at valid
    simp only [pure, Except.pure, ok_bind, valid]
    simp [Term.false, Term.isMember]

theorem from_bytes_returns {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) :
    «from_bytes/1» (ofBits (sketchBits size total low high over under ls)) =
      .ok (.tuple #[.atom "ok", sketch size total low high over under ls]) := by
  have most := good.some.2
  have small := good.small
  have off := good.off
  have f1 := fun tail => field size 16 tail (by omega)
  have f2 := fun tail => field total 64 tail (by omega)
  have f3 := fun tail => field over 64 tail (by omega)
  have f4 := fun tail => field under 64 tail (by omega)
  simp only [Int.cast_ofNat_Int] at f1 f2 f3 f4
  obtain ⟨all, short⟩ := good.lists
  have read := read_returns _ all short
  have checked : «checked/7» (.integer size) (.integer total) low high (.integer over)
      (.integer under) (enc ls) = .ok (.tuple #[.atom "ok", sketch size total low high over under ls]) := by
    rcases checked_returns size total low high over under ls with ⟨_, done⟩ | ⟨bad, _⟩
    · exact done
    · exact absurd good bad
  unfold «from_bytes/1» sketchBits
  simp only [f1, f2, f3, f4, extract_some, whole_tail (lists_whole all), read, ok_bind, enc_cons]
  cases good with
  | empty => exact checked
  | full full =>
    have some : total ≠ 0 := by have := full.positive; omega
    cases ls with
    | nil => exact absurd full.topped (by simp [Topped])
    | cons l ls =>
      simp only [bounds, some, ite_false]
      exact checked

/-- A valid sketch. -/
def Is (t : Term) : Prop := ∃ (size total : Nat) (low high : Term) (over under : Nat)
  (ls : Levels), Good size total low high over under ls ∧
    t = sketch size total low high over under ls

/-- Any bytes give a valid sketch or an error. -/
theorem from_bytes_safe (bits : List Bool) : Reads Is («from_bytes/1» (ofBits bits)) := by
  have cases := fun (input : List Bool) (width : Int) =>
    CodecProof.match_natural (ofBits input) width
  have done : ∀ (size total : Nat) (low high : Term) (over under : Nat) (ls : Levels),
      Reads Is («checked/7» (.integer size) (.integer total) low high (.integer over)
        (.integer under) (enc ls)) := by
    intro size total low high over under ls
    rcases checked_returns size total low high over under ls with ⟨good, checked⟩ | ⟨_, checked⟩
    · exact .inr ⟨_, ⟨size, total, low, high, over, under, ls, good, rfl⟩, checked⟩
    · exact .inl checked
  unfold «from_bytes/1»
  rcases cases bits 16 with none | ⟨size, b1, found⟩
  · exact .inl (by simp [none])
  simp only [found, extract_some]
  rcases cases b1 64 with none | ⟨total, b2, found⟩
  · exact .inl (by simp [none])
  simp only [found, extract_some]
  rcases cases b2 64 with none | ⟨over, b3, found⟩
  · exact .inl (by simp [none])
  simp only [found, extract_some]
  rcases cases b3 64 with none | ⟨under, b4, found⟩
  · exact .inl (by simp [none])
  simp only [found, extract_some]
  by_cases whole : matchTail (ofBits b4) (.atom "all") 8 = Bool.true
  case neg => exact .inl (by simp [whole])
  simp only [whole]
  rcases read_safe b4.length b4 (Nat.le_refl _) with failed | ⟨ls, read⟩
  · exact .inl (by rw [failed]; rfl)
  · simp only [read, ok_bind]
    match ls with
    | [] => exact .inl rfl
    | [k] => cases k with
      | nil => exact .inl rfl
      | cons x k =>
        match k with
        | [] => exact .inl rfl
        | [y] => exact .inl rfl
        | y :: z :: k => exact .inl rfl
    | [] :: l :: ls => exact done size total _ _ over under (l :: ls)
    | [x] :: l :: ls => exact .inl rfl
    | [x, y] :: l :: ls => exact done size total x y over under (l :: ls)
    | (x :: y :: z :: k) :: l :: ls => exact .inl rfl

theorem round_trip {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) : ∃ encoded : Term,
      Elixir.Probably.Codec.«encode/1» (sketch size total low high over under ls) = .ok encoded ∧
      Elixir.Probably.Codec.«decode/1» encoded =
        .ok (.tuple #[.atom "ok", sketch size total low high over under ls]) ∧
      encoded ≠ .atom "nil" := by
  have written := to_bytes_returns good
  have read := from_bytes_returns good
  obtain ⟨sum, summed, bound⟩ := checksum_returns (contentTag 7)
    (ofBits (sketchBits size total low high over under ls))
  have whole := sketch_whole good
  generalize sketchBits size total low high over under ls = content at *
  refine ⟨ofBits (contentFields 7 0 sum content), ?_, ?_, CodecProof.bits_some _⟩
  · encodes written, summed, whole
  · decodes bound, summed, whole, read

end KLLProof
