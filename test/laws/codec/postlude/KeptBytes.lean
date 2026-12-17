module

public import BlocksBytes
public import FieldLemmas
public import EntryLemmas
public import KeptLemmas
public import Elixir.Probably.Item
public import Lynx.Modules.Erlang.lists
public meta import Lean.Elab.Tactic

@[expose] public section

namespace KeptProof
open Lynx Lynx.Term.Bitstring EntriesProof Elixir.Probably.Item
open BlocksProof (Whole whole_segment whole_tail)
open CodecProof (field segment bits_bin)

/-! The bits of items that are stored themselves, each with a number. -/

/-- Entries of which every item can be stored. -/
def Items (es : Entries) : Prop := ∀ e ∈ es, Item e.1

/-- An entry: what kind of item, the item, and its number. -/
def entryBits (e : Term × Nat) : List Bool :=
  match e.1 with
  | .integer n => integerBits 0 8 false ++ (integerBits (n + 9223372036854775808) 64 false ++
      integerBits e.2 64 false)
  | .bitstring bytes _ _ => integerBits 1 8 false ++ (integerBits bytes.size 16 false ++
      (toBits bytes 0 ++ integerBits e.2 64 false))
  | _ => []

def contentBits (es : Entries) : List Bool := es.flatMap entryBits

theorem bytes_whole (bytes : List UInt8) : Whole (toBits ⟨bytes.toArray⟩ 0) := by
  unfold Whole; rw [toBits_length_aligned]; omega

theorem bin_bits (bytes : List UInt8) : bin bytes = ofBits (toBits ⟨bytes.toArray⟩ 0) :=
  (ofBits_toBits_aligned _).symm

theorem entry_whole {e : Term × Nat} (is : Item e.1) : Whole (entryBits e) := by
  obtain ⟨item, count⟩ := e
  rcases is with ⟨n, same, _⟩ | ⟨bytes, same, _⟩ <;> simp only at same <;> subst same
  · simp [entryBits, Whole]
  · have := bytes_whole bytes
    simp only [entryBits, Whole, List.length_append, integerBits_length] at this ⊢
    omega

theorem content_whole {es : Entries} (items : Items es) : Whole (contentBits es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have first := entry_whole (items e List.mem_cons_self)
    have rest := ih fun f mem => items f (List.mem_cons_of_mem _ mem)
    simp only [contentBits, List.flatMap_cons, Whole, List.length_append] at *
    omega

/-! Writing. -/

theorem ok_bind (value : Term) (next : Term → Except Lynx.Exception Term) :
    (Except.ok value >>= next) = next value := by
  simp only [bind, Except.bind]

theorem write_returns (es : Entries) : ∀ bits : List Bool, Items es → Whole bits →
    «write/2» (pairs es) (ofBits bits) = .ok (ofBits (bits ++ contentBits es)) := by
  have w8 := fun v : Int => segment v 8
  have w16 := fun v : Int => segment v 16
  have w64 := fun v : Int => segment v 64
  simp only [Int.cast_ofNat_Int] at w8 w16 w64
  induction es with
  | nil => intro bits _ _; rw [«write/2».eq_def]; simp [pairs, contentBits]
  | cons e es ih =>
    intro bits items whole
    obtain ⟨item, count⟩ := e
    have is := items _ List.mem_cons_self
    have first := entry_whole is
    have more : Whole (bits ++ entryBits (item, count)) := by
      simp only [Whole, List.length_append] at *; omega
    have rest := ih _ (fun f mem => items f (List.mem_cons_of_mem _ mem)) more
    rw [«write/2».eq_def]
    simp only [pairs, List.map_cons, Term.list] at rest ⊢
    rcases is with ⟨n, same, _⟩ | ⟨bytes, same, _⟩ <;> simp only at same <;> subst same
    · simp only [entryBits] at rest
      simp only [Erlang.erlang.«+/2_integers», ok_bind, whole_segment whole, w8, w64, Except.bind,
        append_bits, rest, contentBits, List.flatMap_cons, entryBits, List.append_assoc]
    · have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
      have whole' := whole_segment (bytes_whole bytes)
      rw [← bin_bits] at whole'
      have length : (ByteArray.mk bytes.toArray).size = bytes.length := by simp [ByteArray.size]
      have all : contentBits ((bin bytes, count) :: es) = (integerBits 1 8 false ++
          (integerBits bytes.length 16 false ++ (toBits ⟨bytes.toArray⟩ 0 ++
            integerBits count 64 false))) ++ contentBits es := by
        simp only [contentBits, List.flatMap_cons, entryBits, length]
      simp only [entryBits, length] at rest
      rw [all]
      simp only [size, ok_bind, whole_segment whole, w8, w16, w64, Except.bind, whole']
      rw [bin_bits]
      simp only [append_bits, rest, ok_bind, List.append_assoc]

/-! Reading. -/

/-- A list that reading builds up. -/
theorem binary_field (bytes : List UInt8) (tail : List Bool) :
    matchBinary (ofBits (toBits ⟨bytes.toArray⟩ 0 ++ tail)) (.integer bytes.length) 8 =
      some (bin bytes, ofBits tail) := by
  have length : (toBits ⟨bytes.toArray⟩ 0).length = bytes.length * 8 := by
    rw [toBits_length_aligned]; simp [ByteArray.size]
  rw [matchBinary_eq_bitwise]
  simp only [ofBits, pack_toBits]
  simp [← length]
  exact ⟨pack_toBits_aligned _, by rw [length]; omega⟩

theorem read_integer {v count : Nat} (small : v < 2 ^ 64) (small' : count < 2 ^ 64)
    {tail : List Bool} (whole : Whole tail) (entries : Term) :
    «read/2» (ofBits (integerBits 0 8 false ++ (integerBits v 64 false ++
        (integerBits count 64 false ++ tail)))) entries =
      «read/2» (ofBits tail) (.cons (.tuple #[.integer ((v : Int) - 9223372036854775808),
        .integer count]) entries) := by
  have f1 := fun tail => field 0 8 tail (by decide)
  have f2 := fun tail => field v 64 tail small
  have f3 := fun tail => field count 64 tail small'
  simp only [Int.cast_ofNat_Int] at f1 f2 f3
  rw [«read/2».eq_def]
  simp only [f1, f2, f3, extract_some, whole_tail whole, Erlang.erlang.«-/2_integers», ok_bind]

theorem read_binary {bytes : List UInt8} {count : Nat} (short : bytes.length ≤ 65535)
    (small : count < 2 ^ 64) {tail : List Bool} (whole : Whole tail) (entries : Term) :
    «read/2» (ofBits (integerBits 1 8 false ++ (integerBits bytes.length 16 false ++
        (toBits ⟨bytes.toArray⟩ 0 ++ (integerBits count 64 false ++ tail))))) entries =
      «read/2» (ofBits tail) (.cons (.tuple #[bin bytes, .integer count]) entries) := by
  have f1 := fun tail => field 1 8 tail (by decide)
  have f2 := fun tail => field bytes.length 16 tail (by omega)
  have f3 := fun tail => field count 64 tail small
  simp only [Int.cast_ofNat_Int] at f1 f2 f3
  rw [«read/2».eq_def]
  simp only [f1, f2, f3, extract_some, matchTail_bits, binary_field, whole_tail whole]

theorem read_returns (es : Entries) : ∀ read : Entries, Items es → (∀ e ∈ es, e.2 < 2 ^ 64) →
    «read/2» (ofBits (contentBits es)) (pairs read) = .ok (pairs (es.reverse ++ read)) := by
  induction es with
  | nil =>
    intro read _ _
    have none : matchInteger (ofBits []) (.integer 8) 1 Bool.false Bool.false = none := by
      simp [matchInteger, ofBits]
      decide
    rw [show contentBits [] = [] from rfl, «read/2».eq_def]
    simp only [none, extract_none]
    rfl
  | cons e es ih =>
    intro read items small
    obtain ⟨item, count⟩ := e
    have small' : count < 2 ^ 64 := small _ List.mem_cons_self
    have is := items _ List.mem_cons_self
    have items' : Items es := fun f mem => items f (List.mem_cons_of_mem _ mem)
    have rest := ih ((item, count) :: read) items'
      fun f mem => small f (List.mem_cons_of_mem _ mem)
    have whole := content_whole items'
    rw [List.reverse_cons, List.append_assoc]
    simp only [pairs, List.map_cons, Term.list] at rest ⊢
    simp only [contentBits, List.flatMap_cons] at rest whole ⊢
    rcases is with ⟨n, same, low, high⟩ | ⟨bytes, same, short⟩ <;> simp only at same <;> subst same
    · obtain ⟨v, natural⟩ : ∃ v : Nat, n + 9223372036854775808 = v :=
        ⟨(n + 9223372036854775808).toNat, by omega⟩
      have back : (v : Int) - 9223372036854775808 = n := by omega
      simp only [entryBits, natural, List.append_assoc]
      have step := read_integer (v := v) (by omega) small' whole
      rw [back] at step
      exact (step _).trans rest
    · have length : (ByteArray.mk bytes.toArray).size = bytes.length := by simp [ByteArray.size]
      simp only [entryBits, length, List.append_assoc]
      exact (read_binary short small' whole _).trans rest

theorem pairs_not_error (es : Entries) : pairs es ≠ .atom "error" := by
  cases es <;> exact nofun

/-! Reading any bytes at all. -/

/-- What reading may return: entries of any kind, or an error. -/
def Read (result : Except Exception Term) : Prop :=
  result = .ok (.atom "error") ∨ ∃ es : Entries, result = .ok (pairs es)

theorem read_branches (first : (Unit → Except Exception Term) → Except Exception Term)
    (others : Unit → Except Exception Term) (rest : Read (others ()))
    (safe : ∀ next : Unit → Except Exception Term, Read (next ()) → Read (first next)) :
    Read (first others) := safe others rest

/-- Apply `read_branches` to the two arguments of the translated clauses. -/
elab "branches" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let arguments := (← goal.getType).appArg!.getAppArgs
  let goals ← goal.apply
    (Lean.mkAppN (Lean.mkConst ``read_branches) #[arguments[1]!, arguments[2]!])
  Lean.Elab.Tactic.replaceMainGoal goals

theorem read_extract {bits : List Bool} {width : Nat}
    {body : Term → Term → Except Exception Term} {next : Unit → Except Exception Term}
    (rest : Read (next ()))
    (safe : ∀ (value : Nat) (left : List Bool), value < 2 ^ width →
      left.length + width = bits.length → Read (body (.integer value) (ofBits left))) :
    Read (extract (matchInteger (ofBits bits) (.integer width) 1 Bool.false Bool.false) body
      next) := by
  by_cases enough : width ≤ bits.length
  · rw [matchInteger_take bits width enough, extract_some]
    have bound := decodeInteger_lt (bits.take width)
    rw [List.length_take, Nat.min_eq_left enough] at bound
    exact safe _ _ bound (by rw [List.length_drop]; omega)
  · have none : matchInteger (ofBits bits) (.integer width) 1 Bool.false Bool.false = none := by
      simp [matchInteger, ofBits, pack_toBits, enough]
    rw [none]; exact rest

theorem read_item {bits : List Bool} {size : Nat} {body : Term → Term → Except Exception Term}
    {next : Unit → Except Exception Term} (rest : Read (next ()))
    (safe : ∀ (bytes : List UInt8) (left : List Bool), bytes.length = size →
      left.length ≤ bits.length → Read (body (bin bytes) (ofBits left))) :
    Read (extract (matchBinary (ofBits bits) (.integer size) 8) body next) := by
  by_cases enough : size * 8 ≤ bits.length
  · have found : matchBinary (ofBits bits) (.integer size) 8 =
        some (ofBits (bits.take (size * 8)), ofBits (bits.drop (size * 8))) := by
      rw [matchBinary_eq_bitwise]
      simp only [ofBits, pack_toBits]
      simp [enough]
    have length : (bits.take (size * 8)).length = size * 8 := by rw [List.length_take]; omega
    obtain ⟨bytes, same⟩ := bits_bin (bits := bits.take (size * 8))
      (whole_tail (by unfold Whole; omega))
    have count : bytes.length = size := by
      have := congrArg Erlang.erlang.«byte_size/1» same
      have left : Erlang.erlang.«byte_size/1» (ofBits (bits.take (size * 8))) =
          .ok (.integer size) := by
        simp [Erlang.erlang.«byte_size/1», ofBits, length]; omega
      have right : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
      rw [left] at this
      have := this.trans right
      injection this with this
      injection this with this
      omega
    rw [found, extract_some, same]
    exact safe bytes _ count (by rw [List.length_drop]; omega)
  · have none : matchBinary (ofBits bits) (.integer size) 8 = none := by
      rw [matchBinary_eq_bitwise]
      simp only [ofBits, pack_toBits]
      simp; omega
    rw [none]; exact rest

theorem read_safe (n : Nat) : ∀ (bits : List Bool) (read : Entries), bits.length ≤ n →
    Read («read/2» (ofBits bits) (pairs read)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro bits read length
    rw [«read/2».eq_def]
    branches
    · split
      · exact .inr ⟨read, rfl⟩
      · exact .inl rfl
    · intro label last
      branches
      · apply read_extract (width := 8) last
        intro kind b1 _ l1
        split
        case h_2 => exact last
        apply read_extract (width := 16) last
        intro size b2 bound l2
        split
        case h_2 => exact last
        apply read_item last
        intro bytes b3 count l3
        apply read_extract (width := 64) last
        intro times b4 _ l4
        split
        case h_2 => exact last
        exact ih b4.length (by omega) b4 ((bin bytes, times) :: read) (Nat.le_refl _)
      · intro next rest
        apply read_extract (width := 8) rest
        intro kind b1 _ l1
        split
        case h_2 => exact rest
        apply read_extract (width := 64) rest
        intro item b2 bound l2
        apply read_extract (width := 64) rest
        intro times b3 _ l3
        split
        case h_2 => exact rest
        simp only [Erlang.erlang.«-/2_integers», ok_bind]
        exact ih b3.length (by omega) b3 ((.integer ((item : Int) - 9223372036854775808), times) ::
          read) (Nat.le_refl _)

end KeptProof
