module

public import TableLemmas
public import EntryLemmas

@[expose] public section

namespace FuseProof
open Lynx Lynx.Term.Bitstring BytesProof Elixir.Probably.BinaryFuse

/-! Making the table always ends, with one of the right size. What is in it does not
matter here: `attempt/6` looks every hash up afterwards. -/

/-- What `count_in/3` keeps about a cell: how many items have it, and their hashes combined. -/
def Counted (t : Term) : Prop := ∃ n h : Int, t = .tuple #[.integer n, .integer h]
def Whole (t : Term) : Prop := ∃ n : Int, t = .integer n

/-- A map where every value is of some kind. -/
def Holds (kind : Term → Prop) (t : Term) : Prop :=
  ∃ entries, t = .map entries ∧ ∀ e ∈ entries, kind e.2

theorem Holds.empty (kind : Term → Prop) : Holds kind (.map []) := ⟨[], rfl, by simp⟩

theorem Holds.put {kind : Term → Prop} {entries : List (Term × Term)} {value : Term}
    (all : ∀ e ∈ entries, kind e.2) (is : kind value) (key : Term) :
    Holds kind (.map (Term.mapPut key value entries)) :=
  ⟨_, rfl, fun e mem => (Term.mem_mapPut mem).elim (fun same => same ▸ is) (all e)⟩

/-- Looking in such a map finds nothing, or a value of that kind. -/
theorem looked {kind : Term → Prop} {entries : List (Term × Term)}
    (all : ∀ e ∈ entries, kind e.2) (key : Term) :
    Term.getMapKeys [key] (.map entries) = [] ∧ Term.mapLookup entries key = none ∨
      ∃ value, kind value ∧ Term.getMapKeys [key] (.map entries) = [value] ∧
        Term.mapLookup entries key = some value := by
  rw [Term.getMapKeys_single]
  cases looked : Term.mapLookup entries key with
  | none => exact .inl ⟨rfl, rfl⟩
  | some value =>
    rw [EntriesProof.lookup_raw] at looked
    obtain ⟨e, mem, _, rfl⟩ := EntriesProof.find_mem looked
    exact .inr ⟨_, all e mem, rfl, rfl⟩

theorem xor_whole (a b : Int) : ∃ c : Int,
    Erlang.erlang.«bxor/2» (.integer a) (.integer b) = .ok (.integer c) := by
  cases a <;> cases b <;> exact ⟨_, rfl⟩

theorem put_in_cell_returns {t : Term} (cells : Holds Counted t) (place : Term) (h : Int) :
    ∃ u, «put_in_cell/3» t place (.integer h) = .ok u ∧ Holds Counted u := by
  obtain ⟨entries, rfl, all⟩ := cells
  rcases looked all place with ⟨nothing, _⟩ | ⟨_, ⟨n, x, rfl⟩, keys, look⟩
  · refine ⟨_, ?_, Holds.put all ⟨1, h, rfl⟩ place⟩
    unfold «put_in_cell/3»
    simp only [nothing]
    rfl
  · obtain ⟨y, xor⟩ := xor_whole x h
    refine ⟨_, ?_, Holds.put all ⟨n + 1, y, rfl⟩ place⟩
    unfold «put_in_cell/3»
    simp only [keys, Erlang.erlang.«+/2_integers», ok_bind, xor]
    simp [Erlang.maps.«update/3», look]

theorem count_in_returns (seed wide segments : Nat) (hs : List Nat) : ∀ {t : Term},
    Holds Counted t → ∃ u, «count_in/3» (numbers hs) (shape seed wide segments) t = .ok u ∧
      Holds Counted u := by
  induction hs with
  | nil => intro t cells; exact ⟨t, by rw [«count_in/3».eq_def]; rfl, cells⟩
  | cons h hs ih =>
    intro t cells
    obtain ⟨a, putA, cells⟩ := put_in_cell_returns cells (.integer (first seed wide segments h)) h
    obtain ⟨b, putB, cells⟩ := put_in_cell_returns cells (.integer (second seed wide segments h)) h
    obtain ⟨c, putC, cells⟩ := put_in_cell_returns cells (.integer (third seed wide segments h)) h
    obtain ⟨u, rest, cells⟩ := ih cells
    refine ⟨u, ?_, cells⟩
    rw [show numbers (h :: hs) = .cons (.integer h) (numbers hs) from rfl, «count_in/3».eq_def]
    simp only [places_returns, ok_bind, putA, putB, putC, rest]

theorem alone_returns {pairs : List (Term × Term)} (all : ∀ e ∈ pairs, Counted e.2) :
    ∃ places : List Term, «alone/1» (Term.list (pairs.map fun e => .tuple #[e.1, e.2])) =
      .ok (Term.list places) := by
  induction pairs with
  | nil => exact ⟨[], by rw [«alone/1».eq_def]; rfl⟩
  | cons e pairs ih =>
    obtain ⟨places, rest⟩ := ih fun f mem => all f (List.mem_cons_of_mem _ mem)
    obtain ⟨n, h, same⟩ := all e List.mem_cons_self
    obtain ⟨key, value⟩ := e
    simp only at same
    subst same
    by_cases single : n = 1
    · subst single
      refine ⟨key :: places, ?_⟩
      rw [List.map_cons, Term.list, «alone/1».eq_def]
      simp only [rest, ok_bind]
      rfl
    · refine ⟨places, ?_⟩
      rw [List.map_cons, Term.list, «alone/1».eq_def]
      simp [single, rest]

theorem take_out_returns {t : Term} (cells : Holds Counted t) (places : List Term) (place : Term)
    (h : Int) : ∃ (u : Term) (more : List Term),
      «take_out/4» t (Term.list places) place (.integer h) = .ok (.tuple #[u, Term.list more]) ∧
        Holds Counted u ∧ more.length ≤ places.length + 1 := by
  obtain ⟨entries, rfl, all⟩ := cells
  rcases looked all place with ⟨nothing, _⟩ | ⟨_, ⟨n, x, rfl⟩, keys, look⟩
  · refine ⟨_, places, ?_, ⟨entries, rfl, all⟩, by omega⟩
    unfold «take_out/4»
    simp only [nothing]
    rfl
  · obtain ⟨y, xor⟩ := xor_whole x h
    by_cases pair : n = 2
    · subst pair
      refine ⟨_, place :: places, ?_, Holds.put all ⟨1, y, rfl⟩ place, by simp⟩
      unfold «take_out/4»
      simp only [keys, ok_bind, xor]
      simp [Erlang.maps.«update/3», look, pure, Except.pure]
    · refine ⟨_, places, ?_, Holds.put all ⟨n - 1, y, rfl⟩ place, by omega⟩
      unfold «take_out/4»
      simp [keys, pair, xor, Erlang.maps.«update/3», look, pure, Except.pure]

/-- Hashes with the cell that each of them was alone in. -/
def Ordered (t : Term) : Prop := ∃ order : List (Int × Term),
  t = Term.list (order.map fun o => .tuple #[.integer o.1, o.2])

theorem Ordered.cons {t : Term} (is : Ordered t) (h : Int) (place : Term) :
    Ordered (.cons (.tuple #[.integer h, place]) t) := by
  obtain ⟨order, rfl⟩ := is
  exact ⟨(h, place) :: order, rfl⟩

/-- Each step looks at one place less, or sets one item aside and looks at up to three more. -/
theorem peel_returns (seed wide segments : Nat) : ∀ (steps left : Nat) (places : List Term)
    {t order : Term}, 4 * left + places.length ≤ steps → Holds Counted t → Ordered order →
      ∃ out, «peel/5» (Term.list places) t (shape seed wide segments) (.integer left) order =
        .ok out ∧ Ordered out := by
  intro steps
  induction steps with
  | zero =>
    intro left places t order few cells ordered
    obtain rfl : places = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨order, by rw [«peel/5».eq_def]; rfl, ordered⟩
  | succ steps ih =>
    intro left places t order few cells ordered
    cases places with
    | nil => exact ⟨order, by rw [«peel/5».eq_def]; rfl, ordered⟩
    | cons place places =>
      rw [List.length_cons] at few
      have skip := ih left places (by omega) cells ordered
      obtain ⟨entries, rfl, all⟩ := cells
      rw [Term.list, «peel/5».eq_def]
      rcases looked all place with ⟨nothing, _⟩ | ⟨_, ⟨n, x, rfl⟩, keys, look⟩
      · simp only [nothing]; exact skip
      · by_cases single : n = 1
        case neg => simp [keys, single]; exact skip
        subst single
        by_cases some : 0 < left
        case neg => simp [keys, some]; exact skip
        obtain ⟨a, as, outA, cells, fewA⟩ := take_out_returns ⟨entries, rfl, all⟩ places
          (.integer (first seed wide segments x)) x
        obtain ⟨b, bs, outB, cells, fewB⟩ := take_out_returns cells as
          (.integer (second seed wide segments x)) x
        obtain ⟨c, cs, outC, cells, fewC⟩ := take_out_returns cells bs
          (.integer (third seed wide segments x)) x
        obtain ⟨out, rest, done⟩ := ih (left - 1) cs (by omega) cells (ordered.cons x place)
        refine ⟨out, ?_, done⟩
        have less : (left : Int) - 1 = ((left - 1 : Nat) : Int) := by omega
        simp only [keys, places_returns, outA, outB, outC, ok_bind, Erlang.erlang.«-/2_integers»,
          less, rest]
        simp [some]

theorem value_returns {t : Term} (values : Holds Whole t) (place : Term) :
    ∃ n : Int, «value/2» t place = .ok (.integer n) := by
  obtain ⟨entries, rfl, all⟩ := values
  rcases looked all place with ⟨nothing, _⟩ | ⟨_, ⟨n, rfl⟩, keys, _⟩
  · exact ⟨0, by unfold «value/2»; simp only [nothing]; rfl⟩
  · exact ⟨n, by unfold «value/2»; simp only [keys]; rfl⟩

theorem assign_returns {bits : Nat} (either : bits = 8 ∨ bits = 16) (seed wide segments : Nat)
    (order : List (Int × Term)) : ∀ {t : Term}, Holds Whole t →
      ∃ u, «assign/4» (Term.list (order.map fun o => .tuple #[.integer o.1, o.2]))
        (shape seed wide segments) (.integer bits) t = .ok u ∧ Holds Whole u := by
  induction order with
  | nil => intro t values; exact ⟨t, by rw [«assign/4».eq_def]; rfl, values⟩
  | cons o order ih =>
    intro t values
    obtain ⟨h, place⟩ := o
    obtain ⟨a, valueA⟩ := value_returns values (.integer (first seed wide segments h))
    obtain ⟨b, valueB⟩ := value_returns values (.integer (second seed wide segments h))
    obtain ⟨c, valueC⟩ := value_returns values (.integer (third seed wide segments h))
    obtain ⟨d, right⟩ := xor_whole b c
    obtain ⟨e, others⟩ := xor_whole a d
    obtain ⟨f, print⟩ : ∃ f : Int,
        «fingerprint/2» (.integer h) (.integer bits) = .ok (.integer f) := by
      rcases either with rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨g, all⟩ := xor_whole f e
    obtain ⟨entries, rfl, whole⟩ := values
    obtain ⟨u, rest, values⟩ := ih (Holds.put whole ⟨g, rfl⟩ place)
    refine ⟨u, ?_, values⟩
    rw [List.map_cons, Term.list, «assign/4».eq_def]
    simp only [places_returns, valueA, valueB, valueC, right, others, print, all, ok_bind]
    simp only [Erlang.maps.«put/3», ok_bind, rest]

theorem whole_segment (bytes : List UInt8) : binarySegment (bin bytes) (.atom "all") 8 =
    .ok (ofBits (toBits ⟨bytes.toArray⟩ 0)) := by
  have size : (toBits ⟨bytes.toArray⟩ 0).length % 8 = 0 := by rw [toBits_length_aligned]; omega
  rw [bin_bits]
  simp only [binarySegment, ofBits, pack_bitSize]
  simp [size]

theorem bits_length (bytes : List UInt8) :
    (toBits ⟨bytes.toArray⟩ 0).length = bytes.length * 8 := by
  rw [toBits_length_aligned]; rfl

/-- As many bytes as the cells need. -/
theorem fill_returns {bits : Nat} (either : bits = 8 ∨ bits = 16) {t : Term}
    (values : Holds Whole t) : ∀ (left place : Nat) (bytes : List UInt8),
      ∃ table : List UInt8, 8 * table.length = 8 * bytes.length + bits * left ∧
        «fill/5» t (.integer place) (.integer left) (.integer bits) (bin bytes) =
          .ok (bin table) := by
  intro left
  induction left with
  | zero => intro place bytes; exact ⟨bytes, by simp, by rw [«fill/5».eq_def]; rfl⟩
  | succ left ih =>
    intro place bytes
    obtain ⟨n, value⟩ := value_returns values (.integer place)
    obtain ⟨more, joined, size⟩ := bits_bin
      (bits := toBits ⟨bytes.toArray⟩ 0 ++ integerBits n bits false) (by
        rw [List.length_append, bits_length, integerBits_length]
        rcases either with rfl | rfl <;> omega)
    rw [List.length_append, bits_length, integerBits_length] at size
    obtain ⟨table, length, rest⟩ := ih (place + 1) more
    refine ⟨table, by rw [Nat.mul_succ]; omega, ?_⟩
    have less : ((left + 1 : Nat) : Int) - 1 = left := by omega
    have next : (place : Int) + 1 = ((place + 1 : Nat) : Int) := by omega
    rw [«fill/5».eq_def]
    split
    · rename_i same; simp at same; omega
    · simp only [Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», less, next, ok_bind,
        value, whole_segment, integerSegment_bits, Except.bind, append_bits, joined]
      exact rest

end FuseProof
