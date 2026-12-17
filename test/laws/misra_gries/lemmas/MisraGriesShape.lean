module

public import EntryLemmas
public import Elixir.Probably.MisraGries

@[expose] public section

namespace MisraGriesProof
open Lynx Lynx.Term.Bitstring EntriesProof Elixir.Probably.MisraGries

/-! Items, and the counters of a whole sketch. -/

/-- A binary holding the given bytes. -/
abbrev bin (bytes : List UInt8) : Term := .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

/-- An integer of at most 64 bits, or a binary of at most 65,535 bytes. -/
def Item (t : Term) : Prop :=
  (∃ n : Int, t = .integer n ∧ -9223372036854775808 ≤ n ∧ n < 9223372036854775808) ∨
    ∃ bytes : List UInt8, t = bin bytes ∧ bytes.length ≤ 65535

/-- What guards check of an item. -/
def itemGuard (t : Term) : Except Exception Term :=
  Except.orElse
    (Except.andAlso (Erlang.erlang.«is_integer/1» t)
      (Except.andAlso (Erlang.erlang.«>=/2» t (.integer (-9223372036854775808)))
        (Erlang.erlang.«</2» t (.integer 9223372036854775808))))
    (Except.andAlso (Erlang.erlang.«is_binary/1» t) do
      let size ← Erlang.erlang.«byte_size/1» t
      Erlang.erlang.«=</2» size (.integer 65535))

theorem item_cases (t : Term) :
    (Item t ∧ itemGuard t = .ok Term.true) ∨ (¬ Item t ∧ itemGuard t = .ok Term.false) := by
  have other : (∀ n, t ≠ .integer n) → (∀ bytes, t ≠ bin bytes) → ¬ Item t := by
    rintro ints bins (⟨n, same, _⟩ | ⟨bytes, same, _⟩)
    · exact ints n same
    · exact bins bytes same
  cases t with
  | integer n =>
    by_cases low : -9223372036854775808 ≤ n
    · by_cases high : n < 9223372036854775808
      · refine .inl ⟨.inl ⟨n, rfl, low, high⟩, ?_⟩
        simp [itemGuard, low, high, Except.orElse]
      · refine .inr ⟨?_, by simp [itemGuard, low, high, Except.orElse]⟩
        rintro (⟨m, same, _, under⟩ | ⟨_, same, _⟩)
        · injection same with same; omega
        · cases same
    · refine .inr ⟨?_, by simp [itemGuard, low, Except.orElse]⟩
      rintro (⟨m, same, above, _⟩ | ⟨_, same, _⟩)
      · injection same with same; omega
      · cases same
  | bitstring bytes last aligned =>
    by_cases whole : last = 0
    · subst whole
      obtain ⟨⟨bytes⟩⟩ := bytes
      have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
      by_cases short : bytes.length ≤ 65535
      · refine .inl ⟨.inr ⟨bytes, rfl, short⟩, ?_⟩
        have short' : (bytes.length : Int) ≤ 65535 := by omega
        simp [itemGuard, Except.orElse, size, short']
      · refine .inr ⟨?_, ?_⟩
        · rintro (⟨_, same, _⟩ | ⟨other, same, under⟩)
          · cases same
          · injection same with same
            injection same with same
            have : bytes = other := by injection same
            subst this; exact short under
        · have short' : ¬ (bytes.length : Int) ≤ 65535 := by omega
          simp [itemGuard, Except.orElse, size, short']
    · refine .inr ⟨other (fun _ => by intro h; cases h) ?_, ?_⟩
      · intro bytes same
        injection same with _ same
        exact whole same
      · have no : Erlang.erlang.«is_binary/1» (.bitstring bytes last aligned) = .ok Term.false := by
          unfold Erlang.erlang.«is_binary/1»
          split
          · rename_i same; cases same; exact absurd rfl whole
          · rfl
        simp [itemGuard, Except.orElse, no, Term.false]
  | _ => exact .inr ⟨other (fun _ => by intro h; cases h) (fun _ => by intro h; cases h), rfl⟩

/-- Counters as a sketch has them. -/
def Counters (es : Entries) : Prop := ∀ e ∈ es, Item e.1 ∧ 1 ≤ e.2

/-- The struct `%Probably.MisraGries{}`. -/
abbrev sketch (size : Nat) (counts : List (Term × Term)) (total error : Nat) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Probably.MisraGries"), (.atom "size", .integer size),
    (.atom "counts", .map counts), (.atom "total", .integer total), (.atom "error", .integer error)]

/-- What `valid?/1` checks. The last part is the reason for the error bound: all that
was taken off the counters and what is left in them is at most the total. -/
structure Good (size : Nat) (es : Entries) (total error : Nat) : Prop where
  some : 1 ≤ size
  most : size ≤ 65535
  distinct : Distinct es
  counters : Counters es
  few : es.length ≤ 2 * size
  share : sum es + (size + 1) * error ≤ total
  under : total ≤ 72057594037927935

/-- Summing up goes through when every entry is an item with a positive count. -/
theorem sum_cases (entries : List (Term × Term)) : ∀ s : Nat,
    (∃ es : Entries, entries = enc es ∧ Counters es ∧
      «sum/2» (Term.list (entries.map fun e => .tuple #[e.1, e.2])) (.integer s) =
        .ok (.integer ((s + sum es : Nat) : Int))) ∨
      ((∀ es : Entries, entries = enc es → ¬ Counters es) ∧
        «sum/2» (Term.list (entries.map fun e => .tuple #[e.1, e.2])) (.integer s) =
          .ok (.atom "error")) := by
  induction entries with
  | nil =>
    intro s
    refine .inl ⟨[], rfl, fun _ mem => (by cases mem), ?_⟩
    rw [«sum/2».eq_def]; simp [EntriesProof.sum]
  | cons entry entries ih =>
    intro s
    obtain ⟨item, count⟩ := entry
    have step : «sum/2» (Term.list (((item, count) :: entries).map fun e => .tuple #[e.1, e.2]))
        (.integer s) = Except.guard (Except.tryWith (do
            let checked ← Except.andAlso (itemGuard item)
              (Except.andAlso (Erlang.erlang.«is_integer/1» count)
                (Erlang.erlang.«>=/2» count (.integer 1)))
            Erlang.erlang.«=:=/2» checked (.atom "true"))
            (fun value => pure value) (fun _ => pure (.atom "false")))
          (fun _ => do
            let next ← Erlang.erlang.«+/2» (.integer s) count
            «sum/2» (Term.list (entries.map fun e => .tuple #[e.1, e.2])) next)
          (fun _ => pure (.atom "error")) := by
      rw [«sum/2».eq_def]; rfl
    have first : ∀ es : Entries, (item, count) :: entries = enc es → Counters es →
        Item item ∧ (∃ n : Nat, count = .integer n ∧ 1 ≤ n) ∧
          ∃ rest : Entries, entries = enc rest ∧ Counters rest := by
      intro es same counters
      cases es with
      | nil => cases same
      | cons e es =>
        injection same with same rest
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        have := counters e List.mem_cons_self
        exact ⟨this.1, ⟨e.2, rfl, this.2⟩, es, rest,
          fun f mem => counters f (List.mem_cons_of_mem _ mem)⟩
    rw [step]
    rcases item_cases item with ⟨is, guard⟩ | ⟨no, guard⟩
    · cases count with
      | integer n =>
        by_cases some : 1 ≤ n
        · obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
          have next : (s : Int) + m = ((s + m : Nat) : Int) := by omega
          rcases ih (s + m) with ⟨es, rfl, counters, summed⟩ | ⟨none, failed⟩
          · refine .inl ⟨(item, m) :: es, rfl, ?_, ?_⟩
            · intro e mem
              rcases List.mem_cons.mp mem with rfl | mem
              · exact ⟨is, by omega⟩
              · exact counters e mem
            · have all : s + m + EntriesProof.sum es =
                  s + EntriesProof.sum ((item, m) :: es) := by
                simp [EntriesProof.sum, Nat.add_assoc]
              rw [all] at summed
              simp [-Int.natCast_add, guard, some, next, summed, Term.true]
          · refine .inr ⟨fun es same counters => ?_, ?_⟩
            · obtain ⟨_, _, rest, same, good⟩ := first es same counters
              exact none rest same good
            simp [-Int.natCast_add, guard, some, next, failed, Term.true]
        · refine .inr ⟨fun es same counters => ?_, by
            simp [guard, some, Term.true, Erlang.erlang.«=:=/2»]⟩
          obtain ⟨_, ⟨m, same, above⟩, _⟩ := first es same counters
          injection same with same; omega
      | _ =>
        refine .inr ⟨fun es same counters => ?_, by
          simp [guard, Term.true, Erlang.erlang.«=:=/2»]⟩
        obtain ⟨_, ⟨m, same, _⟩, _⟩ := first es same counters
        cases same
    · exact .inr ⟨fun es same counters => no (first es same counters).1, by
        simp [guard, Term.false, Erlang.erlang.«=:=/2»]⟩

theorem pairs_enc (es : Entries) :
    pairs es = Term.list ((enc es).map fun e => .tuple #[e.1, e.2]) := by
  simp [pairs, enc, Function.comp_def]

theorem Counters.perm {es fs : Entries} (counters : Counters es) (perm : fs.Perm es) :
    Counters fs := fun e mem => counters e (perm.mem_iff.mp mem)

/-- Whole sketches: valid exactly when they are good. -/
theorem valid_cases {size total error : Nat} {entries : List (Term × Term)}
    (distinct : Distinct entries) :
    (∃ es : Entries, entries = enc es ∧ Good size es total error ∧
      «valid?/1» (sketch size entries total error) = .ok Term.true) ∨
      ((∀ es : Entries, entries = enc es → ¬ Good size es total error) ∧
        «valid?/1» (sketch size entries total error) = .ok Term.false) := by
  have length := map_size_raw distinct
  have perm := enumerate_raw distinct
  have listed : Erlang.maps.«to_list/1» (.map entries) =
      .ok (Term.list ((Term.mapEntries entries).map fun e => .tuple #[e.1, e.2])) := rfl
  have product : ((size : Int) + 1) * error = (((size + 1) * error : Nat) : Int) := by
    rw [Int.natCast_mul]; rfl
  have two : (2 : Int) * size = ((2 * size : Nat) : Int) := by omega
  by_cases some : 1 ≤ size
  case neg =>
    refine .inr ⟨fun es _ good => some good.some, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, show ¬ (1 : Int) ≤ size by omega]
  by_cases most : size ≤ 65535
  case neg =>
    refine .inr ⟨fun es _ good => most good.most, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, show (1 : Int) ≤ size by omega, show ¬ (size : Int) ≤ 65535 by omega]
  by_cases few : entries.length ≤ 2 * size
  case neg =>
    refine .inr ⟨fun es same good => few ?_, ?_⟩
    · have := good.few; rw [same]; simpa [enc] using this
    · unfold «valid?/1»
      simp [Term.getMapKeys, show (1 : Int) ≤ size by omega, show (size : Int) ≤ 65535 by omega,
        length, show ¬ (entries.length : Int) ≤ 2 * size by omega]
  by_cases under : total ≤ 72057594037927935
  case neg =>
    refine .inr ⟨fun es _ good => under good.under, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, show (1 : Int) ≤ size by omega, show (size : Int) ≤ 65535 by omega,
      length, show (entries.length : Int) ≤ 2 * size by omega,
      show ¬ (total : Int) ≤ 72057594037927935 by omega]
  have checks : «valid?/1» (sketch size entries total error) = (do
      let summed ← «sum/2» (Term.list ((Term.mapEntries entries).map fun e => .tuple #[e.1, e.2]))
        (.integer (((size + 1) * error : Nat) : Int))
      match summed with
      | .atom "error" => pure (.atom "false")
      | summed => Erlang.erlang.«=</2» summed (.integer total)) := by
    unfold «valid?/1»
    simp only [Term.getMapKeys]
    simp [-Int.natCast_mul, -Int.natCast_add, show (1 : Int) ≤ size by omega,
      show (size : Int) ≤ 65535 by omega, length, show (entries.length : Int) ≤ 2 * size by omega,
      show (total : Int) ≤ 72057594037927935 by omega, listed, product]
    rfl
  rw [checks]
  rcases sum_cases (Term.mapEntries entries) ((size + 1) * error) with
    ⟨fs, equal, counters, summed⟩ | ⟨none, failed⟩
  · obtain ⟨es, same, perm'⟩ := perm_enc (equal ▸ perm.symm)
    have total_same := sum_perm perm'
    by_cases share : sum es + (size + 1) * error ≤ total
    · refine .inl ⟨es, same, ⟨some, most, distinct_enc.mp (same ▸ distinct),
        counters.perm perm', by have := few; rw [same] at this; simpa [enc] using this, share,
        under⟩, ?_⟩
      rw [summed]
      simp only [bind, Except.bind, Erlang.erlang.«=</2_integers»]
      rw [ite_eq_left (by omega)]
    · refine .inr ⟨fun es' same' good => ?_, ?_⟩
      · have : es' = es := enc_inj (same'.symm.trans same)
        exact share (this ▸ good.share)
      · rw [summed]
        simp only [bind, Except.bind, Erlang.erlang.«=</2_integers»]
        rw [ite_eq_right (by omega)]
  · refine .inr ⟨fun es same good => ?_, by rw [failed]; rfl⟩
    obtain ⟨fs, equal, perm'⟩ := perm_enc (same ▸ perm)
    exact none fs (same ▸ equal) (good.counters.perm perm')

theorem valid_of_good {size total error : Nat} {es : Entries} (good : Good size es total error) :
    «valid?/1» (sketch size (enc es) total error) = .ok Term.true := by
  rcases valid_cases (size := size) (total := total) (error := error)
    (distinct_enc.mpr good.distinct) with ⟨_, _, _, valid⟩ | ⟨none, _⟩
  · exact valid
  · exact absurd good (none es rfl)

theorem canonical_distinct {entries : List (Term × Term)}
    (canonical : (Term.map entries).Canonical) : Distinct entries := by
  cases canonical with
  | map _ sorted _ _ => exact sorted.imp fun {a b} lt same => by unfold Same at same; rw [lt] at same; cases same

theorem good_of_valid {size counts total error : Term} (canonical : counts.Canonical)
    (valid : «valid?/1» (.map [(.atom "__struct__", .atom "Elixir.Probably.MisraGries"),
      (.atom "size", size), (.atom "counts", counts), (.atom "total", total),
      (.atom "error", error)]) = .ok Term.true) :
    ∃ (n : Nat) (es : Entries) (t e : Nat), size = .integer n ∧ counts = .map (enc es) ∧
      total = .integer t ∧ error = .integer e ∧ Good n es t e := by
  have shape : ∃ (n t : Int) (e : Nat) (entries : List (Term × Term)), size = .integer n ∧
      1 ≤ n ∧ counts = .map entries ∧ total = .integer t ∧ error = .integer e ∧
      (0 ≤ t ∨ ∃ s : Nat, (s : Int) ≤ t) := by
    unfold «valid?/1» at valid
    cases size <;> simp [Term.getMapKeys] at valid
    rename_i n
    by_cases some : 1 ≤ n
    case neg => simp [some] at valid
    by_cases most : n ≤ 65535
    case neg => simp [some, most] at valid
    cases counts <;> simp [some, most] at valid
    rename_i entries
    have distinct := canonical_distinct canonical
    rw [map_size_raw distinct] at valid
    by_cases few : (entries.length : Int) ≤ 2 * n
    case neg => simp [few] at valid
    cases total <;> simp [few] at valid
    rename_i t
    by_cases under : t ≤ 72057594037927935
    case neg => simp [under] at valid
    cases error <;> simp [under] at valid
    rename_i e
    by_cases low : 0 ≤ e
    case neg => simp [low] at valid
    obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ m : Nat, e = m := ⟨e.toNat, by omega⟩
    refine ⟨m, t, e, entries, rfl, some, rfl, rfl, rfl, ?_⟩
    have product : ((m : Int) + 1) * e = (((m + 1) * e : Nat) : Int) := by
      rw [Int.natCast_mul]; rfl
    have listed : Erlang.maps.«to_list/1» (.map entries) =
        .ok (Term.list ((Term.mapEntries entries).map fun e => .tuple #[e.1, e.2])) := rfl
    simp only [low, ite_true, listed, bind, Except.bind, product] at valid
    rcases sum_cases (Term.mapEntries entries) ((m + 1) * e) with
      ⟨fs, _, _, summed⟩ | ⟨_, failed⟩
    · rw [summed] at valid
      refine .inr ⟨(m + 1) * e + sum fs, ?_⟩
      apply Classical.byContradiction
      intro above
      simp [-Int.natCast_mul, -Int.natCast_add] at valid
      exact above valid
    · rw [failed] at valid; simp at valid
  obtain ⟨n, t, e, entries, rfl, some, rfl, rfl, rfl, natural⟩ := shape
  obtain ⟨n, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ m : Nat, t = m := ⟨t.toNat, by rcases natural with _ | ⟨s, _⟩ <;> omega⟩
  rcases valid_cases (size := n) (total := t) (error := e) (canonical_distinct canonical) with
    ⟨es, rfl, good, _⟩ | ⟨_, invalid⟩
  · exact ⟨n, es, t, e, rfl, rfl, rfl, rfl, good⟩
  · rw [invalid] at valid; simp at valid

end MisraGriesProof
