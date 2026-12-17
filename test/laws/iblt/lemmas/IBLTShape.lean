module

public import CellLemmas
public import Elixir.Probably.IBLT

@[expose] public section

namespace IBLTProof
open Lynx EntriesProof Elixir.Probably.IBLT

/-! What a table looks like, and when it is valid. -/

theorem halfSum_is : (298071770112995961573151208344229170644601737337276531396496563516926682882509294098861283775988647754107661515896577528576973012815971674721783232351791980182391108442359327818977685941944642761840340771341311496242999227211127173102594134991029165424082907109264216152479229258236337660599961788218064373097020015194093906827353480656426394023880457320259986719591094111378008712332410615490808081055881486685596139454455470515573522777869253417127364258562406378395291590587381057668913848885536296538279480926968101984845429726700309248685383000934158608672074535819384315198430419239202590733449660873839145366806740439828736770048 : Int) = halfSum := by
  unfold halfSum
  decide +kernel

/-- The struct `%Probably.IBLT{}`. -/
abbrev struct (width cells : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Probably.IBLT"), (.atom "width", width),
    (.atom "cells", cells)]

/-- A valid table, and what is in it. -/
structure Good (width : Nat) (entries : List (Term × Term)) (content : Content) : Prop where
  some : 1 ≤ width
  most : width ≤ 375016
  holds : Holds (4 * width) entries content

abbrev table (width : Nat) (entries : List (Term × Term)) : Term :=
  struct (.integer width) (.map entries)

/-- What is checked of an entry. -/
def Fits (size : Nat) (e : Term × Term) : Prop :=
  ∃ (p : Nat) (c : Cell), e = (.integer p, term c) ∧ p < size ∧ c ≠ zero ∧ c.Small

def entryGuard (place count check sum : Term) (size : Nat) : Except Exception Term :=
  Except.andAlso (Erlang.erlang.«is_integer/1» place)
    (Except.andAlso (Erlang.erlang.«>=/2» place (.integer 0))
      (Except.andAlso (Erlang.erlang.«</2» place (.integer size))
        (Except.andAlso (Erlang.erlang.«is_integer/1» count)
          (Except.andAlso (Erlang.erlang.«>=/2» count (.integer (-36028797018963968)))
            (Except.andAlso (Erlang.erlang.«</2» count (.integer 36028797018963968))
              (Except.andAlso (Erlang.erlang.«is_integer/1» check)
                (Except.andAlso (Erlang.erlang.«>=/2» check (.integer (-36028797018963968)))
                  (Except.andAlso (Erlang.erlang.«</2» check (.integer 36028797018963968))
                    (Except.andAlso (Erlang.erlang.«is_integer/1» sum)
                      (Except.andAlso (Erlang.erlang.«>=/2» sum (.integer (-halfSum)))
                        (Erlang.erlang.«</2» sum (.integer halfSum))))))))))))

theorem entry_cases (p c k s : Term) (size : Nat) :
    ((∃ (q : Nat) (a : Cell), p = .integer q ∧ .tuple #[c, k, s] = term a ∧ q < size ∧ a.Small) ∧
      entryGuard p c k s size = .ok Term.true) ∨
    ((¬ ∃ (q : Nat) (a : Cell), p = .integer q ∧ .tuple #[c, k, s] = term a ∧ q < size ∧ a.Small) ∧
      entryGuard p c k s size = .ok Term.false) := by
  have bounds : ∀ (t : Term) (h : Int), (∃ n, t = .integer n ∧ -h ≤ n ∧ n < h) ∨
      ((¬ ∃ n, t = .integer n ∧ -h ≤ n ∧ n < h) ∧ ∀ rest : Except Exception Term,
        Except.andAlso (Erlang.erlang.«is_integer/1» t)
          (Except.andAlso (Erlang.erlang.«>=/2» t (.integer (-h)))
            (Except.andAlso (Erlang.erlang.«</2» t (.integer h)) rest)) = .ok Term.false ∧
        Except.andAlso (Erlang.erlang.«is_integer/1» t)
          (Except.andAlso (Erlang.erlang.«>=/2» t (.integer (-h)))
            (Erlang.erlang.«</2» t (.integer h))) = .ok Term.false) := by
    intro t h
    cases t with
    | integer n =>
      by_cases low : -h ≤ n
      · by_cases high : n < h
        · exact .inl ⟨n, rfl, low, high⟩
        · refine .inr ⟨?_, fun rest => by simp [low, high]⟩
          rintro ⟨m, same, _, under⟩; injection same with same; omega
      · refine .inr ⟨?_, fun rest => by simp [low]⟩
        rintro ⟨m, same, above, _⟩; injection same with same; omega
    | _ => exact .inr ⟨(by rintro ⟨_, same, _⟩; cases same), fun rest => ⟨rfl, rfl⟩⟩
  have place : (∃ q : Nat, p = .integer q ∧ q < size) ∨ ((¬ ∃ q : Nat, p = .integer q ∧ q < size) ∧
      ∀ rest : Except Exception Term, Except.andAlso (Erlang.erlang.«is_integer/1» p)
        (Except.andAlso (Erlang.erlang.«>=/2» p (.integer 0))
          (Except.andAlso (Erlang.erlang.«</2» p (.integer size)) rest)) = .ok Term.false) := by
    cases p with
    | integer n =>
      by_cases low : 0 ≤ n
      · by_cases high : n < size
        · exact .inl ⟨n.toNat, by rw [Int.toNat_of_nonneg low], by omega⟩
        · refine .inr ⟨?_, fun rest => by simp [low, high]⟩
          rintro ⟨m, same, under⟩; injection same with same; omega
      · refine .inr ⟨?_, fun rest => by simp [low]⟩
        rintro ⟨m, same, _⟩; injection same with same; omega
    | _ => exact .inr ⟨(by rintro ⟨_, same, _⟩; cases same), fun rest => rfl⟩
  have parts : ∀ {a : Cell}, .tuple #[c, k, s] = term a →
      c = .integer a.count ∧ k = .integer a.check ∧ s = .integer a.sum := by
    intro a same; simpa [term] using same
  unfold entryGuard
  rcases place with ⟨q, rfl, under⟩ | ⟨no, failed⟩
  case inr => exact .inr ⟨fun ⟨q, a, same, _, under, _⟩ => no ⟨q, same, under⟩, failed _⟩
  have under' : (q : Int) < size := by omega
  rcases bounds c half with ⟨n, rfl, l1, h1⟩ | ⟨no, failed⟩
  case inr =>
    refine .inr ⟨fun ⟨_, a, _, same, _, small⟩ => no ⟨_, (parts same).1, small.1⟩, ?_⟩
    simp only [half] at failed
    simp [under', failed]
  rcases bounds k half with ⟨m, rfl, l2, h2⟩ | ⟨no, failed⟩
  case inr =>
    refine .inr ⟨fun ⟨_, a, _, same, _, small⟩ => no ⟨_, (parts same).2.1, small.2.1⟩, ?_⟩
    simp only [half] at failed
    simp [under', l1, h1, failed]
  rcases bounds s halfSum with ⟨v, rfl, l3, h3⟩ | ⟨no, failed⟩
  case inr =>
    refine .inr ⟨fun ⟨_, a, _, same, _, small⟩ => no ⟨_, (parts same).2.2, small.2.2⟩, ?_⟩
    have failed := (failed (.ok Term.true)).2
    simp only [half] at l1 h1 l2 h2
    have whole : ∀ n : Int, Erlang.erlang.«is_integer/1» (.integer n) = .ok (.atom "true") :=
      fun _ => rfl
    simp only [whole, Erlang.erlang.«>=/2_integers»,
      Erlang.erlang.«</2_integers», Int.natCast_nonneg, under', l1, h1, l2, h2, ite_true,
      Term.true, Except.andAlso_true, failed]
  exact .inl ⟨⟨q, ⟨n, m, v⟩, rfl, rfl, under, ⟨l1, h1⟩, ⟨l2, h2⟩, ⟨l3, h3⟩⟩,
    by simp [under', l1, h1, l2, h2, l3, h3]⟩

/-- Entries as lists of two-tuples. -/
abbrev pairs (es : List (Term × Term)) : Term := Term.list (es.map fun e => .tuple #[e.1, e.2])

theorem cells_step (size : Nat) (p c k s : Term) (es : List (Term × Term))
    (some : Term.tuple #[c, k, s] ≠ term zero) :
    «cells?/2» (pairs ((p, .tuple #[c, k, s]) :: es)) (.integer size) =
      Except.guard (entryGuard p c k s size) (fun _ => «cells?/2» (pairs es) (.integer size))
        (fun _ => pure (.atom "false")) := by
  rw [show pairs ((p, .tuple #[c, k, s]) :: es) =
    .cons (.tuple #[p, .tuple #[c, k, s]]) (pairs es) from rfl, «cells?/2».eq_def]
  split
  · rename_i same
    injection same with same _
    simp at same
    obtain ⟨_, rfl, rfl, rfl⟩ := same
    exact absurd rfl some
  · simp only [entryGuard, ← halfSum_is]

theorem cells_returns (size : Nat) (es : List (Term × Term)) :
    ((∀ e ∈ es, Fits size e) ∧ «cells?/2» (pairs es) (.integer size) = .ok Term.true) ∨
    ((¬ ∀ e ∈ es, Fits size e) ∧ «cells?/2» (pairs es) (.integer size) = .ok Term.false) := by
  induction es with
  | nil => exact .inl ⟨by simp, by rw [«cells?/2».eq_def]; rfl⟩
  | cons e es ih =>
    obtain ⟨p, t⟩ := e
    by_cases nothing : t = term zero
    · subst nothing
      refine .inr ⟨fun all => ?_, by rw [«cells?/2».eq_def]; rfl⟩
      obtain ⟨q, c, same, _, some, _⟩ := all _ List.mem_cons_self
      injection same with _ same
      exact some (term_inj (a := c) (b := zero) same.symm)
    by_cases shaped : ∃ c k s, t = .tuple #[c, k, s]
    · obtain ⟨c, k, s, rfl⟩ := shaped
      rw [cells_step size p c k s es nothing]
      rcases entry_cases p c k s size with ⟨⟨q, a, rfl, same, under, small⟩, passed⟩ | ⟨no, failed⟩
      · have some : a ≠ zero := by rintro rfl; exact nothing same
        rcases ih with ⟨all, rest⟩ | ⟨none, rest⟩
        · refine .inl ⟨fun e mem => ?_, by simp [passed, rest]⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨q, a, by rw [same], under, some, small⟩
          · exact all e mem
        · exact .inr ⟨fun all => none fun e mem => all e (List.mem_cons_of_mem _ mem),
            by simp [passed, rest]⟩
      · refine .inr ⟨fun all => ?_, by simp [failed]⟩
        obtain ⟨q, a, same, under, _, small⟩ := all _ List.mem_cons_self
        injection same with first second
        exact no ⟨q, a, first, second, under, small⟩
    · refine .inr ⟨fun all => ?_, ?_⟩
      · obtain ⟨q, a, same, _⟩ := all _ List.mem_cons_self
        injection same with _ second
        exact shaped ⟨_, _, _, second⟩
      · rw [show pairs ((p, t) :: es) = .cons (.tuple #[p, t]) (pairs es) from rfl,
          «cells?/2».eq_def]
        split
        · rename_i same
          injection same with same _
          simp at same
          exact absurd same.2 nothing
        · simp only
          split
          · rename_i same
            injection same with same _
            simp at same
            exact absurd ⟨_, _, _, same.2⟩ shaped
          · rfl

theorem table_valid {width : Nat} {es : List (Term × Term)} (distinct : Distinct es) :
    ((∃ content, Good width es content) ∧ «valid?/1» (table width es) = .ok Term.true) ∨
    ((¬ ∃ content, Good width es content) ∧ «valid?/1» (table width es) = .ok Term.false) := by
  have listed : Erlang.maps.«to_list/1» (.map es) = .ok (pairs (Term.mapEntries es)) := rfl
  have perm := enumerate_raw distinct
  have four : (4 : Int) * width = ((4 * width : Nat) : Int) := by omega
  by_cases some : 1 ≤ width
  case neg =>
    refine .inr ⟨fun ⟨_, good⟩ => some good.some, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, show ¬ (1 : Int) ≤ width by omega]
  by_cases most : width ≤ 375016
  case neg =>
    refine .inr ⟨fun ⟨_, good⟩ => most good.most, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, show (1 : Int) ≤ width by omega, show ¬ (width : Int) ≤ 375016 by omega]
  have checks : «valid?/1» (table width es) =
      «cells?/2» (pairs (Term.mapEntries es)) (.integer (4 * width : Nat)) := by
    unfold «valid?/1»
    simp only [Term.getMapKeys]
    simp [-Int.natCast_mul, show (1 : Int) ≤ width by omega,
      show (width : Int) ≤ 375016 by omega, listed, four]
  rw [checks]
  rcases cells_returns (4 * width) (Term.mapEntries es) with ⟨all, returned⟩ | ⟨none, returned⟩
  · refine .inl ⟨⟨fun p => ?_, some, most, distinct, fun e mem => all e (perm.mem_iff.mpr mem), ?_⟩,
      returned⟩
    · exact match Term.mapLookup es (.integer p) with
        | Option.some (.tuple ⟨[.integer c, .integer k, .integer s]⟩) => ⟨c, k, s⟩
        | _ => zero
    · intro p
      cases found : Term.mapLookup es (.integer p) with
      | none => simp [wrapped_zero]
      | some v =>
        rw [lookup_raw] at found
        obtain ⟨e, mem, _, rfl⟩ := find_mem found
        obtain ⟨_, c, rfl, _, some, small⟩ := all e (perm.mem_iff.mpr mem)
        have same : (⟨c.count, c.check, c.sum⟩ : Cell) = c := rfl
        simp [same, small_wrapped small, some]
  · refine .inr ⟨fun ⟨content, good⟩ => none fun e mem => ?_, returned⟩
    exact good.holds.typed e (perm.mem_iff.mp mem)

theorem valid_of_good {width : Nat} {es : List (Term × Term)} {content : Content}
    (good : Good width es content) : «valid?/1» (table width es) = .ok Term.true := by
  rcases table_valid (width := width) good.holds.distinct with ⟨_, valid⟩ | ⟨no, _⟩
  · exact valid
  · exact absurd ⟨content, good⟩ no

theorem canonical_distinct {entries : List (Term × Term)}
    (canonical : (Term.map entries).Canonical) : Distinct entries := by
  cases canonical with
  | map _ sorted _ _ =>
    exact sorted.imp fun {a b} lt same => by unfold Same at same; rw [lt] at same; cases same

theorem good_of_valid {width cells : Term} (canonical : cells.Canonical)
    (valid : «valid?/1» (struct width cells) = .ok Term.true) : ∃ (w : Nat)
      (es : List (Term × Term)) (content : Content), width = .integer w ∧ cells = .map es ∧
        Good w es content := by
  have shape : ∃ (w : Nat) (es : List (Term × Term)), width = .integer w ∧ cells = .map es := by
    unfold «valid?/1» at valid
    simp only [Term.getMapKeys] at valid
    cases width <;> simp at valid
    rename_i w
    by_cases some : 1 ≤ w
    case neg => simp [some] at valid
    by_cases most : w ≤ 375016
    case neg => simp [some, most] at valid
    cases cells <;> simp [some, most] at valid
    rename_i es
    exact ⟨w.toNat, es, by rw [Int.toNat_of_nonneg (by omega)], rfl⟩
  obtain ⟨w, es, rfl, rfl⟩ := shape
  rcases table_valid (width := w) (canonical_distinct canonical) with ⟨⟨content, good⟩, _⟩ | ⟨_, no⟩
  · exact ⟨w, es, content, rfl, rfl, good⟩
  · rw [show «valid?/1» _ = _ from no] at valid; simp at valid

/-- Tables with the same content are the same. -/
theorem same_table {width : Nat} {es fs : List (Term × Term)} {a b : Content}
    (left : Good width es a) (right : Good width fs b) (like : Like a b) :
    Same (table width es) (table width fs) := by
  have inner := left.holds.same right.holds like
  refine Term.map_compareExact_eq_of_lookup _ _ fun q => ?_
  simp only [Term.mapLookup_cons, Term.mapLookup_nil]
  split
  · exact .some (Term.compareExact_self _)
  split
  · exact .some (Term.compareExact_self _)
  split
  · exact .some inner
  · exact .none

end IBLTProof
