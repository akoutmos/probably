module

public import DrawLemmas
public import Elixir.Probably.Reservoir

@[expose] public section

namespace ReservoirProof
open Lynx KeptProof Elixir.Probably.Reservoir

/-! What a reservoir looks like, and when it is valid. -/

def enc (es : Draws) : Term := Term.list (es.map ent)

theorem enc_cons (e : Nat × Term) (es : Draws) : enc (e :: es) = .cons (ent e) (enc es) := rfl

/-- The struct `%Probably.Reservoir{}`, of which the count is that of its entries. -/
abbrev sketch (size total : Nat) (es : Draws) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Probably.Reservoir"), (.atom "size", .integer size),
    (.atom "total", .integer total), (.atom "count", .integer es.length),
    (.atom "entries", enc es)]

structure Good (size total : Nat) (es : Draws) : Prop where
  some : 1 ≤ size
  most : size ≤ 10000
  ranked : Ranked es
  few : es.length ≤ size
  seen : es.length ≤ total
  under : total ≤ 72057594037927935

theorem greater_returns (e f : Nat × Term) : Erlang.erlang.«>/2» (ent e) (ent f) =
    .ok (if ord e f = .gt then Term.true else Term.false) := by
  unfold Erlang.erlang.«>/2» ord
  cases h : Term.compare (Term.fuel (ent e) (ent f)) (ent e) (ent f) <;> simp [Ordering.isGT]

theorem less_returns (e f : Nat × Term) : Erlang.erlang.«</2» (ent e) (ent f) =
    .ok (if ord f e = .gt then Term.true else Term.false) := by
  rw [← greater_returns, Erlang.erlang.«>/2_eq»]

theorem at_least_returns (e f : Nat × Term) : Erlang.erlang.«>=/2» (ent e) (ent f) =
    .ok (if ord e f = .lt then Term.false else Term.true) := by
  unfold Erlang.erlang.«>=/2» ord
  cases h : Term.compare (Term.fuel (ent e) (ent f)) (ent e) (ent f) <;> simp [Ordering.isGE]

theorem length_returns (es : Draws) : Erlang.erlang.«length/1» (enc es) =
    .ok (.integer es.length) := by
  rw [enc, Erlang.erlang.«length/1_list», List.length_map]

/-- What guards check of a draw that should be one of `n`. -/
def drawGuard (n : Int) (e : Nat × Term) : Except Exception Term :=
  Except.andAlso (Erlang.erlang.«>/2» (.integer n) (.integer 0))
    (Except.andAlso (Erlang.erlang.«is_integer/1» (.integer e.1))
      (Except.andAlso (Erlang.erlang.«>=/2» (.integer e.1) (.integer 0))
        (Except.andAlso (Erlang.erlang.«</2» (.integer e.1) (.integer 288230376151711744))
          (itemGuard e.2))))

theorem descending_step (n : Int) (e : Nat × Term) (es : Draws) :
    «descending?/2» (enc (e :: es)) (.integer n) = Except.guard (drawGuard n e)
      (fun _ => Except.andAlso («below?/2» (enc es) (ent e)) (do
        let left ← Erlang.erlang.«-/2» (.integer n) (.integer 1)
        «descending?/2» (enc es) left) true) (fun _ => pure (.atom "false")) := by
  rw [enc_cons, «descending?/2».eq_def]
  simp only [drawGuard, itemGuard]

theorem draw_cases (n : Int) (e : Nat × Term) :
    ((0 < n ∧ Drawn e) ∧ drawGuard n e = .ok Term.true) ∨
      (¬ (0 < n ∧ Drawn e) ∧ drawGuard n e = .ok Term.false) := by
  by_cases more : 0 < n
  case neg =>
    have no : Erlang.erlang.«>/2» (.integer n) (.integer 0) = .ok Term.false := by simp [more]
    exact .inr ⟨fun good => more good.1, by rw [drawGuard, no, Term.false, Except.andAlso_false]⟩
  by_cases small : e.1 < 2 ^ 58
  case neg =>
    refine .inr ⟨fun good => small good.2.small, ?_⟩
    simp [drawGuard, more, show ¬ (e.1 : Int) < 288230376151711744 by omega]
  have small' : (e.1 : Int) < 288230376151711744 := by omega
  rcases item_cases e.2 with ⟨is, guard⟩ | ⟨no, guard⟩
  · exact .inl ⟨⟨more, small, is⟩, by simp [drawGuard, more, small', guard]⟩
  · exact .inr ⟨fun good => no good.2.item, by simp [drawGuard, more, small', guard]⟩

theorem below_returns (e : Nat × Term) (es : Draws) :
    ((∀ f ∈ es.head?, ord e f = .gt) ∧ «below?/2» (enc es) (ent e) = .ok Term.true) ∨
      ((¬ ∀ f ∈ es.head?, ord e f = .gt) ∧ «below?/2» (enc es) (ent e) = .ok Term.false) := by
  cases es with
  | nil => exact .inl ⟨by simp, by rw [«below?/2».eq_def]; rfl⟩
  | cons f es =>
    have : «below?/2» (enc (f :: es)) (ent e) = Erlang.erlang.«</2» (ent f) (ent e) := by
      rw [«below?/2».eq_def]; rfl
    rw [this, less_returns]
    by_cases above : ord e f = .gt
    · exact .inl ⟨by simp [above], by simp [above]⟩
    · exact .inr ⟨by simp [above], by simp [above]⟩

/-- Every draw is below the one before it, and there are as many as the count says. -/
theorem descending_returns (es : Draws) : ∀ n : Int,
    ((Ranked es ∧ n = es.length) ∧ «descending?/2» (enc es) (.integer n) = .ok Term.true) ∨
      (¬ (Ranked es ∧ n = es.length) ∧
        «descending?/2» (enc es) (.integer n) = .ok Term.false) := by
  induction es with
  | nil =>
    intro n
    rw [«descending?/2».eq_def]
    by_cases zero : n = 0
    · subst zero; exact .inl ⟨⟨Ranked.nil, rfl⟩, rfl⟩
    · refine .inr ⟨fun good => zero good.2, ?_⟩
      simp only [enc, List.map_nil, Term.list]
      split
      · rename_i same; injection same with same; exact absurd same zero
      · rfl
  | cons e es ih =>
    intro n
    rw [descending_step]
    rcases draw_cases n e with ⟨⟨more, drawn⟩, guard⟩ | ⟨no, guard⟩
    case inr =>
      refine .inr ⟨fun good => no ⟨?_, good.1.all e List.mem_cons_self⟩, by simp [guard]⟩
      have := good.2; simp only [List.length_cons] at this; omega
    rcases below_returns e es with ⟨above, returned⟩ | ⟨not, returned⟩
    case inr =>
      refine .inr ⟨fun good => not fun f mem => ?_, by simp [guard, returned]⟩
      cases es with
      | nil => cases mem
      | cons g es =>
        cases mem
        exact (List.pairwise_cons.mp good.1.desc).1 _ List.mem_cons_self
    rcases ih (n - 1) with ⟨⟨ranked, count⟩, rest⟩ | ⟨none, rest⟩
    · refine .inl ⟨⟨⟨?_, ?_⟩, by simp only [List.length_cons]; omega⟩,
        by simp [guard, returned, rest]⟩
      · intro f mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact drawn
        · exact ranked.all f mem
      · refine List.pairwise_cons.mpr ⟨fun f mem => ?_, ranked.desc⟩
        cases es with
        | nil => cases mem
        | cons g es =>
          have first := above g rfl
          rcases List.mem_cons.mp mem with rfl | mem
          · exact first
          · exact above_trans first ((List.pairwise_cons.mp ranked.desc).1 f mem)
    · refine .inr ⟨fun good => none ⟨good.1.tail, ?_⟩, by simp [guard, returned, rest]⟩
      have := good.2; simp only [List.length_cons] at this; omega

theorem valid_returns (size total : Nat) (es : Draws) :
    (Good size total es ∧ «valid?/1» (sketch size total es) = .ok Term.true) ∨
      (¬ Good size total es ∧ «valid?/1» (sketch size total es) = .ok Term.false) := by
  by_cases some : 1 ≤ size
  case neg =>
    refine .inr ⟨fun good => some good.some, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, show ¬ (1 : Int) ≤ size by omega]
  by_cases most : size ≤ 10000
  case neg =>
    refine .inr ⟨fun good => most good.most, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, show (1 : Int) ≤ size by omega, show ¬ (size : Int) ≤ 10000 by omega]
  by_cases under : total ≤ 72057594037927935
  case neg =>
    refine .inr ⟨fun good => under good.under, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, show (1 : Int) ≤ size by omega, show (size : Int) ≤ 10000 by omega,
      show ¬ (total : Int) ≤ 72057594037927935 by omega]
  by_cases few : es.length ≤ size
  case neg =>
    refine .inr ⟨fun good => few good.few, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, show (1 : Int) ≤ size by omega, show (size : Int) ≤ 10000 by omega,
      show (total : Int) ≤ 72057594037927935 by omega, show ¬ (es.length : Int) ≤ size by omega]
  by_cases seen : es.length ≤ total
  case neg =>
    refine .inr ⟨fun good => seen good.seen, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, show (1 : Int) ≤ size by omega, show (size : Int) ≤ 10000 by omega,
      show (total : Int) ≤ 72057594037927935 by omega, show (es.length : Int) ≤ size by omega,
      show ¬ (es.length : Int) ≤ total by omega]
  have checks : «valid?/1» (sketch size total es) =
      «descending?/2» (enc es) (.integer es.length) := by
    unfold «valid?/1»
    simp [Term.getMapKeys, show (1 : Int) ≤ size by omega, show (size : Int) ≤ 10000 by omega,
      show (total : Int) ≤ 72057594037927935 by omega, show (es.length : Int) ≤ size by omega,
      show (es.length : Int) ≤ total by omega]
  rw [checks]
  rcases descending_returns es es.length with ⟨⟨ranked, _⟩, returned⟩ | ⟨not, returned⟩
  · exact .inl ⟨⟨some, most, ranked, few, seen, under⟩, returned⟩
  · exact .inr ⟨fun good => not ⟨good.ranked, rfl⟩, returned⟩

theorem valid_of_good {size total : Nat} {es : Draws} (good : Good size total es) :
    «valid?/1» (sketch size total es) = .ok Term.true := by
  rcases valid_returns size total es with ⟨_, valid⟩ | ⟨bad, _⟩
  · exact valid
  · exact absurd good bad

theorem guard_true {check : Except Exception Term} {body other : Unit → Except Exception Term}
    (no : other () ≠ .ok Term.true) (returned : Except.guard check body other = .ok Term.true) :
    check = .ok Term.true ∧ body () = .ok Term.true := by
  cases check with
  | error e => cases e <;> first | exact absurd returned no | simp at returned
  | ok value =>
    rw [Except.guard_ok] at returned
    split at returned
    · exact ⟨rfl, returned⟩
    · exact absurd returned no

/-- Whatever descends is a list of draws. -/
theorem descending_shape (entries : Term) : ∀ {count : Term},
    «descending?/2» entries count = .ok Term.true →
      ∃ (es : Draws) (n : Int), entries = enc es ∧ count = .integer n := by
  induction entries with
  | cons head tail _ ih =>
    intro count valid
    rw [«descending?/2».eq_def] at valid
    simp only at valid
    split at valid
    · rename_i count _ _ random item _ same
      injection same with first rest
      subst first rest
      obtain ⟨checked, rest⟩ := guard_true (by simp [pure, Except.pure]) valid
      obtain ⟨positive, checked⟩ := (Except.andAlso_eq_true _ _ _).mp checked
      obtain ⟨whole, checked⟩ := (Except.andAlso_eq_true _ _ _).mp checked
      obtain ⟨natural, _⟩ := (Except.andAlso_eq_true _ _ _).mp checked
      obtain ⟨_, others⟩ := (Except.andAlso_eq_true _ _ _).mp rest
      obtain ⟨r, rfl⟩ : ∃ r : Int, random = .integer r := by
        cases random <;> simp [Erlang.erlang.«is_integer/1»] at whole ⊢
      have natural : 0 ≤ r := by
        apply Classical.byContradiction; intro negative; simp [negative] at natural
      obtain ⟨left, less, others⟩ := (Except.bind_eq_ok _ _ _).mp others
      obtain ⟨es, m, rfl, rfl⟩ := ih others
      refine ⟨(r.toNat, item) :: es, _, ?_, (Erlang.erlang.«-/2_integer_result» _ _ _).mp less⟩
      simp [enc_cons, ent, Int.toNat_of_nonneg natural]
    · simp [pure, Except.pure] at valid
  | nil =>
    intro count valid
    rw [«descending?/2».eq_def] at valid
    simp only at valid
    split at valid
    · exact ⟨[], 0, rfl, rfl⟩
    · simp [pure, Except.pure] at valid
  | _ =>
    intro count valid
    rw [«descending?/2».eq_def] at valid
    simp [pure, Except.pure] at valid

theorem good_of_valid {size total count entries : Term}
    (valid : «valid?/1» (.map [(.atom "__struct__", .atom "Elixir.Probably.Reservoir"),
      (.atom "size", size), (.atom "total", total), (.atom "count", count),
      (.atom "entries", entries)]) = .ok Term.true) :
    ∃ (n t : Nat) (es : Draws), size = .integer n ∧ total = .integer t ∧
      count = .integer es.length ∧ entries = enc es ∧ Good n t es := by
  have shape : ∃ (n t : Int) (c : Int) (es : Draws), size = .integer n ∧ 1 ≤ n ∧
      total = .integer t ∧ count = .integer c ∧ entries = enc es ∧ c ≤ t ∧ c = es.length := by
    unfold «valid?/1» at valid
    simp only [Term.getMapKeys] at valid
    cases size <;> simp at valid
    rename_i n
    by_cases some : 1 ≤ n
    case neg => simp [some] at valid
    by_cases most : n ≤ 10000
    case neg => simp [some, most] at valid
    cases total <;> simp [some, most] at valid
    rename_i t
    by_cases under : t ≤ 72057594037927935
    case neg => simp [under] at valid
    cases count <;> simp [under] at valid
    rename_i c
    by_cases few : c ≤ n
    case neg => simp [few] at valid
    by_cases seen : c ≤ t
    case neg => simp [few, seen] at valid
    simp [few, seen] at valid
    obtain ⟨es, _, rfl, _⟩ := descending_shape entries valid
    refine ⟨n, t, c, es, rfl, some, rfl, rfl, rfl, seen, ?_⟩
    rcases descending_returns es c with ⟨⟨_, same⟩, _⟩ | ⟨_, no⟩
    · exact same
    · rw [no] at valid; simp at valid
  obtain ⟨n, t, c, es, rfl, some, rfl, rfl, rfl, seen, rfl⟩ := shape
  obtain ⟨n, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ m : Nat, t = m := ⟨t.toNat, by omega⟩
  rcases valid_returns n t es with ⟨good, _⟩ | ⟨_, invalid⟩
  · exact ⟨n, t, es, rfl, rfl, rfl, rfl, good⟩
  · rw [show «valid?/1» _ = _ from invalid] at valid; simp at valid

end ReservoirProof
