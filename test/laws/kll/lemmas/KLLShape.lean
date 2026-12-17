module

public import LevelLemmas
public import Elixir.Probably.KLL

@[expose] public section

namespace KLLProof
open Lynx Elixir.Probably.KLL

/-! What a KLL sketch looks like, and when it is valid. -/

theorem ok_bind (value : Term) (next : Term → Except Lynx.Exception Term) :
    (Except.ok value >>= next) = next value := by
  simp only [bind, Except.bind]

/-- What comparing two terms returns. -/
theorem le_returns (a b : Term) : Erlang.erlang.«=</2» a b =
    .ok (if LE a b then Term.true else Term.false) := by
  unfold Erlang.erlang.«=</2»
  by_cases le : LE a b
  · have : (Term.compare (Term.fuel a b) a b).isLE = Bool.true := le
    rw [ite_eq_left le, ite_eq_left this]
  · have : ¬ (Term.compare (Term.fuel a b) a b).isLE = Bool.true := le
    rw [ite_eq_right le, ite_eq_right this]

theorem ge_returns (a b : Term) : Erlang.erlang.«>=/2» a b =
    .ok (if LE b a then Term.true else Term.false) := by
  rw [Erlang.erlang.«>=/2_eq», le_returns]

theorem le_trans {a b c : Term} (first : LE a b) (second : LE b c) : LE a c :=
  Term.sortLE_trans a b c first second

theorem le_refl (a : Term) : LE a a := by
  simp [LE, Term.sortLE, Ordering.isLE]

theorem not_le {a b : Term} (above : ¬ LE a b) : LE b a := by
  have := Term.sortLE_total a b
  unfold LE at *
  simpa [above] using this

theorem lt_returns (a b : Term) : Erlang.erlang.«</2» a b =
    .ok (if LE b a then Term.false else Term.true) := by
  have swap := Term.compare_swap b a
  unfold Erlang.erlang.«</2»
  by_cases le : LE b a
  · have here : (Term.compare (Term.fuel b a) b a).isLE = Bool.true := le
    rw [swap] at here
    rw [ite_eq_left le]
    cases order : Term.compare (Term.fuel a b) a b <;> simp [order, Ordering.isLT] at here ⊢
  · have here : ¬ (Term.compare (Term.fuel b a) b a).isLE = Bool.true := le
    rw [swap] at here
    rw [ite_eq_right le]
    cases order : Term.compare (Term.fuel a b) a b <;> simp [order, Ordering.isLT] at here ⊢

theorem gt_returns (a b : Term) : Erlang.erlang.«>/2» a b =
    .ok (if LE a b then Term.false else Term.true) := by
  rw [Erlang.erlang.«>/2_eq», lt_returns]

/-! Items. -/

/-- A float, or an integer of at most 64 bits. -/
def IsItem (t : Term) : Prop :=
  (∃ f, t = .float f) ∨
    ∃ n : Int, t = .integer n ∧ -9223372036854775808 ≤ n ∧ n < 9223372036854775808

/-- What guards check of an item. -/
def itemGuard (t : Term) : Except Exception Term :=
  Except.orElse (Erlang.erlang.«is_float/1» t)
    (Except.andAlso (Erlang.erlang.«is_integer/1» t)
      (Except.andAlso (Erlang.erlang.«>=/2» t (.integer (-9223372036854775808)))
        (Erlang.erlang.«</2» t (.integer 9223372036854775808))))

theorem item_cases (t : Term) :
    (IsItem t ∧ itemGuard t = .ok Term.true) ∨ (¬ IsItem t ∧ itemGuard t = .ok Term.false) := by
  cases t with
  | float f => exact .inl ⟨.inl ⟨f, rfl⟩, rfl⟩
  | integer n =>
    by_cases low : -9223372036854775808 ≤ n
    · by_cases high : n < 9223372036854775808
      · exact .inl ⟨.inr ⟨n, rfl, low, high⟩, by simp [itemGuard, low, high]⟩
      · refine .inr ⟨?_, by simp [itemGuard, low, high]⟩
        rintro (⟨_, same⟩ | ⟨m, same, _, under⟩)
        · cases same
        · injection same with same; omega
    · refine .inr ⟨?_, by simp [itemGuard, low]⟩
      rintro (⟨_, same⟩ | ⟨m, same, above, _⟩)
      · cases same
      · injection same with same; omega
  | _ =>
    refine .inr ⟨?_, rfl⟩
    rintro (⟨_, same⟩ | ⟨_, same, _⟩) <;> cases same

theorem item_of_guard {t : Term} (passed : itemGuard t = .ok Term.true) : IsItem t := by
  rcases item_cases t with ⟨is, _⟩ | ⟨_, no⟩
  · exact is
  · rw [no] at passed; simp at passed

theorem guard_of_item {t : Term} (is : IsItem t) : itemGuard t = .ok Term.true := by
  rcases item_cases t with ⟨_, passed⟩ | ⟨no, _⟩
  · exact passed
  · exact absurd is no

theorem IsItem.canonical {t : Term} (is : IsItem t) : t.Canonical := by
  rcases is with ⟨f, rfl⟩ | ⟨n, rfl, _⟩
  · exact .float _
  · exact .integer _

/-! Levels, as Elixir has them, and their capacities. -/

def enc (ls : Levels) : Term := Term.list (ls.map Term.list)

theorem enc_cons (l : List Term) (ls : Levels) : enc (l :: ls) = .cons (Term.list l) (enc ls) := rfl

/-- The number of items the lowest levels are meant for. -/
def least (size : Nat) : Nat := 2 * (size / 8)

def shrink : Levels → Nat → Nat → List Nat → List Nat
  | _ :: ls, capacity, least, cs =>
    shrink ls (max (2 * capacity / 3) least) least (capacity :: cs)
  | [], _, _, cs => cs

def capacities (size : Nat) (ls : Levels) : List Nat := shrink ls size (least size) []

def numbers (cs : List Nat) : Term := Term.list (cs.map fun c => .integer (c : Nat))

/-- How many items fit. -/
def limit (size : Nat) (ls : Levels) : Nat := (capacities size ls).sum

theorem length_returns (l : List Term) :
    Erlang.erlang.«length/1» (Term.list l) = .ok (.integer l.length) :=
  Erlang.erlang.«length/1_list» l

theorem least_returns (size : Nat) : «least/1» (.integer size) = .ok (.integer (least size)) := by
  have quotient := Erlang.erlang.«div/2_nonneg» (size : Int) 8 (by omega) (by decide)
  unfold «least/1» least
  simp only [quotient, ok_bind, Erlang.erlang.«*/2_integers»]
  rfl

theorem shrink_returns (ls : Levels) : ∀ (capacity least : Nat) (cs : List Nat),
    «shrink/4» (enc ls) (.integer capacity) (.integer least) (numbers cs) =
      .ok (numbers (shrink ls capacity least cs)) := by
  induction ls with
  | nil => intro capacity least cs; rw [«shrink/4».eq_def]; rfl
  | cons l ls ih =>
    intro capacity least cs
    have quotient := Erlang.erlang.«div/2_nonneg» (2 * (capacity : Int)) 3 (by omega) (by decide)
    have next : max (2 * (capacity : Int) / 3) least =
        ((max (2 * capacity / 3) least : Nat) : Int) := by omega
    rw [enc_cons, «shrink/4».eq_def]
    simp only [Erlang.erlang.«*/2_integers», ok_bind, quotient, Erlang.erlang.«max/2_integers»,
      next]
    exact ih _ _ (capacity :: cs)

theorem capacities_returns (size : Nat) (ls : Levels) :
    «capacities/2» (.integer size) (enc ls) = .ok (numbers (capacities size ls)) := by
  unfold «capacities/2»
  rw [least_returns, ok_bind]
  exact shrink_returns ls size (least size) []

theorem sum_returns (cs : List Nat) : «sum/1» (numbers cs) = .ok (.integer cs.sum) := by
  induction cs with
  | nil => rw [«sum/1».eq_def]; rfl
  | cons c cs ih =>
    rw [«sum/1».eq_def]
    simp only [numbers, List.map_cons, Term.list] at ih ⊢
    simp only [ih, ok_bind, Erlang.erlang.«+/2_integers», List.sum_cons]
    congr 2

theorem held_returns (ls : Levels) : «held/1» (enc ls) = .ok (.integer (held ls)) := by
  induction ls with
  | nil => rw [«held/1».eq_def]; rfl
  | cons l ls ih =>
    rw [enc_cons, «held/1».eq_def]
    simp only [length_returns, ih, ok_bind, Erlang.erlang.«+/2_integers», held]
    congr 2

theorem weight_returns (ls : Levels) : ∀ w : Nat,
    «weight/2» (enc ls) (.integer w) = .ok (.integer (weight w ls)) := by
  induction ls with
  | nil => intro w; rw [«weight/2».eq_def]; rfl
  | cons l ls ih =>
    intro w
    have twice : (2 : Int) * w = ((2 * w : Nat) : Int) := by omega
    rw [enc_cons, «weight/2».eq_def]
    simp only [length_returns, ok_bind, Erlang.erlang.«*/2_integers», twice, ih,
      Erlang.erlang.«+/2_integers», weight]
    congr 2

theorem moved_returns (ls : Levels) : ∀ w t : Nat,
    «moved/3» (enc ls) (.integer w) (.integer t) = .ok (.integer (moved w t ls)) := by
  induction ls with
  | nil => intro w t; rw [«moved/3».eq_def]; rfl
  | cons l ls ih =>
    intro w t
    have twice : (2 : Int) * w = ((2 * w : Nat) : Int) := by omega
    have more : (t : Int) + 1 = ((t + 1 : Nat) : Int) := by omega
    rw [enc_cons, «moved/3».eq_def]
    simp only [length_returns, ok_bind, Erlang.erlang.«*/2_integers», twice, more,
      Erlang.erlang.«+/2_integers», ih, moved]
    congr 2

/-! Validity. -/

/-- An item between the lowest and the highest. -/
def Between (low high x : Term) : Prop := IsItem x ∧ LE low x ∧ LE x high

theorem items_returns (low high : Term) (l : List Term) :
    ((∀ x ∈ l, Between low high x) ∧ «items?/3» (Term.list l) low high = .ok Term.true) ∨
      ((¬ ∀ x ∈ l, Between low high x) ∧
        «items?/3» (Term.list l) low high = .ok Term.false) := by
  induction l with
  | nil => exact .inl ⟨by simp, by rw [«items?/3».eq_def]; rfl⟩
  | cons x l ih =>
    have step : «items?/3» (Term.list (x :: l)) low high = Except.guard
        (Except.tryWith (do
          let passed ← Except.andAlso (itemGuard x)
            (Except.andAlso (Erlang.erlang.«>=/2» x low) (Erlang.erlang.«=</2» x high))
          Erlang.erlang.«=:=/2» passed (.atom "true"))
          (fun value => pure value) (fun _ => pure (.atom "false")))
        (fun _ => «items?/3» (Term.list l) low high) (fun _ => pure (.atom "false")) := by
      rw [show Term.list (x :: l) = .cons x (Term.list l) from rfl, «items?/3».eq_def]
      simp only [itemGuard]
    have same : Erlang.erlang.«=:=/2» (.atom "false") (.atom "true") = .ok (.atom "false") := by
      simp [Erlang.erlang.«=:=/2»]
    rw [step, ge_returns, le_returns]
    by_cases good : Between low high x
    · obtain ⟨is, above, below⟩ := good
      have passed := guard_of_item is
      rcases ih with ⟨all, rest⟩ | ⟨none, rest⟩
      · refine .inl ⟨fun y mem => ?_, by simp [passed, above, below, rest]⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨is, above, below⟩
        · exact all y mem
      · exact .inr ⟨fun all => none fun y mem => all y (List.mem_cons_of_mem _ mem),
          by simp [passed, above, below, rest]⟩
    · refine .inr ⟨fun all => good (all x List.mem_cons_self), ?_⟩
      rcases item_cases x with ⟨is, passed⟩ | ⟨_, failed⟩
      · by_cases above : LE low x
        · have below : ¬ LE x high := fun below => good ⟨is, above, below⟩
          simp [passed, above, below, same]
        · simp [passed, above, same]
      · simp [failed, same]

theorem levels_step (low high : Term) (l : List Term) (ls : Levels) (more : l = [] ∨ ls ≠ []) :
    «levels?/3» (enc (l :: ls)) low high = Except.andAlso («items?/3» (Term.list l) low high)
      («levels?/3» (enc ls) low high) Bool.true := by
  rw [enc_cons, «levels?/3».eq_def]
  cases l with
  | nil => cases ls <;> rfl
  | cons x l =>
    cases ls with
    | nil => simp at more
    | cons k ls => rfl

theorem levels_returns (low high : Term) (ls : Levels) :
    ((Topped ls ∧ Within (Between low high) ls) ∧
      «levels?/3» (enc ls) low high = .ok Term.true) ∨
      (¬ (Topped ls ∧ Within (Between low high) ls) ∧
        «levels?/3» (enc ls) low high = .ok Term.false) := by
  induction ls with
  | nil => exact .inr ⟨fun good => good.1, by rw [«levels?/3».eq_def]; rfl⟩
  | cons l ls ih =>
    by_cases last : l ≠ [] ∧ ls = []
    · obtain ⟨some, rfl⟩ := last
      have step : «levels?/3» (enc [l]) low high = «items?/3» (Term.list l) low high := by
        rw [enc_cons, «levels?/3».eq_def]
        cases l with
        | nil => exact absurd rfl some
        | cons x l => rfl
      rw [step]
      rcases items_returns low high l with ⟨all, returned⟩ | ⟨none, returned⟩
      · refine .inl ⟨⟨some, fun k mem => ?_⟩, returned⟩
        rw [List.mem_singleton.mp mem]; exact all
      · exact .inr ⟨fun good => none (good.2 l List.mem_cons_self), returned⟩
    · have more : l = [] ∨ ls ≠ [] := by
        by_cases none : l = []
        · exact .inl none
        · exact .inr fun empty => last ⟨none, empty⟩
      rw [levels_step low high l ls more]
      have split : Topped (l :: ls) ↔ Topped ls := by
        cases ls with
        | nil =>
          constructor
          · intro topped
            rcases more with rfl | more
            · exact absurd rfl topped
            · exact absurd rfl more
          · intro none; cases none
        | cons k ls => exact Iff.rfl
      rcases items_returns low high l with ⟨all, returned⟩ | ⟨none, returned⟩
      · rcases ih with ⟨⟨topped, within⟩, rest⟩ | ⟨no, rest⟩
        · refine .inl ⟨⟨split.mpr topped, fun k mem => ?_⟩, by simp [returned, rest]⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · exact all
          · exact within k mem
        · exact .inr ⟨fun good => no ⟨split.mp good.1, fun k mem =>
            good.2 k (List.mem_cons_of_mem _ mem)⟩, by simp [returned, rest]⟩
      · exact .inr ⟨fun good => none (good.2 l List.mem_cons_self), by simp [returned]⟩

end KLLProof
