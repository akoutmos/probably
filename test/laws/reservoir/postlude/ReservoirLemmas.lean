module

public import ReservoirShape
public import Lynx.Modules.Erlang.lists

@[expose] public section

namespace ReservoirProof
open Lynx KeptProof Elixir.Probably.Reservoir

/-! What the translated functions return. -/

theorem ok_bind (value : Term) (next : Term → Except Lynx.Exception Term) :
    (Except.ok value >>= next) = next value := by
  simp only [bind, Except.bind]

/-- Totals stop at the maximum. -/
def cap (n : Nat) : Nat := min n 72057594037927935

theorem add_up_returns (a b : Nat) :
    «add_up/2» (.integer a) (.integer b) = .ok (.integer (cap (a + b) : Nat)) := by
  unfold «add_up/2» cap
  simp only [Erlang.erlang.«+/2_integers», ok_bind, Erlang.erlang.«min/2_integers»]
  congr 2; omega

theorem same_returns {e f : Nat × Term} (is : Drawn e) (it : Drawn f) :
    Erlang.erlang.«=:=/2» (ent f) (ent e) =
      .ok (if ord e f = .eq then Term.true else Term.false) := by
  by_cases same : ord e f = .eq
  · have := (ord_eq is it).mp same; subst this
    simp [ord_self, Erlang.erlang.«=:=/2_self»]
  · rw [ite_eq_right same]
    have apart : ent f ≠ ent e := fun equal => same ((ord_eq is it).mpr (by
      injection equal with equal
      injection equal with equal
      injection equal with first equal
      injection equal with second _
      injection first with first
      exact Prod.ext (by omega) second.symm))
    have canonical : ∀ {d : Nat × Term}, Drawn d → (ent d).Canonical := fun drawn =>
      .tuple _ fun x mem => by
        simp at mem
        rcases mem with rfl | rfl
        · exact .integer _
        · exact drawn.item.canonical
    have : ¬ Term.compareExact (Term.fuel (ent f) (ent e)) (ent f) (ent e) = .eq := fun equal =>
      apart (Term.eq_of_canonical (canonical it) (canonical is) equal)
    simp [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide, this]

theorem join_returns : ∀ {es fs : Draws}, All es → All fs →
    «join/2» (enc es) (enc fs) = .ok (enc (join es fs)) := by
  intro es fs
  induction es, fs using join.induct with
  | case1 fs =>
    intro _ _
    rw [«join/2».eq_def]
    cases fs <;> simp [enc, join]
  | case2 e es =>
    intro _ _
    rw [«join/2».eq_def]
    simp [enc, join]
  | case3 e es f fs above ih =>
    intro allE allF
    rw [join, above, enc_cons, «join/2».eq_def, enc_cons]
    simp only [greater_returns, above, ite_true, Except.guard_ok, Term.true]
    rw [← enc_cons, ih allE.tail allF]
    rfl
  | case4 e es f fs same ih =>
    intro allE allF
    have returned := same_returns (allE e List.mem_cons_self) (allF f List.mem_cons_self)
    rw [join, same, enc_cons, «join/2».eq_def, enc_cons]
    simp only [greater_returns, same, returned, ite_true, Except.guard_ok, Term.true]
    rw [ih allE.tail allF.tail]
    rfl
  | case5 e es f fs below ih =>
    intro allE allF
    have returned := same_returns (allE e List.mem_cons_self) (allF f List.mem_cons_self)
    rw [join, below, enc_cons, «join/2».eq_def, enc_cons]
    simp [greater_returns, below, returned]
    rw [← enc_cons, ih allE allF.tail]
    rfl

theorem lowest_returns (es : Draws) : ∀ n : Int,
    «lowest/2» (enc es) (.integer n) = .ok (enc (es.drop n.toNat)) := by
  induction es with
  | nil => intro n; rw [«lowest/2».eq_def]; simp [enc]
  | cons e es ih =>
    intro n
    rw [enc_cons, «lowest/2».eq_def]
    by_cases more : 0 < n
    · have step : n.toNat = (n - 1).toNat + 1 := by omega
      have rest := ih (n - 1)
      rw [step, List.drop_succ_cons]
      simp only [Erlang.erlang.«>/2_integers», more, ite_true, Except.guard_ok, Term.true,
        Erlang.erlang.«-/2_integers», ok_bind, rest]
    · have none : n.toNat = 0 := by omega
      rw [none, List.drop_zero, enc_cons]
      simp only [Erlang.erlang.«>/2_integers», more, ite_false, Except.guard_ok, Term.false]
      rfl

theorem made_returns {size total : Nat} (es : Draws) :
    «made/3» (.integer size) (.integer total) (enc es) =
      .ok (sketch size total (lowest size es)) := by
  have excess : ((es.length : Int) - size).toNat = es.length - size := by omega
  unfold «made/3»
  simp only [length_returns, ok_bind, Erlang.erlang.«-/2_integers», lowest_returns, excess]
  rfl

theorem good_lowest {size total : Nat} {es : Draws} (some : 1 ≤ size) (most : size ≤ 10000)
    (ranked : Ranked es) (seen : min size es.length ≤ total) (under : total ≤ 72057594037927935) :
    Good size total (lowest size es) :=
  ⟨some, most, ranked.lowest size, by rw [lowest_length]; omega, by rw [lowest_length]; omega,
    under⟩

theorem size_guard {size : Nat} (some : 1 ≤ size) (most : size ≤ 10000) :
    (1 : Int) ≤ size ∧ (size : Int) ≤ 10000 := by omega

theorem merge_returns {size t u : Nat} {es fs : Draws} (goodE : Good size t es)
    (goodF : Good size u fs) :
    «merge/2» (sketch size t es) (sketch size u fs) =
      .ok (sketch size (cap (t + u)) (lowest size (join es fs))) ∧
    Good size (cap (t + u)) (lowest size (join es fs)) := by
  obtain ⟨low, high⟩ := size_guard goodE.some goodE.most
  constructor
  · unfold «merge/2»
    simp only [Term.getMapKeys]
    simp [low, high, add_up_returns, join_returns goodE.ranked.all goodF.ranked.all, made_returns,
      Erlang.erlang.«and/2»]
  · refine good_lowest goodE.some goodE.most (goodE.ranked.join goodF.ranked) ?_ (by
      unfold cap; omega)
    have := (join_length goodE.ranked goodF.ranked).2
    have := goodE.seen
    have := goodF.seen
    have := goodE.most
    unfold cap; omega

theorem add_returns {size total : Nat} {es : Draws} (good : Good size total es)
    {d : Nat × Term} (drawn : Drawn d) :
    «add_random/3» (sketch size total es) d.2 (.integer d.1) =
      .ok (sketch size (cap (total + 1)) (lowest size (join es [d]))) ∧
    Good size (cap (total + 1)) (lowest size (join es [d])) := by
  obtain ⟨low, high⟩ := size_guard good.some good.most
  have small : (d.1 : Int) < 288230376151711744 := by have := drawn.small; omega
  obtain ⟨number, item⟩ := d
  constructor
  · have capped := add_up_returns total 1
    simp only [Int.cast_ofNat_Int] at capped
    have joined := join_returns good.ranked.all (Ranked.one drawn).all
    have made := made_returns (size := size) (total := cap (total + 1)) (join es [(number, item)])
    have one : enc [(number, item)] = .cons (.tuple #[.integer number, item]) .nil := rfl
    rw [one] at joined
    -- Whether it is too high to get in, which joining would find out too.
    have refused : ∀ (f : Nat × Term) (fs : Draws), es = f :: fs → es.length = size →
        ord (number, item) f ≠ .lt → lowest size (join es [(number, item)]) = es := by
      intro f fs same full above
      subst same
      have ranked := good.ranked
      have order := ord_swap f (number, item)
      cases compared : ord (number, item) f with
      | lt => exact absurd compared above
      | eq =>
        rw [compared] at order
        rw [join, order]
        simp only [Ordering.swap, join_nil]
        have := (ord_eq drawn (ranked.all f List.mem_cons_self)).mp compared
        subst this
        exact lowest_few (by omega)
      | gt =>
        rw [compared] at order
        rw [join, order]
        simp only [Ordering.swap, join_nil]
        rw [lowest_cons (by omega), lowest_few (by omega)]
    -- What happens after the guards.
    have step : «add_random/3» (sketch size total es) item (.integer number) =
        match enc es with
        | .cons highest _ => Except.guard
          (Except.andAlso (Erlang.erlang.«==/2» (.integer es.length) (.integer size))
            (Erlang.erlang.«>=/2» (ent (number, item)) highest))
          (fun _ => .ok (sketch size (cap (total + 1)) es))
          (fun _ => .ok (sketch size (cap (total + 1)) (lowest size (join es [(number, item)]))))
        | _ => .ok (sketch size (cap (total + 1)) (lowest size (join es [(number, item)]))) := by
      unfold «add_random/3»
      simp only [Term.getMapKeys]
      rcases drawn.item with ⟨n, same, low', high'⟩ | ⟨bytes, same, short⟩ <;>
        simp only at same <;> subst same
      · simp [-Int.natCast_add, low, high, small, Except.orElse, low', high', capped, joined, made]
        cases es <;> rfl
      · have bytes' : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
        simp [-Int.natCast_add, low, high, small, Except.orElse, bytes',
          show (bytes.length : Int) ≤ 65535 by omega, capped, joined, made]
        cases es <;> rfl
    rw [step]
    cases es with
    | nil => rfl
    | cons e es =>
      rw [enc_cons]
      simp only [at_least_returns]
      by_cases full : (e :: es).length = size
      · by_cases above : ord (number, item) e = .lt
        · simp [above]
        · simp [above, refused e es rfl full above, full]
      · have : ¬ (es.length : Int) + 1 = size := by
          simp only [List.length_cons] at full; omega
        simp [this]
  · refine good_lowest good.some good.most (good.ranked.join (Ranked.one drawn)) ?_ (by
      unfold cap; omega)
    have := (join_length good.ranked (Ranked.one drawn)).2
    have := good.seen
    have := good.most
    simp only [List.length_singleton] at *
    unfold cap; omega

theorem sample_returns (size total : Nat) (es : Draws) :
    «sample/1» (sketch size total es) = .ok (Term.list (es.reverse.map Prod.snd)) := by
  have listed : ∀ (es : Draws) (items : List Term), «items/2» (enc es) (Term.list items) =
      .ok (Term.list (es.reverse.map Prod.snd ++ items)) := by
    intro es
    induction es with
    | nil => intro items; rw [«items/2».eq_def]; rfl
    | cons e es ih =>
      intro items
      rw [enc_cons, «items/2».eq_def]
      simp only [show Term.cons e.2 (Term.list items) = Term.list (e.2 :: items) from rfl, ih]
      simp
  have all := listed es []
  rw [List.append_nil] at all
  unfold «sample/1»
  simp only [Term.getMapKeys]
  simpa using all

theorem total_returns (size total : Nat) (es : Draws) :
    «total/1» (sketch size total es) = .ok (.integer total) := by
  unfold «total/1»
  simp [Term.getMapKeys]

theorem new_returns {size : Nat} (some : 1 ≤ size) (most : size ≤ 10000) :
    «new/1» (.integer size) = .ok (sketch size 0 []) ∧ Good size 0 [] := by
  obtain ⟨low, high⟩ := size_guard some most
  refine ⟨?_, some, most, Ranked.nil, by simp, by simp, by simp⟩
  unfold «new/1»
  simp [low, high]
  rfl

end ReservoirProof
