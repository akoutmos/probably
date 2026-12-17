module

public import PeelLemmas
public import Elixir.Probably.IBLTLawsTest

@[expose] public section

namespace Elixir.Probably.IBLTLawsTest
open Lynx EntriesProof IBLTProof

/-! What the preconditions of the laws give. -/

theorem differences_valid {d : Term} (valid : «differences?/1» d = .ok Term.true) :
    ∃ n : Nat, d = .integer n ∧ 1 ≤ n ∧ n ≤ 1000000 := by
  unfold «differences?/1» at valid
  cases d <;> simp at valid
  rename_i n
  by_cases some : 1 ≤ n
  case neg => simp [some] at valid
  by_cases most : n ≤ 1000000
  case neg => simp [some, most] at valid
  exact ⟨n.toNat, by rw [Int.toNat_of_nonneg (by omega)], by omega, by omega⟩

theorem item_valid {t : Term} (valid : «item?/1» t = .ok Term.true) : Item t := by
  unfold «item?/1» at valid
  split at valid
  · rename_i n
    by_cases low : -9223372036854775808 ≤ n
    case neg => simp [low] at valid
    by_cases high : n < 9223372036854775808
    case neg => simp [low, high] at valid
    exact .inl ⟨n, rfl, low, high⟩
  · rename_i bytes aligned
    obtain ⟨⟨bytes⟩⟩ := bytes
    have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
    by_cases short : bytes.length ≤ 255
    · exact .inr ⟨bytes, rfl, short⟩
    · simp [size, show ¬ (bytes.length : Int) ≤ 255 by omega] at valid
  · simp at valid

theorem items_valid {xs : Term} (valid : «items?/1» xs = .ok Term.true) :
    ∃ items : List Term, xs = Term.list items ∧ ∀ item ∈ items, Item item := by
  induction xs using «items?/1».induct with
  | case1 head tail ih =>
    rw [«items?/1».eq_def] at valid
    obtain ⟨first, rest⟩ := (Except.andAlso_eq_true _ _ _).mp valid
    obtain ⟨items, rfl, all⟩ := ih rest
    refine ⟨head :: items, rfl, fun item mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact item_valid first
    · exact all item mem
  | case2 => exact ⟨[], rfl, fun _ mem => (by cases mem)⟩
  | case3 xs notCons notNil =>
    rw [«items?/1».eq_def] at valid
    split at valid <;> simp_all

theorem table_eq (width cells : Term) : «table/2» width cells = .ok (struct width cells) := rfl

theorem table_of {width cells : Term} (canonical : cells.Canonical)
    (valid : «table?/2» width cells = .ok Term.true) : ∃ (w : Nat) (es : List (Term × Term))
      (content : Content), width = .integer w ∧ cells = .map es ∧ Good w es content :=
  good_of_valid canonical valid

/-- Tables with the same content are equal. -/
theorem tables_equal {width : Nat} {es fs : List (Term × Term)} {a b : Content}
    (left : Good width es a) (right : Good width fs b) (like : Like a b) :
    Erlang.erlang.«=:=/2» (table width es) (table width fs) = .ok Term.true := by
  simp [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide, same_table left right like]

theorem _root_.IBLTProof.Good.empty {width : Nat} {es : List (Term × Term)} {content : Content}
    (good : Good width es content) : Good width [] none := ⟨good.some, good.most, Holds.empty _⟩

theorem add_returns (width : Nat) (es : List (Term × Term)) (x : Term) :
    Elixir.Probably.IBLT.«add/2» (table width es) x =
      Elixir.Probably.IBLT.«change/3» (table width es) x (.integer 1) := by
  unfold Elixir.Probably.IBLT.«add/2»; simp [Term.getMapKeys]

theorem remove_returns (width : Nat) (es : List (Term × Term)) (x : Term) :
    Elixir.Probably.IBLT.«remove/2» (table width es) x =
      Elixir.Probably.IBLT.«change/3» (table width es) x (.integer (-1)) := by
  unfold Elixir.Probably.IBLT.«remove/2»; simp [Term.getMapKeys]

/-! Tables of lists. -/

theorem from_list_returns {d width : Nat}
    (made : Elixir.Probably.IBLT.«new/1» (.integer d) = .ok (table width []))
    (good : Good width [] none) {xs : List Term} (all : ∀ x ∈ xs, Item x) :
    ∃ es, «from_list/2» (.integer d) (Term.list xs) = .ok (table width es) ∧
      Good width es (total width xs) := by
  obtain ⟨es, added, good'⟩ := add_all_returns xs good all
  refine ⟨es, ?_, good'.some, good'.most, good'.holds.like (.of_eq fun p => zero_add _)⟩
  unfold «from_list/2»
  rw [made, ok_bind]; exact added

theorem append_returns (xs ys : List Term) :
    Erlang.erlang.«++/2» (Term.list xs) (Term.list ys) = .ok (Term.list (xs ++ ys)) := by simp

theorem All.append {xs ys : List Term} (left : ∀ x ∈ xs, Item x) (right : ∀ y ∈ ys, Item y) :
    ∀ x ∈ xs ++ ys, Item x := fun x mem =>
  (List.mem_append.mp mem).elim (left x) (right x)

/-! Contents are numbers, so adding and subtracting them works as it does for those. -/

theorem shared_gone (a b c : Cell) :
    (a.add b).add ((a.add c).times (-1)) = b.add (c.times (-1)) := by
  simp only [Cell.add, Cell.times, Cell.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem self_gone (a : Cell) : a.add (a.times (-1)) = zero := by
  simp only [Cell.add, Cell.times, zero, Cell.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem added_gone (a b : Cell) : (a.add b).add (b.times (-1)) = a := by
  simp only [Cell.add, Cell.times]
  obtain ⟨x, y, z⟩ := a
  simp only [Cell.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem cancel_one (c d : Cell) : ((c.add (d.times 1)).add (d.times (-1))) = c := by
  rw [times_one]; exact added_gone c d

/-! Rebuilding a table from an answer. -/

theorem rebuild_returns {width : Nat} (fs : Found) : ∀ {es : List (Term × Term)}
    {content : Content}, Good width es content → (∀ f ∈ fs, Item f.1) →
      ∃ es', «rebuild/2» (table width es) (Term.list (fs.map pair)) = .ok (table width es') ∧
        Good width es' (content.add (accounted width fs)) := by
  induction fs with
  | nil =>
    intro es content good _
    exact ⟨es, by rw [«rebuild/2».eq_def]; rfl, good.some, good.most,
      good.holds.like (.of_eq fun p => (add_zero _).symm)⟩
  | cons f fs ih =>
    intro es content good all
    obtain ⟨es₁, changed, good₁⟩ := change_returns good (all f List.mem_cons_self) f.2
    obtain ⟨es₂, rest, good₂⟩ := ih good₁ fun g mem => all g (List.mem_cons_of_mem _ mem)
    refine ⟨es₂, ?_, good₂.some, good₂.most, good₂.holds.like (.of_eq (content_assoc _ _ _))⟩
    rw [List.map_cons, show ∀ ts : List Term, Term.list (pair f :: ts) =
      .cons (.tuple #[f.1, .integer f.2]) (Term.list ts) from fun _ => rfl, «rebuild/2».eq_def]
    simp only [changed, ok_bind, rest]

end Elixir.Probably.IBLTLawsTest
