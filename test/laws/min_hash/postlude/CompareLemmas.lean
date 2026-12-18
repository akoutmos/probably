module

public import MinHashLemmas
public import FractionLemmas

@[expose] public section

namespace MinHashProof
open Lynx BlocksProof

/-! Counting over numbers from zero. -/

/-- `f 0 + f 1 + ...`, for the numbers below `n`. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total f n + f n

theorem total_congr {f g : Nat → Nat} (n : Nat) (same : ∀ i < n, f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih fun i lt => same i (by omega), same n (by omega)]

theorem total_add (f : Nat → Nat) (a b : Nat) :
    total f (a + b) = total f a + total (fun i => f (a + i)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, total, total, ih]; omega

theorem total_front (f : Nat → Nat) (n : Nat) :
    total f (n + 1) = f 0 + total (fun i => f (i + 1)) n := by
  rw [Nat.add_comm, total_add]
  have : (fun i => f (1 + i)) = fun i => f (i + 1) := by funext i; rw [Nat.add_comm]
  rw [this]; simp [total]

/-- Counting in rows is counting through. -/
theorem total_rows (f : Nat → Nat) (a : Nat) :
    total f (a * 16) = total (fun i => total (fun j => f (i * 16 + j)) 16) a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.succ_mul, total_add, ih]; rfl

theorem total_le {f g : Nat → Nat} (under : ∀ i, f i ≤ g i) (n : Nat) : total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := under n; rw [total, total]; omega

/-! Which slots count, given what two sketches have in them. -/

def used (x y : Nat) : Nat := if x = 0 ∧ y = 0 then 0 else 1
def same (x y : Nat) : Nat := if x = 0 ∧ y = 0 then 0 else if x = y then 1 else 0

theorem same_le (x y : Nat) : same x y ≤ used x y := by unfold same used; split <;> (try split) <;> omega
theorem used_le (x y : Nat) : used x y ≤ 1 := by unfold used; split <;> omega
theorem same_comm (x y : Nat) : same x y = same y x := by
  unfold same; simp only [And.comm, eq_comm]
theorem used_comm (x y : Nat) : used x y = used y x := by unfold used; simp only [And.comm]
theorem same_self (x : Nat) : same x x = used x x := by unfold same used; simp

/-- Counts over the `n` blocks from `first` on. -/
def count (c : Nat → Nat → Nat) (w v : Bits) (first n : Nat) : Nat :=
  total (fun i => total (fun j => c (w (first + i) j) (v (first + i) j)) 16) n

theorem count_add (c : Nat → Nat → Nat) (w v : Bits) (first a b : Nat) :
    count c w v first (a + b) = count c w v first a + count c w v (first + a) b := by
  unfold count
  rw [total_add]
  simp only [Nat.add_assoc]

theorem count_comm {c : Nat → Nat → Nat} (comm : ∀ x y, c x y = c y x) (w v : Bits)
    (first n : Nat) : count c v w first n = count c w v first n := by
  unfold count; simp only [comm (v _ _)]

/-! What the translated functions return. -/

open Elixir.Probably.Blocks

abbrev counts (s u : Nat) : Term := .tuple #[.integer s, .integer u]

theorem compare_words_returns (n : Nat) : ∀ (w v : Block) (s u : Nat),
    «compare_words/4» (Term.list (entries n fun j => .integer (w j : Nat)))
        (Term.list (entries n fun j => .integer (v j : Nat))) (.integer s) (.integer u) =
      .ok (counts (s + total (fun j => same (w j) (v j)) n)
        (u + total (fun j => used (w j) (v j)) n)) := by
  induction n with
  | zero => intro w v s u; rw [«compare_words/4».eq_def]; simp [entries, total]
  | succ n ih =>
    intro w v s u
    have rest := ih (fun j => w (j + 1)) fun j => v (j + 1)
    have more : ∀ x : Nat, (x : Int) + 1 = ((x + 1 : Nat) : Int) := by intro x; omega
    rw [total_front, total_front, «compare_words/4».eq_def]
    simp only [entries]
    by_cases none : w 0 = 0 ∧ v 0 = 0
    · simp only [none.1, none.2, Int.natCast_zero, Term.list] at rest ⊢
      rw [rest]
      simp [same, used]
    · split
      · rename_i eq1 eq2
        injection eq1 with h1 _
        injection eq2 with h2 _
        injection h1 with h1
        injection h2 with h2
        exact absurd ⟨by omega, by omega⟩ none
      · by_cases equal : w 0 = v 0
        · have nonzero : ¬ v 0 = 0 := fun z => none ⟨by omega, z⟩
          simp only [equal, Erlang.erlang.«=:=/2_self», more, Except.guard, Except.tryWith,
            Erlang.erlang.«+/2_integers», ok_bind, rest, Term.true]
          simp [same, used, nonzero, Nat.add_assoc]
        · have differ : ¬ ((v 0 : Nat) : Int) = (w 0 : Nat) := by omega
          simp only [Erlang.erlang.«=:=/2_integers», differ, ite_false, Except.guard,
            Except.tryWith, Term.false, more, Erlang.erlang.«+/2_integers», ok_bind, rest]
          simp [same, used, none, equal, Nat.add_assoc]

theorem compare_blocks_returns (w v : Bits) (n : Nat) : ∀ first s u : Nat,
    «compare_blocks/3» (Term.list (entries n fun i => block (w (first + i))))
        (Term.list (entries n fun i => block (v (first + i)))) (counts s u) =
      .ok (counts (s + count same w v first n) (u + count used w v first n)) := by
  induction n with
  | zero => intro first s u; rw [«compare_blocks/3».eq_def]; simp [entries, count, total]
  | succ n ih =>
    intro first s u
    have rest := ih (first + 1)
    have shifted : ∀ w : Bits, (fun i => block (w (first + 1 + i))) =
        fun i => block (w (first + (i + 1))) := by
      intro w; funext i; rw [show first + 1 + i = first + (i + 1) by omega]
    rw [shifted, shifted] at rest
    rw [show n + 1 = 1 + n by omega, count_add, count_add, show 1 + n = n + 1 by omega,
      «compare_blocks/3».eq_def]
    have cons : ∀ f : Nat → Term, entries (n + 1) f = f 0 :: entries n fun i => f (i + 1) :=
      fun _ => rfl
    have words : ∀ b : Block, Erlang.erlang.«tuple_to_list/1» (block b) =
        .ok (Term.list (entries 16 fun j => .integer (b j : Nat))) := fun _ => to_list_returns _ _
    have single : ∀ c, count c w v first 1 = total (fun j => c (w first j) (v first j)) 16 := by
      intro c
      show 0 + total (fun j => c (w (first + 0) j) (v (first + 0) j)) 16 = _
      rw [Nat.zero_add, Nat.add_zero]
    simp only [cons, Term.list, Nat.add_zero, words, ok_bind, compare_words_returns, rest, single,
      Nat.add_assoc]

theorem compare_nodes_returns (w v : Bits) (l : Nat)
    (below : ∀ first n s u : Nat, 1 ≤ n →
      «compare_node/4» (tree w l first n) (tree v l first n) (.integer (5 * l : Nat)) (counts s u) =
        .ok (counts (s + count same w v first n) (u + count used w v first n)))
    (m : Nat) : ∀ first n s u : Nat, 1 ≤ n → (n - 1) / 2 ^ (5 * (l + 1)) + 1 = m →
    «compare_nodes/4»
        (Term.list (entries m fun i => tree w l (first + i * 2 ^ (5 * (l + 1)))
          (min (2 ^ (5 * (l + 1))) (n - i * 2 ^ (5 * (l + 1))))))
        (Term.list (entries m fun i => tree v l (first + i * 2 ^ (5 * (l + 1)))
          (min (2 ^ (5 * (l + 1))) (n - i * 2 ^ (5 * (l + 1))))))
        (.integer (5 * (l + 1) : Nat)) (counts s u) =
      .ok (counts (s + count same w v first n) (u + count used w v first n)) := by
  have positive := Nat.two_pow_pos (5 * (l + 1))
  have step : ((5 * (l + 1) : Nat) : Int) - 5 = ((5 * l : Nat) : Int) := by omega
  generalize 2 ^ (5 * (l + 1)) = c at *
  induction m with
  | zero => intro first n s u _ number; exact absurd number (Nat.succ_ne_zero _)
  | succ m ih =>
    intro first n s u some number
    have one := below first (min c n) s u (by omega)
    rw [«compare_nodes/4».eq_def]
    simp only [entries, Nat.zero_mul, Nat.add_zero, Nat.sub_zero, Erlang.erlang.«-/2_integers»,
      ok_bind, step, one]
    cases m with
    | zero =>
      have short : n - 1 < c := by
        rcases Nat.lt_or_ge (n - 1) c with lt | ge
        · exact lt
        · have := Nat.div_pos ge positive; omega
      rw [«compare_nodes/4».eq_def, Nat.min_eq_right (by omega)]
      rfl
    | succ m =>
      have long : c ≤ n - 1 := by
        rcases Nat.lt_or_ge (n - 1) c with lt | ge
        · have := Nat.div_eq_of_lt lt; omega
        · exact ge
      have fewer : (n - c - 1) / c + 1 = m + 1 := by
        have := Nat.div_eq_sub_div positive long
        rw [show n - c - 1 = n - 1 - c by omega]
        omega
      have rest := ih (first + c) (n - c) (s + count same w v first c) (u + count used w v first c)
        (by omega) fewer
      have shifted : ∀ w : Bits,
          (fun i => tree w l (first + c + i * c) (min c (n - c - i * c))) =
            fun i => tree w l (first + (i + 1) * c) (min c (n - (i + 1) * c)) := by
        intro w
        funext i
        rw [Nat.succ_mul, Nat.sub_sub, show first + c + i * c = first + (i * c + c) by omega,
          Nat.add_comm c]
      rw [shifted, shifted] at rest
      rw [Nat.min_eq_left (by omega), rest, Nat.add_assoc, Nat.add_assoc, ← count_add,
        ← count_add, show c + (n - c) = n by omega]

theorem compare_node_returns (w v : Bits) (l : Nat) : ∀ first n s u : Nat, 1 ≤ n →
    «compare_node/4» (tree w l first n) (tree v l first n) (.integer (5 * l : Nat)) (counts s u) =
      .ok (counts (s + count same w v first n) (u + count used w v first n)) := by
  induction l with
  | zero =>
    intro first n s u _
    rw [«compare_node/4».eq_def]
    simp only [tree, Nat.mul_zero, Int.natCast_zero, to_list_returns, ok_bind,
      compare_blocks_returns w v n first s u]
  | succ l ih =>
    intro first n s u some
    rw [«compare_node/4».eq_def]
    split
    · rename_i zero; injection zero; omega
    · simp only [tree, to_list_returns, ok_bind]
      exact compare_nodes_returns w v l ih _ first n s u some rfl

theorem compare_returns {a : Nat} (size : Size a) (w v : Bits) :
    «compare/3» (tree w (level a) 0 a) (tree v (level a) 0 a) (.integer a) =
      .ok (counts (count same w v 0 a) (count used w v 0 a)) := by
  have compared := compare_node_returns w v (level a) 0 a 0 0 size.some
  simp only [Nat.zero_add] at compared
  simp only [«compare/3», shift_returns, ok_bind]
  exact compared

/-! The similarity that two counts give. -/

theorem count_part (w v : Bits) (a : Nat) : count same w v 0 a ≤ count used w v 0 a :=
  total_le (fun _ => total_le (fun _ => same_le _ _) _) _

theorem count_small (w v : Bits) {a : Nat} (size : Size a) : count used w v 0 a ≤ 2 ^ 53 := by
  have block : ∀ i, total (fun j => used (w (0 + i) j) (v (0 + i) j)) 16 ≤ 16 := by
    intro i
    have := total_le (f := fun j => used (w (0 + i) j) (v (0 + i) j)) (g := fun _ => 1)
      (fun _ => used_le _ _) 16
    exact Nat.le_trans this (by decide)
  have ones : ∀ n, total (fun _ => 16) n = 16 * n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [total, ih]; omega
  have := total_le block a
  rw [ones] at this
  have := size.most
  unfold count; omega

/-- The float for `s` out of `u`, which `similarity/2` gives. -/
def Share (s u : Nat) (q : Term.FiniteFloat) : Prop :=
  if s = u then q = one else Erlang.erlang.«//2» (.integer s) (.integer u) = .ok (.float q)

theorem share {s u : Nat} (part : s ≤ u) (small : u ≤ 2 ^ 53) :
    ∃ q : Term.FiniteFloat, Share s u q ∧ 0 ≤ q.toRat ∧ q.toRat ≤ 1 := by
  by_cases all : s = u
  · exact ⟨one, by simp [Share, all], by rw [one_is]; decide, by rw [one_is]; decide⟩
  · obtain ⟨q, divided, low, high⟩ := divide_returns (s := s) (u := u) (by omega) part small
    exact ⟨q, by simp [Share, all, divided], low, high⟩

open Elixir.Probably.MinHash

theorem similarity_returns {a : Nat} (size : Size a) (w v : Bits) {q : Term.FiniteFloat}
    (is : Share (count same w v 0 a) (count used w v 0 a) q) :
    «similarity/2» (sketch a w) (sketch a v) = .ok (.float q) := by
  have compared := compare_returns size w v
  generalize count same w v 0 a = s at *
  generalize count used w v 0 a = u at *
  unfold «similarity/2»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, size_of size, compared, Erlang.erlang.«and/2»]
  unfold Share at is
  by_cases all : s = u
  · subst all; simp at is; subst is; simp
  · have differ : ¬ (u : Int) = s := by omega
    simp only [all, ite_false] at is
    simp [differ, is]

end MinHashProof
