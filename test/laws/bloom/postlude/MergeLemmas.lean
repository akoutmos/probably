module

public import BloomLemmas

@[expose] public section

namespace BloomProof
open Lynx Elixir.Probably.Bloom

/-! Tuples as lists, which is how merging and checking go through them. -/

/-- The entries of `tuple n f`. -/
def entries : Nat → (Nat → Term) → List Term
  | 0, _ => []
  | n + 1, f => f 0 :: entries n fun i => f (i + 1)

theorem toList_tuple (n : Nat) : ∀ f : Nat → Term,
    (Array.ofFn (n := n) fun i => f i).toList = entries n f := by
  induction n with
  | zero => intro f; simp [entries]
  | succ n ih =>
    intro f
    have rest := ih fun i => f (i + 1)
    simp only [Array.toList_ofFn] at rest ⊢
    rw [List.ofFn_succ, entries, ← rest]
    rfl

theorem to_list_returns (n : Nat) (f : Nat → Term) :
    Erlang.erlang.«tuple_to_list/1» (tuple n f) = .ok (Term.list (entries n f)) := by
  simp only [Erlang.erlang.«tuple_to_list/1», tuple, toList_tuple]

theorem to_tuple_returns {n : Nat} (f : Nat → Term) (small : n < 16777216) :
    Erlang.erlang.«list_to_tuple/1» (Term.list (entries n f)) = .ok (tuple n f) := by
  rw [← toList_tuple]
  simp [Erlang.erlang.«list_to_tuple/1», tuple, small]

/-! Merging. -/

theorem merge_words_returns (n : Nat) : ∀ w v : Block,
    «merge_words/2» (Term.list (entries n fun j => .integer (w j : Nat)))
        (Term.list (entries n fun j => .integer (v j : Nat))) =
      .ok (Term.list (entries n fun j => .integer (orBlock w v j : Nat))) := by
  induction n with
  | zero => intro w v; rw [«merge_words/2».eq_def]; simp [entries]
  | succ n ih =>
    intro w v
    have rest := ih (fun j => w (j + 1)) fun j => v (j + 1)
    rw [«merge_words/2».eq_def]
    simp only [entries, bor_returns, ok_bind, rest]
    rfl

theorem merge_block_returns (w v : Block) :
    «merge_block/2» (block w) (block v) = .ok (block (orBlock w v)) := by
  unfold «merge_block/2» block
  simp only [to_list_returns, ok_bind, merge_words_returns]
  exact to_tuple_returns _ (by decide)

theorem merge_nodes_returns {shift : Nat} (n : Nat) : ∀ f g r : Nat → Term,
    (∀ i < n, (if shift = 0 then «merge_block/2» (f i) (g i)
      else «merge_node/3» (f i) (g i) (.integer ((shift : Int) - 5))) = .ok (r i)) →
    «merge_nodes/3» (Term.list (entries n f)) (Term.list (entries n g)) (.integer shift) =
      .ok (Term.list (entries n r)) := by
  induction n with
  | zero => intro f g r _; rw [«merge_nodes/3».eq_def]; simp [entries]
  | succ n ih =>
    intro f g r merged
    have first := merged 0 (by omega)
    have rest := ih _ _ _ fun i lt => merged (i + 1) (by omega)
    rw [«merge_nodes/3».eq_def]
    by_cases zero : shift = 0
    · subst zero
      simp only [ite_true] at first
      simp only [entries, Int.natCast_zero] at rest ⊢
      simp only [first, rest, ok_bind]
      rfl
    · simp only [zero, ite_false] at first
      simp only [entries]
      split
      · rename_i eq; injection eq; omega
      · rename_i eq1 eq2 _
        injection eq1 with h1 t1
        injection eq2 with h2 t2
        subst h1 t1 h2 t2
        simp only [Erlang.erlang.«-/2_integers», ok_bind, first, rest]
        rfl
      · rename_i eq _; cases eq
      · rename_i other _ _
        exact (other _ _ _ _ rfl rfl).elim

theorem children_small {l n : Nat} (most : n ≤ 2 ^ (5 * (l + 2))) :
    (n - 1) / 2 ^ (5 * (l + 1)) + 1 < 16777216 := by
  have wide : 2 ^ (5 * (l + 2)) = 2 ^ (5 * (l + 1)) * 32 := by
    rw [show 5 * (l + 2) = 5 * (l + 1) + 5 by omega, Nat.pow_add]
  have positive := Nat.two_pow_pos (5 * (l + 1))
  have : (n - 1) / 2 ^ (5 * (l + 1)) ≤ 32 := Nat.div_le_of_le_mul (by omega)
  omega

theorem merge_node_returns (w v : Bits) (l : Nat) : ∀ first n : Nat, n ≤ 2 ^ (5 * (l + 1)) →
    «merge_node/3» (tree w l first n) (tree v l first n) (.integer (5 * l : Nat)) =
      .ok (tree (orBits w v) l first n) := by
  induction l with
  | zero =>
    intro first n most
    rw [«merge_node/3».eq_def]
    have merged := merge_nodes_returns (shift := 0) n _ _ _
      fun i _ => merge_block_returns (w (first + i)) (v (first + i))
    simp only [tree, to_list_returns, ok_bind, Nat.mul_zero, merged]
    exact to_tuple_returns _ (by simp at most; omega)
  | succ l ih =>
    intro first n most
    have step : ((5 * (l + 1) : Nat) : Int) - 5 = ((5 * l : Nat) : Int) := by omega
    have merged := merge_nodes_returns (shift := 5 * (l + 1)) ((n - 1) / 2 ^ (5 * (l + 1)) + 1) _ _ _
      fun i _ => by
        rw [ite_eq_right (by omega), step]
        exact ih (first + i * 2 ^ (5 * (l + 1))) (min (2 ^ (5 * (l + 1))) (n - i * 2 ^ (5 * (l + 1))))
          (Nat.min_le_left _ _)
    rw [«merge_node/3».eq_def]
    simp only [tree, to_list_returns, ok_bind, merged]
    exact to_tuple_returns _ (children_small most)

theorem merge_returns {n k : Nat} (size : Size n k) (w v : Bits) :
    «merge/2» (filter n k w) (filter n k v) = .ok (filter n k (orBits w v)) := by
  obtain ⟨some, most, one, many⟩ := size
  have merged := merge_node_returns w v (level n) 0 n (level_fits most)
  unfold «merge/2»
  simp [Term.getMapKeys, show (1 : Int) ≤ n by omega, show (n : Int) ≤ 33554432 by omega,
    show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega, shift_returns, merged,
    Erlang.erlang.«and/2», -Int.natCast_mul]

end BloomProof
