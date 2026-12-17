module

public import BlocksValid

@[expose] public section

namespace BlocksProof
open Lynx Elixir.Probably.Blocks

/-! Reading and replacing a block. -/

/-- Which child holds a block, and which of its blocks that is. -/
theorem descend (index l n : Nat) (within : index % 2 ^ (5 * (l + 2)) < n) :
    let c := 2 ^ (5 * (l + 1))
    let r := index % 2 ^ (5 * (l + 2))
    let i := index / c % 32
    i = r / c ∧ index % c = r % c ∧ i < (n - 1) / c + 1 ∧ index % c < min c (n - i * c) ∧
      i * c + index % c = r := by
  intro c r i
  have positive : 0 < c := Nat.two_pow_pos _
  have wide : 2 ^ (5 * (l + 2)) = c * 32 := by
    show 2 ^ (5 * (l + 2)) = 2 ^ (5 * (l + 1)) * 32
    rw [show 5 * (l + 2) = 5 * (l + 1) + 5 by omega, Nat.pow_add]
  have child : i = r / c := by
    show index / c % 32 = index % 2 ^ (5 * (l + 2)) / c
    rw [wide, Nat.mod_mul_right_div_self]
  have rest : index % c = r % c := by
    show index % c = index % 2 ^ (5 * (l + 2)) % c
    rw [wide, Nat.mod_mul_right_mod]
  have whole : i * c + index % c = r := by
    rw [child, rest, Nat.mul_comm]; exact Nat.div_add_mod r c
  have r_lt : r < n := within
  refine ⟨child, rest, ?_, ?_, whole⟩
  · rw [child]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · have := Nat.mod_lt index positive
    omega

theorem fetch_node_returns (w : Bits) (index l : Nat) : ∀ first n : Nat,
    index % 2 ^ (5 * (l + 1)) < n →
    «fetch_node/3» (tree w l first n) (.integer (5 * l : Nat)) (.integer index) =
      .ok (block (w (first + index % 2 ^ (5 * (l + 1))))) := by
  induction l with
  | zero =>
    intro first n within
    rw [«fetch_node/3».eq_def]
    simp only [tree, Nat.mul_zero, Int.natCast_zero, mask_returns, ok_bind,
      Erlang.erlang.«+/2_integers»]
    exact element_tuple (by simpa using within)
  | succ l ih =>
    intro first n within
    obtain ⟨_, _, child, inside, whole⟩ := descend index l n within
    have below := ih (first + index / 2 ^ (5 * (l + 1)) % 32 * 2 ^ (5 * (l + 1))) _ inside
    have step : ((5 * (l + 1) : Nat) : Int) - 5 = ((5 * l : Nat) : Int) := by omega
    rw [Nat.add_assoc, whole] at below
    rw [«fetch_node/3».eq_def]
    split
    · rename_i zero; injection zero; omega
    · simp only [tree, bsr_returns, mask_returns, ok_bind,
        Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», element_tuple child, step, below]

theorem tree_congr {w v : Bits} (l : Nat) : ∀ first n : Nat,
    (∀ i, first ≤ i → i < first + n → w i = v i) → tree w l first n = tree v l first n := by
  induction l with
  | zero =>
    intro first n same
    simp only [tree]
    exact tuple_congr fun i lt => by rw [same _ (by omega) (by omega)]
  | succ l ih =>
    intro first n same
    simp only [tree]
    exact tuple_congr fun i lt => ih _ _ fun j low high => same j (by omega) (by omega)

theorem store_node_returns (w : Bits) (v : Block) (index l : Nat) : ∀ first n : Nat,
    index % 2 ^ (5 * (l + 1)) < n →
    «store_node/4» (tree w l first n) (.integer (5 * l : Nat)) (.integer index) (block v) =
      .ok (tree (update w (first + index % 2 ^ (5 * (l + 1))) v) l first n) := by
  induction l with
  | zero =>
    intro first n within
    rw [«store_node/4».eq_def]
    simp only [tree, Nat.mul_zero, Int.natCast_zero, mask_returns, ok_bind,
      Erlang.erlang.«+/2_integers»]
    rw [setelement_tuple (by simpa using within)]
    congr 1
    refine tuple_congr fun i _ => ?_
    by_cases same : i = index % 32 <;> simp [update, same]
  | succ l ih =>
    intro first n within
    obtain ⟨_, _, child, inside, whole⟩ := descend index l n within
    have old := element_tuple (f := fun i => tree w l (first + i * 2 ^ (5 * (l + 1)))
      (min (2 ^ (5 * (l + 1))) (n - i * 2 ^ (5 * (l + 1))))) child
    have below := ih (first + index / 2 ^ (5 * (l + 1)) % 32 * 2 ^ (5 * (l + 1))) _ inside
    have step : ((5 * (l + 1) : Nat) : Int) - 5 = ((5 * l : Nat) : Int) := by omega
    rw [Nat.add_assoc, whole] at below
    rw [«store_node/4».eq_def]
    split
    · rename_i zero; injection zero; omega
    · simp only [tree, bsr_returns, mask_returns, ok_bind,
        Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», old, step, below]
      rw [setelement_tuple child]
      congr 1
      refine tuple_congr fun i _ => ?_
      by_cases same : i = index / 2 ^ (5 * (l + 1)) % 32
      · simp [update, same]
      · simp only [update, same, ite_false]
        refine tree_congr _ _ _ fun j low high => ?_
        have apart : j ≠ first + index % 2 ^ (5 * (l + 2)) := by
          have positive := Nat.two_pow_pos (5 * (l + 1))
          have := Nat.mod_lt index (Nat.two_pow_pos (5 * (l + 1)))
          intro eq
          generalize 2 ^ (5 * (l + 1)) = c at *
          generalize index / c % 32 = k at *
          rcases Nat.lt_or_gt_of_ne same with less | more
          · have := Nat.mul_le_mul_right c less
            rw [Nat.succ_mul] at this
            omega
          · have := Nat.mul_le_mul_right c more
            rw [Nat.succ_mul] at this
            omega
        exact (ite_eq_right apart).symm

/-! An empty tree. -/

theorem no_block : block noBlock = .tuple #[.integer 0, .integer 0, .integer 0, .integer 0,
    .integer 0, .integer 0, .integer 0, .integer 0, .integer 0, .integer 0, .integer 0,
    .integer 0, .integer 0, .integer 0, .integer 0, .integer 0] := rfl

theorem tree_noBits (l : Nat) : ∀ a b n : Nat, tree noBits l a n = tree noBits l b n := by
  induction l with
  | zero => intro a b n; rfl
  | succ l ih => intro a b n; simp only [tree]; exact tuple_congr fun i _ => ih _ _ _

theorem empty_returns (l : Nat) : ∀ first n : Nat, 1 ≤ n → n ≤ 2 ^ (5 * (l + 1)) →
    «empty/2» (.integer n) (.integer (5 * l : Nat)) = .ok (tree noBits l first n) := by
  induction l with
  | zero =>
    intro first n some most
    rw [«empty/2».eq_def]
    simp only [Nat.mul_zero, Int.natCast_zero, ← no_block, tree]
    exact make_tuple_returns (Nat.le_trans most (by decide))
  | succ l ih =>
    intro first n some most
    have c_positive := Nat.two_pow_pos (5 * (l + 1))
    have wide : 2 ^ (5 * (l + 1 + 1)) = 2 ^ (5 * (l + 1)) * 32 := by
      rw [show 5 * (l + 1 + 1) = 5 * (l + 1) + 5 by omega, Nat.pow_add]
    have step : ((5 * (l + 1) : Nat) : Int) - 5 = ((5 * l : Nat) : Int) := by omega
    have whole := fun first => ih first (2 ^ (5 * (l + 1))) c_positive (Nat.le_refl _)
    have last_small : (n - 1) / 2 ^ (5 * (l + 1)) < 32 := by
      rw [Nat.div_lt_iff_lt_mul c_positive]; omega
    have last_low : (n - 1) / 2 ^ (5 * (l + 1)) * 2 ^ (5 * (l + 1)) ≤ n - 1 := Nat.div_mul_le_self _ _
    have last_high : n - 1 < (n - 1) / 2 ^ (5 * (l + 1)) * 2 ^ (5 * (l + 1)) + 2 ^ (5 * (l + 1)) := by
      have whole := Nat.div_add_mod (n - 1) (2 ^ (5 * (l + 1)))
      have part := Nat.mod_lt (n - 1) c_positive
      rw [Nat.mul_comm] at whole
      omega
    have rest := fun first => ih first (n - (n - 1) / 2 ^ (5 * (l + 1)) * 2 ^ (5 * (l + 1)))
      (by omega) (by omega)
    rw [«empty/2».eq_def]
    split
    · rename_i zero; injection zero; omega
    · have previous : (n : Int) - 1 = ((n - 1 : Nat) : Int) := by omega
      have shifted := bsl_returns 1 (5 * (l + 1))
      have left : (n : Int) - (((n - 1) / 2 ^ (5 * (l + 1)) * 2 ^ (5 * (l + 1)) : Nat) : Int) =
          ((n - (n - 1) / 2 ^ (5 * (l + 1)) * 2 ^ (5 * (l + 1)) : Nat) : Int) := by omega
      have made := make_tuple_returns (n := (n - 1) / 2 ^ (5 * (l + 1)) + 1)
        (v := tree noBits l 0 (2 ^ (5 * (l + 1)))) (Nat.le_trans last_small (by decide))
      simp only [Nat.one_mul, Int.cast_ofNat_Int, Int.natCast_add] at shifted made
      simp only [ok_bind, Erlang.erlang.«-/2_integers», Erlang.erlang.«+/2_integers», previous,
        bsr_returns, bsl_returns, shifted, step, whole 0, made, left, rest 0]
      rw [setelement_tuple (Nat.lt_succ_self _), tree]
      refine congrArg Except.ok (tuple_congr fun i lt => ?_)
      by_cases same : i = (n - 1) / 2 ^ (5 * (l + 1))
      · simp only [update, same, ite_true]
        rw [Nat.min_eq_right (by omega)]
        exact tree_noBits _ _ _ _
      · simp only [update, same, ite_false]
        have below : i + 1 ≤ (n - 1) / 2 ^ (5 * (l + 1)) := by omega
        have := Nat.mul_le_mul_right (2 ^ (5 * (l + 1))) below
        rw [Nat.succ_mul] at this
        rw [Nat.min_eq_left (by omega)]
        exact tree_noBits _ _ _ _

/-! Merging, with an operation on words. -/

/-- Combine the words of two trees. -/
def joinBits (op : Nat → Nat → Nat) (w v : Bits) : Bits := fun i j => op (w i j) (v i j)

/-- What `merge_block/3` does for a way to merge, given what that does to two words. -/
def Merges (how : Term) (op : Nat → Nat → Nat) : Prop := ∀ w v : Block,
  «merge_block/3» (block w) (block v) how = .ok (block fun j => op (w j) (v j))

theorem merge_nodes_returns {how : Term} {shift : Nat} (n : Nat) : ∀ f g r : Nat → Term,
    (∀ i < n, (if shift = 0 then «merge_block/3» (f i) (g i) how
      else «merge_node/4» (f i) (g i) (.integer ((shift : Int) - 5)) how) = .ok (r i)) →
    «merge_nodes/4» (Term.list (entries n f)) (Term.list (entries n g)) (.integer shift) how =
      .ok (Term.list (entries n r)) := by
  induction n with
  | zero => intro f g r _; rw [«merge_nodes/4».eq_def]; simp [entries]
  | succ n ih =>
    intro f g r merged
    have first := merged 0 (by omega)
    have rest := ih _ _ _ fun i lt => merged (i + 1) (by omega)
    rw [«merge_nodes/4».eq_def]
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

theorem merge_node_returns {how : Term} {op : Nat → Nat → Nat} (merges : Merges how op)
    (w v : Bits) (l : Nat) : ∀ first n : Nat, n ≤ 2 ^ (5 * (l + 1)) →
    «merge_node/4» (tree w l first n) (tree v l first n) (.integer (5 * l : Nat)) how =
      .ok (tree (joinBits op w v) l first n) := by
  induction l with
  | zero =>
    intro first n most
    rw [«merge_node/4».eq_def]
    have merged := merge_nodes_returns (shift := 0) n _ _ _
      fun i _ => merges (w (first + i)) (v (first + i))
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
    rw [«merge_node/4».eq_def]
    simp only [tree, to_list_returns, ok_bind, merged]
    exact to_tuple_returns _ (children_small most)

/-! What the functions that others call return. -/

theorem new_returns {n : Nat} (count : Count n) :
    «new/1» (.integer n) = .ok (tree noBits (level n) 0 n) := by
  have made := empty_returns (level n) 0 n count.some (level_fits count.most)
  unfold «new/1»
  simp [count_of count, shift_returns, made, -Int.natCast_mul]

theorem fetch_returns {n i : Nat} (count : Count n) (within : i < n) (w : Bits) :
    «fetch/3» (tree w (level n) 0 n) (.integer n) (.integer i) = .ok (block (w i)) := by
  have fits := level_fits count.most
  have alone : i % 2 ^ (5 * (level n + 1)) = i := Nat.mod_eq_of_lt (by omega)
  have read := fetch_node_returns w i (level n) 0 n (by omega)
  rw [alone, Nat.zero_add] at read
  simp only [«fetch/3», shift_returns, ok_bind, read]

theorem store_returns {n i : Nat} (count : Count n) (within : i < n) (w : Bits) (v : Block) :
    «store/4» (tree w (level n) 0 n) (.integer n) (.integer i) (block v) =
      .ok (tree (update w i v) (level n) 0 n) := by
  have fits := level_fits count.most
  have alone : i % 2 ^ (5 * (level n + 1)) = i := Nat.mod_eq_of_lt (by omega)
  have write := store_node_returns w v i (level n) 0 n (by omega)
  rw [alone, Nat.zero_add] at write
  simp only [«store/4», shift_returns, ok_bind, write]

theorem merge_returns {how : Term} {op : Nat → Nat → Nat} (merges : Merges how op) {n : Nat}
    (count : Count n) (w v : Bits) :
    «merge/4» (tree w (level n) 0 n) (tree v (level n) 0 n) (.integer n) how =
      .ok (tree (joinBits op w v) (level n) 0 n) := by
  simp only [«merge/4», shift_returns, ok_bind,
    merge_node_returns merges w v (level n) 0 n (level_fits count.most)]

end BlocksProof
