module

public import MergeLemmas

@[expose] public section

namespace BloomProof
open Lynx Elixir.Probably.Bloom

/-! What `valid?` accepts: exactly the trees whose words have 56 bits. -/

def Small (w : Block) : Prop := ∀ j, w j < 2 ^ 56
def Good (w : Bits) : Prop := ∀ i, Small (w i)

theorem noBits_good : Good noBits := fun _ _ => Nat.two_pow_pos 56

theorem or_good {w v : Bits} (hw : Good w) (hv : Good v) : Good (orBits w v) :=
  fun i j => Nat.or_lt_two_pow (hw i j) (hv i j)

theorem pattern_small (k : Nat) : ∀ seed, Small (pattern seed k) := by
  induction k with
  | zero => intro _ _; exact Nat.two_pow_pos 56
  | succ k ih =>
    intro seed j
    refine Nat.or_lt_two_pow ?_ (ih _ j)
    unfold oneBit
    split
    · exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
    · exact Nat.two_pow_pos 56

theorem hashBits_good (n k h : Nat) : Good (hashBits n k h) := by
  intro i j
  unfold hashBits
  split
  · exact pattern_small _ _ _
  · exact Nat.two_pow_pos 56

/-- A check that goes through a list returns true when each entry passes. -/
theorem valid_words_iff (n : Nat) : ∀ f : Nat → Term,
    «valid_words?/1» (Term.list (entries n f)) = .ok Term.true ↔
      ∀ j < n, ∃ x : Nat, f j = .integer x ∧ x < 2 ^ 56 := by
  induction n with
  | zero => intro f; rw [«valid_words?/1».eq_def]; simp [entries]
  | succ n ih =>
    intro f
    have rest := ih fun i => f (i + 1)
    have split_first : (∀ j < n + 1, ∃ x : Nat, f j = .integer x ∧ x < 2 ^ 56) ↔
        (∃ x : Nat, f 0 = .integer x ∧ x < 2 ^ 56) ∧
          ∀ j < n, ∃ x : Nat, f (j + 1) = .integer x ∧ x < 2 ^ 56 := by
      constructor
      · intro all; exact ⟨all 0 (by omega), fun j lt => all (j + 1) (by omega)⟩
      · rintro ⟨first, others⟩ j lt
        cases j with
        | zero => exact first
        | succ j => exact others j (by omega)
    rw [split_first, ← rest, «valid_words?/1».eq_def]
    simp only [entries]
    cases f 0 <;> simp
    rename_i x
    by_cases low : 0 ≤ x
    case neg => simp [low]; intro y eq; omega
    by_cases high : x < 72057594037927936
    case neg => simp [low, high]; intro y eq; omega
    simp [low, high]
    intro _
    exact ⟨x.toNat, by omega, by omega⟩

theorem is_tuple_cases (t : Term) : (∃ (n : Nat) (f : Nat → Term), t = tuple n f) ∨
    Erlang.erlang.«is_tuple/1» t = .ok Term.false := by
  cases t <;> try exact .inr rfl
  rename_i items
  refine .inl ⟨items.size, fun i => items[i]?.getD .nil, ?_⟩
  simp only [tuple, Term.tuple.injEq]
  apply Array.ext (by simp)
  intro i _ _
  simp

theorem size_returns (n : Nat) (f : Nat → Term) :
    Erlang.erlang.«tuple_size/1» (tuple n f) = .ok (.integer n) := by
  simp [Erlang.erlang.«tuple_size/1», tuple]

theorem is_tuple_returns (n : Nat) (f : Nat → Term) :
    Erlang.erlang.«is_tuple/1» (tuple n f) = .ok Term.true := rfl

theorem valid_blocks_iff (n : Nat) : ∀ f : Nat → Term,
    «valid_blocks?/1» (Term.list (entries n f)) = .ok Term.true ↔
      ∀ i < n, ∃ w : Block, f i = block w ∧ Small w := by
  induction n with
  | zero => intro f; rw [«valid_blocks?/1».eq_def]; simp [entries]
  | succ n ih =>
    intro f
    have rest := ih fun i => f (i + 1)
    have split_first : (∀ i < n + 1, ∃ w : Block, f i = block w ∧ Small w) ↔
        (∃ w : Block, f 0 = block w ∧ Small w) ∧
          ∀ i < n, ∃ w : Block, f (i + 1) = block w ∧ Small w := by
      constructor
      · intro all; exact ⟨all 0 (by omega), fun j lt => all (j + 1) (by omega)⟩
      · rintro ⟨first, others⟩ j lt
        cases j with
        | zero => exact first
        | succ j => exact others j (by omega)
    rw [split_first, ← rest, «valid_blocks?/1».eq_def]
    simp only [entries]
    rcases is_tuple_cases (f 0) with ⟨m, g, eq⟩ | other
    · rw [eq]
      simp only [is_tuple_returns, size_returns]
      by_cases size : m = 16
      · subst size
        have words : (∃ w : Block, tuple 16 g = block w ∧ Small w) ↔
            «valid_words?/1» (Term.list (entries 16 g)) = .ok Term.true := by
          rw [valid_words_iff]
          constructor
          · rintro ⟨w, same, small⟩ j lt
            refine ⟨w j, ?_, small j⟩
            have left := element_tuple (f := g) lt
            rw [same, block, element_tuple lt] at left
            injection left with left
            exact left.symm
          · intro all
            refine ⟨fun j => if lt : j < 16 then (all j lt).choose else 0, ?_, ?_⟩
            · refine tuple_congr fun j lt => ?_
              simp only [lt, dite_true]
              exact (all j lt).choose_spec.1
            · intro j
              by_cases lt : j < 16
              · simp only [lt, dite_true]; exact (all j lt).choose_spec.2
              · simp only [lt, dite_false]; exact Nat.two_pow_pos 56
        rw [words]
        simp [to_list_returns, Except.andAlso_eq_true]
      · have size' : ¬ (m : Int) = 16 := by omega
        simp [size']
        intro w same
        have := congrArg Erlang.erlang.«tuple_size/1» same
        rw [size_returns, block, size_returns] at this
        injection this with this
        injection this with this
        omega
    · have none : ¬ ∃ w : Block, f 0 = block w ∧ Small w := by
        rintro ⟨w, same, _⟩
        rw [same, block, is_tuple_returns] at other
        simp at other
      simp [other, none]

/-- A tree depends only on the blocks in it. -/
theorem tree_same {w v : Bits} (l : Nat) : ∀ first first' n : Nat,
    (∀ b < n, w (first + b) = v (first' + b)) → tree w l first n = tree v l first' n := by
  induction l with
  | zero =>
    intro first first' n same
    simp only [tree]
    exact tuple_congr fun i lt => by rw [same i lt]
  | succ l ih =>
    intro first first' n same
    simp only [tree]
    refine tuple_congr fun i _ => ih _ _ _ fun b lt => ?_
    rw [Nat.add_assoc, Nat.add_assoc]
    exact same _ (by omega)

theorem valid_nodes_iff (l n : Nat) : ∀ (f : Nat → Term) (m : Nat), 1 ≤ m →
    (m - 1) / 2 ^ (5 * (l + 1)) + 1 = n →
    («valid_nodes?/3» (Term.list (entries n f)) (.integer m) (.integer (5 * (l + 1) : Nat)) =
        .ok Term.true ↔
      ∀ i < n, «valid_node?/3» (f i)
          (.integer (min (2 ^ (5 * (l + 1))) (m - i * 2 ^ (5 * (l + 1))) : Nat))
          (.integer (5 * l : Nat)) = .ok Term.true) := by
  have positive := Nat.two_pow_pos (5 * (l + 1))
  have step : ((5 * (l + 1) : Nat) : Int) - 5 = ((5 * l : Nat) : Int) := by omega
  have shifted := bsl_returns 1 (5 * (l + 1))
  rw [Nat.one_mul] at shifted
  simp only [Int.cast_ofNat_Int] at shifted
  generalize 2 ^ (5 * (l + 1)) = c at *
  induction n with
  | zero => intro f m _ count; exact absurd count (Nat.succ_ne_zero _)
  | succ n ih =>
    intro f m some count
    cases n with
    | zero =>
      have short : m - 1 < c := by
        rcases Nat.lt_or_ge (m - 1) c with lt | ge
        · exact lt
        · have := Nat.div_pos ge positive; omega
      rw [«valid_nodes?/3».eq_def]
      simp only [entries, Erlang.erlang.«-/2_integers», ok_bind, step]
      constructor
      · intro valid i lt
        obtain rfl : i = 0 := by omega
        rw [Nat.zero_mul, Nat.sub_zero, Nat.min_eq_right (by omega)]
        exact valid
      · intro all
        have := all 0 (by omega)
        rw [Nat.zero_mul, Nat.sub_zero, Nat.min_eq_right (by omega)] at this
        exact this
    | succ n =>
      have long : c ≤ m - 1 := by
        rcases Nat.lt_or_ge (m - 1) c with lt | ge
        · have := Nat.div_eq_of_lt lt; omega
        · exact ge
      have fewer : (m - c - 1) / c + 1 = n + 1 := by
        have := Nat.div_eq_sub_div positive long
        rw [show m - c - 1 = m - 1 - c by omega]
        omega
      have rest := ih (fun i => f (i + 1)) (m - c) (by omega) fewer
      have less : (m : Int) - (c : Int) = ((m - c : Nat) : Int) := by omega
      rw [«valid_nodes?/3».eq_def]
      split
      · rename_i eq; injection eq with _ eq; cases eq
      · rename_i node nodes _ eq
        injection eq with head tail
        subst head tail
        simp only [Erlang.erlang.«-/2_integers», ok_bind, step, shifted, less]
        refine (Except.andAlso_eq_true _ _ _).trans ?_
        rw [← Term.true, rest]
        constructor
        · rintro ⟨first, others⟩ i lt
          cases i with
          | zero => rw [Nat.zero_mul, Nat.sub_zero, Nat.min_eq_left (by omega)]; exact first
          | succ i =>
            have := others i (by omega)
            rw [Nat.sub_sub, Nat.add_comm c, ← Nat.succ_mul] at this
            exact this
        · intro all
          refine ⟨?_, fun i lt => ?_⟩
          · have := all 0 (by omega)
            rw [Nat.zero_mul, Nat.sub_zero, Nat.min_eq_left (by omega)] at this
            exact this
          · have := all (i + 1) (by omega)
            rw [Nat.sub_sub, Nat.add_comm c, ← Nat.succ_mul]
            exact this
      · rename_i other; exact (other _ _ rfl).elim

theorem tree_is_tuple (w : Bits) (l first n : Nat) : ∃ m f, tree w l first n = tuple m f ∧
    m = match l with | 0 => n | l + 1 => (n - 1) / 2 ^ (5 * (l + 1)) + 1 := by
  cases l with
  | zero => exact ⟨_, _, rfl, rfl⟩
  | succ l => exact ⟨_, _, rfl, rfl⟩

theorem tuple_inj {n m : Nat} {f g : Nat → Term} (same : tuple n f = tuple m g) :
    n = m ∧ ∀ i < n, f i = g i := by
  have sizes := congrArg Erlang.erlang.«tuple_size/1» same
  rw [size_returns, size_returns] at sizes
  injection sizes with sizes
  injection sizes with sizes
  obtain rfl : n = m := by omega
  refine ⟨rfl, fun i lt => ?_⟩
  have left := element_tuple (f := f) lt
  rw [same, element_tuple lt] at left
  injection left with left
  exact left.symm

theorem valid_node_iff (l : Nat) : ∀ (t : Term) (n : Nat), 1 ≤ n → n ≤ 2 ^ (5 * (l + 1)) →
    («valid_node?/3» t (.integer n) (.integer (5 * l : Nat)) = .ok Term.true ↔
      ∃ w : Bits, Good w ∧ t = tree w l 0 n) := by
  induction l with
  | zero =>
    intro t n some most
    rw [«valid_node?/3».eq_def]
    simp only [Nat.mul_zero, Int.natCast_zero]
    rcases is_tuple_cases t with ⟨m, f, rfl⟩ | other
    · simp only [is_tuple_returns, size_returns, to_list_returns, ok_bind]
      by_cases size : m = n
      · subst size
        simp
        change _ = Except.ok Term.true ↔ _
        rw [valid_blocks_iff]
        constructor
        · intro all
          refine ⟨fun i => if lt : i < m then (all i lt).choose else noBlock, ?_, ?_⟩
          · intro i
            by_cases lt : i < m
            · simp only [lt, dite_true]; exact (all i lt).choose_spec.2
            · simp only [lt, dite_false]; exact noBits_good 0
          · simp only [tree, Nat.zero_add]
            refine tuple_congr fun i lt => ?_
            simp only [lt, dite_true]
            exact (all i lt).choose_spec.1
        · rintro ⟨w, good, same⟩ i lt
          rw [tree] at same
          refine ⟨w i, ?_, good i⟩
          have := (tuple_inj same).2 i lt
          rwa [Nat.zero_add] at this
      · have size' : ¬ (m : Int) = n := by omega
        simp [size']
        intro w _ same
        rw [tree] at same
        exact size (tuple_inj same).1
    · simp [other]
      rintro w _ rfl
      rw [tree, is_tuple_returns] at other
      simp at other
  | succ l ih =>
    intro t n some most
    have positive := Nat.two_pow_pos (5 * (l + 1))
    have previous : (n : Int) - 1 = ((n - 1 : Nat) : Int) := by omega
    rw [«valid_node?/3».eq_def]
    rcases is_tuple_cases t with ⟨m, f, rfl⟩ | other
    · split
      · rename_i eq; injection eq; omega
      · simp only [is_tuple_returns, size_returns, to_list_returns, ok_bind, previous, bsr_returns,
          Erlang.erlang.«-/2_integers», Erlang.erlang.«+/2_integers»]
        by_cases size : m = (n - 1) / 2 ^ (5 * (l + 1)) + 1
        · have nodes := valid_nodes_iff l m f n some size.symm
          have part : ∀ i < m, 1 ≤ min (2 ^ (5 * (l + 1))) (n - i * 2 ^ (5 * (l + 1))) := by
            intro i lt
            have := Nat.mul_le_mul_right (2 ^ (5 * (l + 1)))
              (show i ≤ (n - 1) / 2 ^ (5 * (l + 1)) by omega)
            have := Nat.div_mul_le_self (n - 1) (2 ^ (5 * (l + 1)))
            omega
          have size' : (m : Int) = (((n - 1) / 2 ^ (5 * (l + 1)) : Nat) : Int) + 1 := by omega
          simp [size', -Int.natCast_mul, -Int.natCast_ediv]
          change _ = Except.ok Term.true ↔ _
          rw [nodes]
          constructor
          · intro all
            have each := fun i (lt : i < m) =>
              (ih _ _ (part i lt) (Nat.min_le_left _ _)).mp (all i lt)
            obtain ⟨g, good, same⟩ : ∃ g : Nat → Bits, (∀ i, Good (g i)) ∧ ∀ i < m,
                f i = tree (g i) l 0 (min (2 ^ (5 * (l + 1))) (n - i * 2 ^ (5 * (l + 1)))) := by
              refine ⟨fun i => if lt : i < m then (each i lt).choose else noBits, ?_, ?_⟩
              · intro i
                by_cases lt : i < m
                · simp only [lt, dite_true]; exact (each i lt).choose_spec.1
                · simp only [lt, dite_false]; exact noBits_good
              · intro i lt
                simp only [lt, dite_true]; exact (each i lt).choose_spec.2
            refine ⟨fun b => g (b / 2 ^ (5 * (l + 1))) (b % 2 ^ (5 * (l + 1))),
              fun b => good _ _, ?_⟩
            rw [tree, ← size]
            refine tuple_congr fun i lt => (same i lt).trans (tree_same _ _ _ _ fun b small => ?_)
            have quotient : (0 + i * 2 ^ (5 * (l + 1)) + b) / 2 ^ (5 * (l + 1)) = i := by
              rw [Nat.zero_add, Nat.add_comm, Nat.add_mul_div_right _ _ positive,
                Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have remainder : (0 + i * 2 ^ (5 * (l + 1)) + b) % 2 ^ (5 * (l + 1)) = b := by
              rw [Nat.zero_add, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            simp only [quotient, remainder, Nat.zero_add b]
          · rintro ⟨w, good, same⟩ i lt
            rw [ih _ _ (part i lt) (Nat.min_le_left _ _)]
            rw [tree] at same
            refine ⟨fun b => w (i * 2 ^ (5 * (l + 1)) + b), fun b => good _, ?_⟩
            rw [(tuple_inj same).2 i lt]
            exact tree_same _ _ _ _ fun b _ => by rw [Nat.zero_add, Nat.zero_add]
        · have size' : ¬ (m : Int) = (((n - 1) / 2 ^ (5 * (l + 1)) : Nat) : Int) + 1 := by omega
          simp [size', -Int.natCast_mul, -Int.natCast_ediv]
          intro w _ same
          rw [tree] at same
          exact size (tuple_inj same).1
    · split
      · rename_i eq; injection eq; omega
      · simp [other]
        rintro w _ rfl
        rw [tree, is_tuple_returns] at other
        simp at other

theorem valid_of_good {n k : Nat} (size : Size n k) {w : Bits} (good : Good w) :
    «valid?/1» (filter n k w) = .ok Term.true := by
  obtain ⟨some, most, one, many⟩ := size
  have node := (valid_node_iff (level n) _ n some (level_fits most)).mpr ⟨w, good, rfl⟩
  unfold «valid?/1»
  simp [Term.getMapKeys, show (1 : Int) ≤ n by omega, show (n : Int) ≤ 33554432 by omega,
    show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega, shift_returns, -Int.natCast_mul]
  exact node

theorem good_of_valid {blocks hashes t : Term}
    (valid : «valid?/1» (.map [(.atom "__struct__", .atom "Elixir.Probably.Bloom"),
      (.atom "blocks", blocks), (.atom "hashes", hashes), (.atom "tree", t)]) = .ok Term.true) :
    ∃ (n k : Nat) (w : Bits), blocks = .integer n ∧ hashes = .integer k ∧
      t = tree w (level n) 0 n ∧ Size n k ∧ Good w := by
  unfold «valid?/1» at valid
  cases blocks <;> simp [Term.getMapKeys] at valid
  rename_i n
  by_cases some : 1 ≤ n
  case neg => simp [some] at valid
  by_cases most : n ≤ 33554432
  case neg => simp [some, most] at valid
  cases hashes <;> simp [some, most] at valid
  rename_i k
  by_cases one : 1 ≤ k
  case neg => simp [one] at valid
  by_cases many : k ≤ 32
  case neg => simp [one, many] at valid
  obtain ⟨n, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ m : Nat, k = m := ⟨k.toNat, by omega⟩
  simp [one, many, shift_returns, -Int.natCast_mul] at valid
  have fits := level_fits (n := n) (by omega)
  obtain ⟨w, good, same⟩ := (valid_node_iff (level n) t n (by omega) fits).mp valid
  exact ⟨n, k, w, rfl, rfl, same, ⟨by omega, by omega, by omega, by omega⟩, good⟩

end BloomProof
