module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import BloomValid

@[expose] public section

namespace BloomProof
open Lynx Lynx.Term.Bitstring Elixir.Probably.Bloom

/-! The bits of a filter in the order they are stored. -/

/-- The first `n` words of a block. -/
def wordBits (w : Block) (first : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => integerBits (w first : Nat) 56 false ++ wordBits w (first + 1) n

/-- The `n` blocks from `first` on. -/
def blockBits (w : Bits) (first : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => wordBits (w first) 0 16 ++ blockBits w (first + 1) n

theorem wordBits_length (w : Block) (n : Nat) : ∀ first, (wordBits w first n).length = 56 * n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro first; simp [wordBits, ih]; omega

theorem blockBits_length (w : Bits) (n : Nat) : ∀ first, (blockBits w first n).length = 896 * n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro first; simp [blockBits, ih, wordBits_length]; omega

theorem blockBits_add (w : Bits) (a b : Nat) : ∀ first,
    blockBits w first (a + b) = blockBits w first a ++ blockBits w (first + a) b := by
  induction a with
  | zero => intro first; simp [blockBits]
  | succ a ih =>
    intro first
    rw [show a + 1 + b = (a + b) + 1 by omega, blockBits, ih, blockBits, List.append_assoc,
      show first + 1 + a = first + (a + 1) by omega]

/-- Bits that make up whole bytes. -/
def Whole (bits : List Bool) : Prop := bits.length % 8 = 0

theorem whole_segment {bits : List Bool} (whole : Whole bits) :
    binarySegment (ofBits bits) (.atom "all") 8 = .ok (ofBits bits) := by
  have size : bits.length % 8 = 0 := whole
  simp only [binarySegment, ofBits, pack_bitSize]
  simp [size]

theorem whole_tail {bits : List Bool} (whole : Whole bits) :
    matchTail (ofBits bits) (.atom "all") 8 = Bool.true := by
  have size : bits.length % 8 = 0 := whole
  simpa [matchTail, ofBits, pack_bitSize] using size

/-! Writing. -/

theorem write_words_returns (w : Block) (n : Nat) : ∀ (first : Nat) (bits : List Bool), Whole bits →
    «write_words/2» (Term.list (entries n fun j => .integer (w (first + j) : Nat))) (ofBits bits) =
      .ok (ofBits (bits ++ wordBits w first n)) := by
  induction n with
  | zero => intro first bits _; rw [«write_words/2».eq_def]; simp [entries, wordBits]
  | succ n ih =>
    intro first bits whole
    have more : Whole (bits ++ integerBits (w first : Nat) 56 false) := by
      unfold Whole at *; simp; omega
    have rest := ih (first + 1) _ more
    have word := integerSegment_bits (w first : Nat) 56
    simp only [Int.cast_ofNat_Int] at word
    have shifted : (fun j => Term.integer (w (first + 1 + j) : Nat)) =
        fun j => Term.integer (w (first + (j + 1)) : Nat) := by
      funext j; rw [show first + 1 + j = first + (j + 1) by omega]
    rw [shifted] at rest
    rw [«write_words/2».eq_def]
    simp only [entries, Nat.add_zero, whole_segment whole, word, append_bits,
      Except.bind, ok_bind, rest, wordBits, List.append_assoc]

theorem block_to_list (w : Block) : Erlang.erlang.«tuple_to_list/1» (block w) =
    .ok (Term.list (entries 16 fun j => .integer (w j : Nat))) := to_list_returns _ _

theorem write_blocks_returns (w : Bits) (n : Nat) : ∀ (first : Nat) (bits : List Bool), Whole bits →
    «write_blocks/2» (Term.list (entries n fun i => block (w (first + i)))) (ofBits bits) =
      .ok (ofBits (bits ++ blockBits w first n)) := by
  induction n with
  | zero => intro first bits _; rw [«write_blocks/2».eq_def]; simp [entries, blockBits]
  | succ n ih =>
    intro first bits whole
    have more : Whole (bits ++ wordBits (w first) 0 16) := by
      unfold Whole at *; simp [wordBits_length]; omega
    have rest := ih (first + 1) _ more
    have words := write_words_returns (w first) 16 0 bits whole
    simp only [Nat.zero_add] at words
    have shifted : (fun i => block (w (first + 1 + i))) = fun i => block (w (first + (i + 1))) := by
      funext i; rw [show first + 1 + i = first + (i + 1) by omega]
    rw [shifted] at rest
    rw [«write_blocks/2».eq_def, entries]
    simp only [Nat.add_zero, block_to_list, ok_bind, words, rest, blockBits, List.append_assoc]

/-- The blocks below the first `m` children, each `c` wide, of a node over `n` blocks. -/
theorem write_nodes_returns (w : Bits) (l : Nat)
    (below : ∀ (first n : Nat) (bits : List Bool), 1 ≤ n → Whole bits →
      «write_node/3» (tree w l first n) (.integer (5 * l : Nat)) (ofBits bits) =
        .ok (ofBits (bits ++ blockBits w first n)))
    (m : Nat) : ∀ (first n : Nat) (bits : List Bool), 1 ≤ n → Whole bits →
    (n - 1) / 2 ^ (5 * (l + 1)) + 1 = m →
    «write_nodes/3» (Term.list (entries m fun i => tree w l (first + i * 2 ^ (5 * (l + 1)))
        (min (2 ^ (5 * (l + 1))) (n - i * 2 ^ (5 * (l + 1)))))) (.integer (5 * (l + 1) : Nat))
        (ofBits bits) =
      .ok (ofBits (bits ++ blockBits w first n)) := by
  have positive := Nat.two_pow_pos (5 * (l + 1))
  have step : ((5 * (l + 1) : Nat) : Int) - 5 = ((5 * l : Nat) : Int) := by omega
  generalize 2 ^ (5 * (l + 1)) = c at *
  induction m with
  | zero => intro first n bits _ _ count; exact absurd count (Nat.succ_ne_zero _)
  | succ m ih =>
    intro first n bits some whole count
    have one := below first (min c n) bits (by omega) whole
    have more : Whole (bits ++ blockBits w first (min c n)) := by
      unfold Whole at *; simp [blockBits_length]; omega
    rw [«write_nodes/3».eq_def]
    simp only [entries, Nat.zero_mul, Nat.add_zero, Nat.sub_zero,
      Erlang.erlang.«-/2_integers», ok_bind, step, one]
    cases m with
    | zero =>
      have short : n - 1 < c := by
        rcases Nat.lt_or_ge (n - 1) c with lt | ge
        · exact lt
        · have := Nat.div_pos ge positive; omega
      rw [«write_nodes/3».eq_def, Nat.min_eq_right (by omega)]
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
      have rest := ih (first + c) (n - c) _ (by omega) more fewer
      have shifted : (fun i => tree w l (first + c + i * c) (min c (n - c - i * c))) =
          fun i => tree w l (first + (i + 1) * c) (min c (n - (i + 1) * c)) := by
        funext i
        rw [Nat.succ_mul, Nat.sub_sub, show first + c + i * c = first + (i * c + c) by omega,
          Nat.add_comm c]
      rw [shifted] at rest
      rw [rest, List.append_assoc, Nat.min_eq_left (by omega), ← blockBits_add,
        show c + (n - c) = n by omega]

theorem write_node_returns (w : Bits) (l : Nat) : ∀ (first n : Nat) (bits : List Bool), 1 ≤ n →
    Whole bits →
    «write_node/3» (tree w l first n) (.integer (5 * l : Nat)) (ofBits bits) =
      .ok (ofBits (bits ++ blockBits w first n)) := by
  induction l with
  | zero =>
    intro first n bits _ whole
    rw [«write_node/3».eq_def]
    simp only [tree, Nat.mul_zero, Int.natCast_zero, to_list_returns, ok_bind,
      write_blocks_returns w n first bits whole]
  | succ l ih =>
    intro first n bits some whole
    rw [«write_node/3».eq_def]
    split
    · rename_i zero; injection zero; omega
    · simp only [tree, to_list_returns, ok_bind]
      exact write_nodes_returns w l ih _ first n bits some whole rfl

theorem to_bytes_returns {n k : Nat} (size : Size n k) (w : Bits) :
    «to_bytes/1» (filter n k w) = .ok (ofBits (blockBits w 0 n)) := by
  have written := write_node_returns w (level n) 0 n [] size.some rfl
  have nothing : ofBits [] = .bitstring ⟨#[]⟩ 0 (valid_aligned _) := rfl
  rw [List.nil_append, nothing] at written
  unfold «to_bytes/1»
  simp [Term.getMapKeys, shift_returns, written, -Int.natCast_mul]

/-! Reading. -/

theorem word_field (value : Nat) (tail : List Bool) (small : value < 2 ^ 56) :
    matchInteger (ofBits (integerBits value 56 false ++ tail)) (.integer 56) 1
        Bool.false Bool.false = some (.integer value, ofBits tail) := by
  have := matchInteger_prefix (integerBits value 56 false) tail
  simpa [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt small] using this

theorem read_words_returns {w : Block} (small : Small w) (n : Nat) :
    ∀ (first : Nat) (tail : List Bool), Whole tail →
    «read_words/2» (ofBits (wordBits w first n ++ tail)) (.integer n) =
      .ok (.tuple #[Term.list (entries n fun j => .integer (w (first + j) : Nat)), ofBits tail]) := by
  induction n with
  | zero => intro first tail _; rw [«read_words/2».eq_def]; simp [entries, wordBits]
  | succ n ih =>
    intro first tail whole
    have more : Whole (wordBits w (first + 1) n ++ tail) := by
      unfold Whole at *; simp [wordBits_length]; omega
    have rest := ih (first + 1) tail whole
    have fewer : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
    have shifted : (fun j => Term.integer (w (first + 1 + j) : Nat)) =
        fun j => Term.integer (w (first + (j + 1)) : Nat) := by
      funext j; rw [show first + 1 + j = first + (j + 1) by omega]
    rw [shifted] at rest
    rw [«read_words/2».eq_def, wordBits, List.append_assoc]
    split
    · rename_i zero; injection zero; omega
    · simp only [word_field _ _ (small first), extract_some, whole_tail more,
        Erlang.erlang.«-/2_integers», ok_bind, fewer, rest]
      rfl

theorem block_of_list (w : Block) :
    Erlang.erlang.«list_to_tuple/1» (Term.list (entries 16 fun j => .integer (w j : Nat))) =
      .ok (block w) := to_tuple_returns _ (by decide)

theorem read_blocks_returns {w : Bits} (good : Good w) (n : Nat) :
    ∀ (first : Nat) (tail : List Bool), Whole tail →
    «read_blocks/2» (ofBits (blockBits w first n ++ tail)) (.integer n) =
      .ok (.tuple #[Term.list (entries n fun i => block (w (first + i))), ofBits tail]) := by
  induction n with
  | zero => intro first tail _; rw [«read_blocks/2».eq_def]; simp [entries, blockBits]
  | succ n ih =>
    intro first tail whole
    have more : Whole (blockBits w (first + 1) n ++ tail) := by
      unfold Whole at *; simp [blockBits_length]; omega
    have rest := ih (first + 1) tail whole
    have words := read_words_returns (good first) 16 0 _ more
    have fewer : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
    have shifted : (fun i => block (w (first + 1 + i))) = fun i => block (w (first + (i + 1))) := by
      funext i; rw [show first + 1 + i = first + (i + 1) by omega]
    rw [shifted] at rest
    simp only [Nat.zero_add, Int.cast_ofNat_Int] at words
    rw [«read_blocks/2».eq_def, blockBits, List.append_assoc]
    split
    · rename_i zero; injection zero; omega
    · simp only [words, ok_bind, Erlang.erlang.«-/2_integers», fewer, rest, block_of_list]
      rfl

theorem read_nodes_returns (w : Bits) (l : Nat)
    (below : ∀ (first n : Nat) (tail : List Bool), 1 ≤ n → n ≤ 2 ^ (5 * (l + 1)) → Whole tail →
      «read_node/3» (ofBits (blockBits w first n ++ tail)) (.integer n) (.integer (5 * l : Nat)) =
        .ok (.tuple #[tree w l first n, ofBits tail]))
    (m : Nat) : ∀ (first n : Nat) (tail : List Bool), 1 ≤ n → Whole tail →
    (n - 1) / 2 ^ (5 * (l + 1)) + 1 = m →
    «read_nodes/3» (ofBits (blockBits w first n ++ tail)) (.integer n)
        (.integer (5 * (l + 1) : Nat)) =
      .ok (.tuple #[Term.list (entries m fun i => tree w l (first + i * 2 ^ (5 * (l + 1)))
        (min (2 ^ (5 * (l + 1))) (n - i * 2 ^ (5 * (l + 1))))), ofBits tail]) := by
  have positive := Nat.two_pow_pos (5 * (l + 1))
  have step : ((5 * (l + 1) : Nat) : Int) - 5 = ((5 * l : Nat) : Int) := by omega
  have shifted := bsl_returns 1 (5 * (l + 1))
  rw [Nat.one_mul] at shifted
  simp only [Int.cast_ofNat_Int] at shifted
  generalize 2 ^ (5 * (l + 1)) = c at *
  induction m with
  | zero => intro first n tail _ _ count; exact absurd count (Nat.succ_ne_zero _)
  | succ m ih =>
    intro first n tail some whole count
    rw [«read_nodes/3».eq_def]
    simp only [shifted, ok_bind, Erlang.erlang.«=</2_integers», Erlang.erlang.«-/2_integers», step]
    cases m with
    | zero =>
      have short : n ≤ c := by
        rcases Nat.lt_or_ge (n - 1) c with lt | ge
        · omega
        · have := Nat.div_pos ge positive; omega
      have one := below first n tail some short whole
      simp [show (n : Int) ≤ c by omega, one, entries, Nat.min_eq_right short, -Int.natCast_mul]
    | succ m =>
      have long : c ≤ n - 1 := by
        rcases Nat.lt_or_ge (n - 1) c with lt | ge
        · have := Nat.div_eq_of_lt lt; omega
        · exact ge
      have fewer : (n - c - 1) / c + 1 = m + 1 := by
        have := Nat.div_eq_sub_div positive long
        rw [show n - c - 1 = n - 1 - c by omega]
        omega
      have more : Whole (blockBits w (first + c) (n - c) ++ tail) := by
        unfold Whole at *; simp [blockBits_length]; omega
      have one := below first c _ positive (Nat.le_refl _) more
      have rest := ih (first + c) (n - c) tail (by omega) whole fewer
      have less : (n : Int) - (c : Int) = ((n - c : Nat) : Int) := by omega
      have bits : blockBits w first n ++ tail =
          blockBits w first c ++ (blockBits w (first + c) (n - c) ++ tail) := by
        rw [← List.append_assoc, ← blockBits_add, show c + (n - c) = n by omega]
      have children : (fun i => tree w l (first + c + i * c) (min c (n - c - i * c))) =
          fun i => tree w l (first + (i + 1) * c) (min c (n - (i + 1) * c)) := by
        funext i
        rw [Nat.succ_mul, Nat.sub_sub, show first + c + i * c = first + (i * c + c) by omega,
          Nat.add_comm c]
      rw [children] at rest
      rw [entries, bits]
      simp [show ¬ (n : Int) ≤ c by omega, one, less, rest, Nat.min_eq_left (by omega : c ≤ n),
        -Int.natCast_mul]

theorem read_node_returns {w : Bits} (good : Good w) (l : Nat) :
    ∀ (first n : Nat) (tail : List Bool), 1 ≤ n → n ≤ 2 ^ (5 * (l + 1)) → Whole tail →
    «read_node/3» (ofBits (blockBits w first n ++ tail)) (.integer n) (.integer (5 * l : Nat)) =
      .ok (.tuple #[tree w l first n, ofBits tail]) := by
  induction l with
  | zero =>
    intro first n tail _ most whole
    have made := to_tuple_returns (n := n) (fun i => block (w (first + i)))
      (Nat.lt_of_le_of_lt most (by decide))
    rw [«read_node/3».eq_def]
    simp only [Nat.mul_zero, Int.natCast_zero, read_blocks_returns good n first tail whole, ok_bind,
      made, tree]
    rfl
  | succ l ih =>
    intro first n tail some most whole
    have nodes := read_nodes_returns w l ih _ first n tail some whole rfl
    have made := fun f => to_tuple_returns f (children_small (l := l) most)
    rw [«read_node/3».eq_def]
    split
    · rename_i zero; injection zero; omega
    · simp only [nodes, ok_bind, made, tree]
      rfl

theorem from_bytes_returns {n k : Nat} (size : Size n k) {w : Bits} (good : Good w) :
    «from_bytes/3» (.integer n) (.integer k) (ofBits (blockBits w 0 n)) =
      .ok (filter n k w) := by
  obtain ⟨some, most, one, many⟩ := size
  have read := read_node_returns good (level n) 0 n [] some (level_fits most) rfl
  rw [List.append_nil] at read
  unfold «from_bytes/3»
  simp [show (1 : Int) ≤ n by omega, show (n : Int) ≤ 33554432 by omega,
    show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega, shift_returns, read,
    -Int.natCast_mul]

/-! Any bytes are the bytes of a filter. -/

theorem wordBits_shift (w : Block) (n : Nat) : ∀ first,
    wordBits (fun j => w (j + 1)) first n = wordBits w (first + 1) n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro first; simp only [wordBits, ih]

theorem blockBits_shift (w : Bits) (n : Nat) : ∀ first,
    blockBits (fun i => w (i + 1)) first n = blockBits w (first + 1) n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro first; simp only [blockBits, ih]

theorem bits_are_words (n : Nat) : ∀ bits : List Bool, bits.length = 56 * n →
    ∃ w : Block, Small w ∧ bits = wordBits w 0 n := by
  induction n with
  | zero =>
    intro bits length
    exact ⟨noBlock, noBits_good 0, List.eq_nil_of_length_eq_zero length⟩
  | succ n ih =>
    intro bits length
    obtain ⟨w, small, same⟩ := ih (bits.drop 56) (by simp; omega)
    have first : (bits.take 56).length = 56 := by simp; omega
    have bound := decodeInteger_lt (bits.take 56)
    have back := integerBits_decodeInteger (bits.take 56)
    rw [first] at bound back
    refine ⟨fun j => match j with | 0 => decodeInteger (bits.take 56) false | j + 1 => w j, ?_, ?_⟩
    · intro j
      cases j with
      | zero => exact bound
      | succ j => exact small j
    · rw [wordBits, ← wordBits_shift, ← same, back, List.take_append_drop]

theorem bits_are_blocks (n : Nat) : ∀ bits : List Bool, bits.length = 896 * n →
    ∃ w : Bits, Good w ∧ bits = blockBits w 0 n := by
  induction n with
  | zero =>
    intro bits length
    exact ⟨noBits, noBits_good, List.eq_nil_of_length_eq_zero length⟩
  | succ n ih =>
    intro bits length
    obtain ⟨w, good, same⟩ := ih (bits.drop 896) (by simp; omega)
    obtain ⟨b, small, first⟩ := bits_are_words 16 (bits.take 896) (by simp; omega)
    refine ⟨fun i => match i with | 0 => b | i + 1 => w i, ?_, ?_⟩
    · intro i
      cases i with
      | zero => exact small
      | succ i => exact good i
    · rw [blockBits, ← blockBits_shift, ← same, ← first, List.take_append_drop]

end BloomProof
