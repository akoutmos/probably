module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import BloomValid
public import Elixir.Probably.Bloom

@[expose] public section

namespace BloomProof
open Lynx Elixir.Probably.Bloom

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

theorem fetch_returns (w : Bits) (index l : Nat) : ∀ first n : Nat,
    index % 2 ^ (5 * (l + 1)) < n →
    «fetch/3» (tree w l first n) (.integer (5 * l : Nat)) (.integer index) =
      .ok (block (w (first + index % 2 ^ (5 * (l + 1))))) := by
  induction l with
  | zero =>
    intro first n within
    rw [«fetch/3».eq_def]
    simp only [tree, Nat.mul_zero, Int.natCast_zero, mask_returns, ok_bind,
      Erlang.erlang.«+/2_integers»]
    exact element_tuple (by simpa using within)
  | succ l ih =>
    intro first n within
    obtain ⟨_, _, child, inside, whole⟩ := descend index l n within
    have below := ih (first + index / 2 ^ (5 * (l + 1)) % 32 * 2 ^ (5 * (l + 1))) _ inside
    have step : ((5 * (l + 1) : Nat) : Int) - 5 = ((5 * l : Nat) : Int) := by omega
    rw [Nat.add_assoc, whole] at below
    rw [«fetch/3».eq_def]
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

theorem store_returns (w : Bits) (v : Block) (index l : Nat) : ∀ first n : Nat,
    index % 2 ^ (5 * (l + 1)) < n →
    «store/4» (tree w l first n) (.integer (5 * l : Nat)) (.integer index) (block v) =
      .ok (tree (update w (first + index % 2 ^ (5 * (l + 1))) v) l first n) := by
  induction l with
  | zero =>
    intro first n within
    rw [«store/4».eq_def]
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
    rw [«store/4».eq_def]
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

/-! An empty filter. -/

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

/-! The bits of an item within its block. -/

/-- A block with a single bit set. -/
def oneBit (p : Nat) : Block := fun j => if j = p / 56 then 2 ^ (p % 56) else 0

def bit (seed : Nat) : Nat := seed * 896 / 536870912
def next (seed : Nat) : Nat := (seed * 331804573 + 1) % 536870912

/-- The bits that a seed picks. -/
def pattern (seed : Nat) : Nat → Block
  | 0 => noBlock
  | k + 1 => orBlock (oneBit (bit seed)) (pattern (next seed) k)

theorem bit_small {seed : Nat} (small : seed < 536870912) : bit seed < 896 := by
  unfold bit; omega

theorem next_small (seed : Nat) : next seed < 536870912 := Nat.mod_lt _ (by decide)

theorem bit_returns (seed : Nat) :
    «bit/1» (.integer seed) = .ok (.integer (bit seed : Nat)) := by
  have product : (seed : Int) * 896 = ((seed * 896 : Nat) : Int) := by omega
  have shifted := bsr_returns (seed * 896) 29
  rw [show (2 : Nat) ^ 29 = 536870912 by decide] at shifted
  simp only [Int.cast_ofNat_Int] at shifted
  simp only [«bit/1», ok_bind, Erlang.erlang.«*/2_integers», product, shifted, bit]

theorem next_returns (seed : Nat) :
    «next/1» (.integer seed) = .ok (.integer (next seed : Nat)) := by
  have sum : (seed : Int) * 331804573 + 1 = ((seed * 331804573 + 1 : Nat) : Int) := by omega
  have masked := Erlang.erlang.«band/2_mask» ((seed * 331804573 + 1 : Nat) : Int) 29 (by omega)
  rw [show (2 ^ 29 - 1 : Int) = 536870911 by decide, show (2 ^ 29 : Int) = 536870912 by decide,
    show ((seed * 331804573 + 1 : Nat) : Int) % 536870912 =
      (((seed * 331804573 + 1) % 536870912 : Nat) : Int) by omega] at masked
  simp only [«next/1», ok_bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», sum, masked, next]

theorem bor_returns (x y : Nat) :
    Erlang.erlang.«bor/2» (.integer x) (.integer y) = .ok (.integer ((x ||| y : Nat) : Int)) := rfl

theorem or_oneBit (w : Block) (p : Nat) :
    orBlock w (oneBit p) = update w (p / 56) (w (p / 56) ||| 2 ^ (p % 56)) := by
  funext j
  by_cases same : j = p / 56 <;> simp [orBlock, oneBit, update, same]

theorem set_all_returns (k : Nat) : ∀ (w : Block) (seed : Nat), seed < 536870912 →
    «set_all/3» (block w) (.integer seed) (.integer k) = .ok (block (orBlock w (pattern seed k))) := by
  induction k with
  | zero =>
    intro w seed _
    rw [«set_all/3».eq_def]
    simp [pattern, orBlock_none, pure, Except.pure]
  | succ k ih =>
    intro w seed small
    have place : bit seed / 56 < 16 := by have := bit_small small; omega
    have old := element_tuple (f := fun j => .integer (w j : Nat)) place
    have one := bsl_returns 1 (bit seed % 56)
    have quotient : ((bit seed : Nat) : Int) / 56 = ((bit seed / 56 : Nat) : Int) := by omega
    have remainder : ((bit seed : Nat) : Int) % 56 = ((bit seed % 56 : Nat) : Int) := by omega
    have divided := Erlang.erlang.«div/2_nonneg» (bit seed) 56 (by omega) (by decide)
    have modulo := Erlang.erlang.«rem/2_nonneg» (bit seed) 56 (by omega) (by decide)
    have fewer : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
    have others := ih (orBlock w (oneBit (bit seed))) (next seed) (next_small seed)
    rw [quotient] at divided
    rw [remainder] at modulo
    rw [Nat.one_mul] at one
    simp only [Int.cast_ofNat_Int] at one
    rw [«set_all/3».eq_def]
    split
    · rename_i zero; injection zero; omega
    · have new : tuple 16 (update (fun j => .integer (w j : Nat)) (bit seed / 56)
          (.integer ((w (bit seed / 56) ||| 2 ^ (bit seed % 56) : Nat) : Int))) =
          block (orBlock w (oneBit (bit seed))) := by
        rw [or_oneBit, block]
        refine tuple_congr fun j _ => ?_
        by_cases same : j = bit seed / 56 <;> simp [update, same]
      simp only [bit_returns, next_returns, ok_bind, divided, modulo, block,
        Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», old, one, bor_returns,
        setelement_tuple place, fewer]
      rw [new, others, pattern, orBlock_assoc]
      rfl

/-- Whether a bit is set is whether setting it changes nothing. -/
theorem bit_set (x r : Nat) : x / 2 ^ r % 2 = 1 ↔ x ||| 2 ^ r = x := by
  have test : x.testBit r = true ↔ x / 2 ^ r % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp
  rw [← test]
  constructor
  · intro set
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases same : r = i
    · subst same; simp [set]
    · simp [same]
  · intro same
    rw [← same, Nat.testBit_or, Nat.testBit_two_pow]
    simp

/-- A block that has some bits already is left alone by each of them. -/
theorem or_both (w a b : Block) :
    orBlock w (orBlock a b) = w ↔ orBlock w a = w ∧ orBlock w b = w := by
  constructor
  · intro both
    constructor
    · rw [← both, orBlock_assoc, orBlock_comm (orBlock a b) a, ← orBlock_assoc a a b, orBlock_self]
    · rw [← both, orBlock_assoc, orBlock_assoc a b b, orBlock_self]
  · rintro ⟨one, other⟩
    rw [← orBlock_assoc, one, other]

theorem has_oneBit (w : Block) (p : Nat) :
    orBlock w (oneBit p) = w ↔ w (p / 56) / 2 ^ (p % 56) % 2 = 1 := by
  rw [bit_set, or_oneBit]
  constructor
  · intro same
    have := congrFun same (p / 56)
    simpa [update] using this
  · intro same
    funext j
    by_cases at_word : j = p / 56 <;> simp [update, at_word, same]

theorem all_set_returns (k : Nat) : ∀ (w : Block) (seed : Nat), seed < 536870912 →
    ∃ answer : Bool, «all_set?/3» (block w) (.integer seed) (.integer k) =
        .ok (if answer then Term.true else Term.false) ∧
      (answer = true ↔ orBlock w (pattern seed k) = w) := by
  induction k with
  | zero =>
    intro w seed _
    refine ⟨true, ?_, by simp [pattern, orBlock_none]⟩
    rw [«all_set?/3».eq_def]
    simp [pure, Except.pure]
  | succ k ih =>
    intro w seed small
    have place : bit seed / 56 < 16 := by have := bit_small small; omega
    have old := element_tuple (f := fun j => .integer (w j : Nat)) place
    have quotient : ((bit seed : Nat) : Int) / 56 = ((bit seed / 56 : Nat) : Int) := by omega
    have remainder : ((bit seed : Nat) : Int) % 56 = ((bit seed % 56 : Nat) : Int) := by omega
    have divided := Erlang.erlang.«div/2_nonneg» (bit seed) 56 (by omega) (by decide)
    have modulo := Erlang.erlang.«rem/2_nonneg» (bit seed) 56 (by omega) (by decide)
    have fewer : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
    have masked := Erlang.erlang.«band/2_mask»
      ((w (bit seed / 56) / 2 ^ (bit seed % 56) : Nat) : Int) 1 (Int.natCast_nonneg _)
    rw [quotient] at divided
    rw [remainder] at modulo
    simp only [show (2 ^ 1 - 1 : Int) = 1 by decide] at masked
    obtain ⟨answer, returned, means⟩ := ih w (next seed) (next_small seed)
    have step : «all_set?/3» (block w) (.integer seed) (.integer (k + 1 : Nat)) =
        Except.andAlso (.ok (if w (bit seed / 56) / 2 ^ (bit seed % 56) % 2 = 1
          then Term.true else Term.false))
          (.ok (if answer then Term.true else Term.false)) := by
      rw [«all_set?/3».eq_def]
      split
      · rename_i zero; injection zero; omega
      · have flag : ((w (bit seed / 56) / 2 ^ (bit seed % 56) : Nat) : Int) % 2 ^ 1 = 1 ↔
            w (bit seed / 56) / 2 ^ (bit seed % 56) % 2 = 1 := by omega
        simp only [bit_returns, next_returns, ok_bind, divided, modulo, block,
          Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», old, bsr_returns, masked,
          fewer, Erlang.erlang.«==/2_integers», flag]
        rw [← returned]
        rfl
    rw [step]
    by_cases set : w (bit seed / 56) / 2 ^ (bit seed % 56) % 2 = 1
    · refine ⟨answer, by simp [set], ?_⟩
      rw [pattern, or_both, has_oneBit, means]
      simp [set]
    · refine ⟨false, by simp [set], ?_⟩
      rw [pattern, or_both, has_oneBit]
      simp [set]

/-! Whole filters. -/

theorem sized_returns {n k : Nat} (size : Size n k) :
    «sized/2» (.integer n) (.integer k) = .ok (filter n k noBits) := by
  obtain ⟨some, most, one, many⟩ := size
  unfold «sized/2»
  simp [show (1 : Int) ≤ n by omega, show (n : Int) ≤ 33554432 by omega,
    show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega, shift_returns,
    empty_returns (level n) 0 n some (level_fits most), -Int.natCast_mul]

theorem hash_returns (item : Term) :
    ∃ h : Nat, Elixir.Probably.Hash.«hash/1» item = .ok (.integer h) ∧ h < 2 ^ 58 := by
  obtain ⟨a, first, aBound⟩ :=
    Erlang.erlang.phash2_range_bounded item (2 ^ 32) (by decide) (by decide)
  obtain ⟨b, second, bBound⟩ :=
    Erlang.erlang.phash2_range_bounded (.tuple #[.atom "probably", item]) (2 ^ 32) (by decide)
      (by decide)
  have first' : Erlang.erlang.«phash2/2» item (.integer 4294967296) = .ok (.integer a) := first
  have second' : Erlang.erlang.«phash2/2» (.tuple #[.atom "probably", item])
      (.integer 4294967296) = .ok (.integer b) := second
  refine ⟨(a <<< 26) ||| (b >>> 6), ?_, ?_⟩
  · have left : Erlang.erlang.«bsl/2» (.integer a) (.integer 26) =
        .ok (.integer ((a <<< 26 : Nat) : Int)) := rfl
    have right : Erlang.erlang.«bsr/2» (.integer b) (.integer 6) =
        .ok (.integer ((b >>> 6 : Nat) : Int)) := rfl
    unfold Elixir.Probably.Hash.«hash/1»
    simp only [first', second', bind, Except.bind, left, right]
    rfl
  · apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq]; omega
    · rw [Nat.shiftRight_eq_div_pow]; omega

/-- The bits that a hash sets in a filter of `n` blocks. -/
def hashBits (n k h : Nat) : Bits :=
  fun i => if i = h % n then pattern (h / 536870912) k else noBlock

theorem or_hashBits (w : Bits) (n k h : Nat) : orBits w (hashBits n k h) =
    update w (h % n) (orBlock (w (h % n)) (pattern (h / 536870912) k)) := by
  funext i
  by_cases same : i = h % n <;> simp [orBits, hashBits, update, same, orBlock_none]

theorem has_hashBits (w : Bits) (n k h : Nat) : orBits w (hashBits n k h) = w ↔
    orBlock (w (h % n)) (pattern (h / 536870912) k) = w (h % n) := by
  rw [or_hashBits]
  constructor
  · intro same
    have := congrFun same (h % n)
    simpa [update] using this
  · intro same
    funext i
    by_cases here : i = h % n <;> simp [update, here, same]

/-- What both adding and looking up a hash start with. -/
theorem locate {n k h : Nat} (size : Size n k) (small : h < 2 ^ 58) (w : Bits) :
    Erlang.erlang.«rem/2» (.integer h) (.integer n) = .ok (.integer ((h % n : Nat) : Int)) ∧
    Erlang.erlang.«bsr/2» (.integer h) (.integer 29) =
      .ok (.integer ((h / 536870912 : Nat) : Int)) ∧
    h / 536870912 < 536870912 ∧
    «fetch/3» (tree w (level n) 0 n) (.integer (5 * level n : Nat)) (.integer ((h % n : Nat) : Int)) =
      .ok (block (w (h % n))) ∧
    ∀ v, «store/4» (tree w (level n) 0 n) (.integer (5 * level n : Nat))
        (.integer ((h % n : Nat) : Int)) (block v) =
      .ok (tree (update w (h % n) v) (level n) 0 n) := by
  obtain ⟨some, most, one, many⟩ := size
  have within : h % n < n := Nat.mod_lt _ some
  have fits := level_fits most
  have alone : h % n % 2 ^ (5 * (level n + 1)) = h % n := Nat.mod_eq_of_lt (by omega)
  have read := fetch_returns w (h % n) (level n) 0 n (by omega)
  have write := fun v => store_returns w v (h % n) (level n) 0 n (by omega)
  simp only [alone, Nat.zero_add] at read write
  refine ⟨?_, ?_, by omega, read, write⟩
  · rw [Erlang.erlang.«rem/2_nonneg» _ _ (by omega) (by omega)]; rfl
  · have shifted := bsr_returns h 29
    rw [show (2 : Nat) ^ 29 = 536870912 by decide] at shifted
    exact shifted

theorem add_hash_returns {n k h : Nat} (size : Size n k) (small : h < 2 ^ 58) (w : Bits) :
    «add_hash/2» (filter n k w) (.integer h) = .ok (filter n k (orBits w (hashBits n k h))) := by
  obtain ⟨index, seed, seed_small, read, write⟩ := locate size small w
  obtain ⟨answer, all_set, means⟩ := all_set_returns k (w (h % n)) _ seed_small
  have set := set_all_returns k (w (h % n)) _ seed_small
  obtain ⟨some, most, one, many⟩ := size
  have small' : (h : Int) < 288230376151711744 := by omega
  rw [← has_hashBits] at means
  unfold «add_hash/2»
  simp only [Term.getMapKeys]
  simp [show (1 : Int) ≤ n by omega, show (n : Int) ≤ 33554432 by omega,
    show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega, small']
  simp only [ok_bind, index, seed, shift_returns, read, all_set]
  cases answer with
  | true => simp [means.mp rfl]
  | false =>
    simp [set, write, or_hashBits, -Int.natCast_mul, -Int.natCast_emod, -Int.natCast_ediv]

theorem member_hash_returns {n k h : Nat} (size : Size n k) (small : h < 2 ^ 58) (w : Bits) :
    ∃ answer : Bool, «member_hash?/2» (filter n k w) (.integer h) =
        .ok (if answer then Term.true else Term.false) ∧
      (answer = true ↔ orBits w (hashBits n k h) = w) := by
  obtain ⟨index, seed, seed_small, read, _⟩ := locate size small w
  obtain ⟨answer, all_set, means⟩ := all_set_returns k (w (h % n)) _ seed_small
  obtain ⟨some, most, one, many⟩ := size
  have small' : (h : Int) < 288230376151711744 := by omega
  refine ⟨answer, ?_, by rw [means, has_hashBits]⟩
  unfold «member_hash?/2»
  simp only [Term.getMapKeys]
  simp [show (1 : Int) ≤ n by omega, show (n : Int) ≤ 33554432 by omega,
    show (1 : Int) ≤ k by omega, show (k : Int) ≤ 32 by omega, small']
  simp only [ok_bind, index, seed, shift_returns, read, all_set]
  rfl

/-- The bits of an item. -/
noncomputable def itemBits (n k : Nat) (item : Term) : Bits :=
  hashBits n k (hash_returns item).choose

/-- The bits of a list of items. -/
noncomputable def listBits (n k : Nat) : List Term → Bits
  | [] => noBits
  | item :: items => orBits (itemBits n k item) (listBits n k items)

theorem listBits_append (n k : Nat) (left right : List Term) :
    listBits n k (left ++ right) = orBits (listBits n k left) (listBits n k right) := by
  induction left with
  | nil => rw [listBits, orBits_comm, orBits_none]; rfl
  | cons item left ih => simp only [List.cons_append, listBits, ih, orBits_assoc]

theorem add_returns {n k : Nat} (size : Size n k) (w : Bits) (item : Term) :
    «add/2» (filter n k w) item = .ok (filter n k (orBits w (itemBits n k item))) := by
  obtain ⟨hashed, small⟩ := (hash_returns item).choose_spec
  have added := add_hash_returns size small w
  unfold itemBits «add/2»
  generalize (hash_returns item).choose = h at *
  simp [Term.getMapKeys, hashed, added]

/-- An item is a member when adding it would change nothing. -/
theorem member_returns {n k : Nat} (size : Size n k) (w : Bits) (item : Term) :
    ∃ answer : Bool, «member?/2» (filter n k w) item =
        .ok (if answer then Term.true else Term.false) ∧
      (answer = true ↔ orBits w (itemBits n k item) = w) := by
  obtain ⟨hashed, small⟩ := (hash_returns item).choose_spec
  obtain ⟨answer, returned, means⟩ := member_hash_returns size small w
  refine ⟨answer, ?_, means⟩
  unfold «member?/2»
  generalize (hash_returns item).choose = h at *
  simp [Term.getMapKeys, hashed, returned]

theorem add_all_returns {n k : Nat} (size : Size n k) (items : List Term) : ∀ w : Bits,
    «add_all/2» (filter n k w) (Term.list items) =
      .ok (filter n k (orBits w (listBits n k items))) := by
  induction items with
  | nil =>
    intro w
    rw [«add_all/2».eq_def]
    simp [Term.getMapKeys, listBits, orBits_none]
  | cons item items ih =>
    intro w
    rw [«add_all/2».eq_def]
    simp [Term.getMapKeys, add_returns size, ih, listBits, orBits_assoc]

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

end BloomProof
