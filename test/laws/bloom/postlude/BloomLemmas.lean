module

public import BlocksChanges
public import ItemLemmas
public import BloomShape

@[expose] public section

namespace BloomProof
open Lynx BlocksProof ItemsProof Elixir.Probably.Bloom

/-! Adding and merging are a bitwise "or". -/

def orBlock (a b : Block) : Block := fun j => a j ||| b j
def orBits (a b : Bits) : Bits := fun i => orBlock (a i) (b i)

theorem orBlock_comm (a b : Block) : orBlock a b = orBlock b a := by
  funext j; exact Nat.or_comm _ _
theorem orBlock_assoc (a b c : Block) : orBlock (orBlock a b) c = orBlock a (orBlock b c) := by
  funext j; exact Nat.or_assoc _ _ _
theorem orBlock_self (a : Block) : orBlock a a = a := by funext j; exact Nat.or_self _
theorem orBlock_none (a : Block) : orBlock a noBlock = a := by funext j; exact Nat.or_zero _

theorem orBits_comm (a b : Bits) : orBits a b = orBits b a := by
  funext i; exact orBlock_comm _ _
theorem orBits_assoc (a b c : Bits) : orBits (orBits a b) c = orBits a (orBits b c) := by
  funext i; exact orBlock_assoc _ _ _
theorem orBits_self (a : Bits) : orBits a a = a := by funext i; exact orBlock_self _
theorem orBits_none (a : Bits) : orBits a noBits = a := by funext i; exact orBlock_none _

/-- Bits that are in already change nothing. -/
theorem absorb (a b c : Bits) : orBits (orBits a (orBits b c)) b = orBits a (orBits b c) := by
  rw [orBits_assoc, orBits_comm (orBits b c) b, ← orBits_assoc b b c, orBits_self]

theorem keep {a b : Bits} (has : orBits a b = a) (more : Bits) :
    orBits (orBits a more) b = orBits a more := by
  rw [orBits_assoc, orBits_comm more b, ← orBits_assoc, has]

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
  unfold «sized/2»
  simp [size_of size, new_returns size.blocks]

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
theorem locate {n k h : Nat} (size : Size n k) (small : h < 2 ^ 58) :
    Erlang.erlang.«rem/2» (.integer h) (.integer n) = .ok (.integer ((h % n : Nat) : Int)) ∧
    Erlang.erlang.«bsr/2» (.integer h) (.integer 29) =
      .ok (.integer ((h / 536870912 : Nat) : Int)) ∧
    h / 536870912 < 536870912 ∧ h % n < n := by
  have some := size.blocks.some
  refine ⟨?_, ?_, by omega, Nat.mod_lt _ some⟩
  · rw [Erlang.erlang.«rem/2_nonneg» _ _ (by omega) (by omega)]; rfl
  · have shifted := bsr_returns h 29
    rw [show (2 : Nat) ^ 29 = 536870912 by decide] at shifted
    exact shifted

theorem add_hash_returns {n k h : Nat} (size : Size n k) (small : h < 2 ^ 58) (w : Bits) :
    «add_hash/2» (filter n k w) (.integer h) = .ok (filter n k (orBits w (hashBits n k h))) := by
  obtain ⟨index, seed, seed_small, within⟩ := locate size small
  have read := fetch_returns size.blocks within w
  have write := store_returns size.blocks within w
  obtain ⟨answer, all_set, means⟩ := all_set_returns k (w (h % n)) _ seed_small
  have set := set_all_returns k (w (h % n)) _ seed_small
  have small' : (h : Int) < 288230376151711744 := by omega
  rw [← has_hashBits] at means
  unfold «add_hash/2»
  simp only [Term.getMapKeys]
  simp [size_of size, small']
  simp only [ok_bind, index, seed, read, all_set]
  cases answer with
  | true => simp [means.mp rfl]
  | false =>
    simp [set, write, or_hashBits, -Int.natCast_mul, -Int.natCast_emod, -Int.natCast_ediv]

theorem member_hash_returns {n k h : Nat} (size : Size n k) (small : h < 2 ^ 58) (w : Bits) :
    ∃ answer : Bool, «member_hash?/2» (filter n k w) (.integer h) =
        .ok (if answer then Term.true else Term.false) ∧
      (answer = true ↔ orBits w (hashBits n k h) = w) := by
  obtain ⟨index, seed, seed_small, within⟩ := locate size small
  have read := fetch_returns size.blocks within w
  obtain ⟨answer, all_set, means⟩ := all_set_returns k (w (h % n)) _ seed_small
  have small' : (h : Int) < 288230376151711744 := by omega
  refine ⟨answer, ?_, by rw [means, has_hashBits]⟩
  unfold «member_hash?/2»
  simp only [Term.getMapKeys]
  simp [size_of size, small']
  simp only [ok_bind, index, seed, read, all_set]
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
