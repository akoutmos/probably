module

public import BlocksChanges
public import SubsetLemmas
public import MinHashShape

@[expose] public section

namespace MinHashProof
open Lynx BlocksProof ItemsProof Elixir.Probably.MinHash

/-! Adding and merging take the highest value of each slot. -/

/-- Merge two sketches. -/
abbrev join (w v : Bits) : Bits := joinBits max w v

theorem join_comm (w v : Bits) : join w v = join v w := by
  funext i j; exact Nat.max_comm _ _
theorem join_assoc (w v u : Bits) : join (join w v) u = join w (join v u) := by
  funext i j; exact Nat.max_assoc _ _ _
theorem join_self (w : Bits) : join w w = w := by funext i j; exact Nat.max_self _
theorem join_none (w : Bits) : join w noBits = w := by funext i j; exact Nat.max_zero _

theorem join_good {w v : Bits} (hw : Good w) (hv : Good v) : Good (join w v) :=
  fun i j => Nat.max_lt.mpr ⟨hw i j, hv i j⟩

/-- The slot of a hash among `16 * a`, and its value there. -/
def slotOf (a h : Nat) : Nat := h % (a * 16)
def valueOf (a h : Nat) : Nat := h / (a * 16) + 1

/-- The sketch of one hash. -/
def mark (a h : Nat) : Bits :=
  fun i j => if i = slotOf a h / 16 ∧ j = slotOf a h % 16 then valueOf a h else 0

theorem mark_good {a h : Nat} (size : Size a) (small : h < 2 ^ 58) : Good (mark a h) := by
  intro i j
  have := size.some
  have : h / (a * 16) ≤ h / 16 := Nat.div_le_div_left (by omega) (by decide)
  unfold mark valueOf
  split
  · omega
  · exact Nat.two_pow_pos 56

theorem join_mark (w : Bits) (a h : Nat) : join w (mark a h) =
    update w (slotOf a h / 16) (update (w (slotOf a h / 16)) (slotOf a h % 16)
      (max (w (slotOf a h / 16) (slotOf a h % 16)) (valueOf a h))) := by
  funext i j
  by_cases block : i = slotOf a h / 16
  · by_cases word : j = slotOf a h % 16 <;> simp [joinBits, mark, update, block, word]
  · simp [joinBits, mark, update, block]

theorem add_hash_returns {a h : Nat} (size : Size a) (small : h < 2 ^ 58) (w : Bits) :
    «add_hash/2» (sketch a w) (.integer h) = .ok (sketch a (join w (mark a h))) := by
  have some := size.some
  have within : slotOf a h / 16 < a := by
    have := Nat.mod_lt h (show 0 < a * 16 by omega)
    unfold slotOf; omega
  have short : slotOf a h % 16 < 16 := Nat.mod_lt _ (by decide)
  have slot : ((h : Int) % ((a * 16 : Nat) : Int)) = ((slotOf a h : Nat) : Int) := by
    unfold slotOf; rw [← Int.natCast_emod]
  have value : ((h : Int) / ((a * 16 : Nat) : Int)) + 1 = ((valueOf a h : Nat) : Int) := by
    unfold valueOf; rw [← Int.natCast_ediv]; rfl
  have index : ((slotOf a h : Nat) : Int) / 16 = ((slotOf a h / 16 : Nat) : Int) := by omega
  have at_word : ((slotOf a h : Nat) : Int) % 16 = ((slotOf a h % 16 : Nat) : Int) := by omega
  have picked := Erlang.erlang.«rem/2_nonneg» (h : Int) ((a * 16 : Nat) : Int) (by omega) (by omega)
  have divided := Erlang.erlang.«div/2_nonneg» (h : Int) ((a * 16 : Nat) : Int) (by omega) (by omega)
  have block_of := Erlang.erlang.«div/2_nonneg» ((slotOf a h : Nat) : Int) 16 (by omega) (by decide)
  have word_of := Erlang.erlang.«rem/2_nonneg» ((slotOf a h : Nat) : Int) 16 (by omega) (by decide)
  rw [slot] at picked
  rw [index] at block_of
  rw [at_word] at word_of
  have small' : (h : Int) < 288230376151711744 := by omega
  have marked := join_mark w a h
  generalize slotOf a h / 16 = i at *
  generalize slotOf a h % 16 = j at *
  generalize valueOf a h = x at *
  have read := fetch_returns size.count within w
  have old := element_tuple (f := fun j => .integer (w i j : Nat)) short
  have new := setelement_tuple (f := fun j => .integer (w i j : Nat)) (v := .integer (x : Nat)) short
  unfold «add_hash/2»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, size_of size, small']
  simp only [ok_bind, picked, divided, Erlang.erlang.«+/2_integers», value, block_of, word_of, read,
    block, old, Erlang.erlang.«>=/2_integers», Int.ofNat_le]
  by_cases high : x ≤ w i j
  · have same : join w (mark a h) = w := by
      rw [marked, Nat.max_eq_left high]
      funext k l
      by_cases block : k = i
      · by_cases word : l = j <;> simp [update, block, word]
      · simp [update, block]
    simp only [high, ite_true, same, Term.true]
  · have put : tuple 16 (update (fun j => .integer (w i j : Nat)) j (.integer (x : Nat))) =
        block (update (w i) j x) := by
      refine tuple_congr fun k _ => ?_
      by_cases here : k = j <;> simp [update, here]
    rw [Nat.max_eq_right (by omega)] at marked
    have write := store_returns size.count within w (update (w i) j x)
    rw [put] at new
    simp only [block] at new write
    simp only [high, ite_false, Term.false, new, ok_bind, write, marked]

/-- The hash of an item. -/
noncomputable def hashOf (item : Term) : Nat := (hash_returns item).choose

theorem add_returns {a : Nat} (size : Size a) (w : Bits) (item : Term) :
    «add/2» (sketch a w) item = .ok (sketch a (join w (mark a (hashOf item)))) := by
  obtain ⟨hashed, small⟩ := (hash_returns item).choose_spec
  have added := add_hash_returns size small w
  unfold hashOf «add/2»
  generalize (hash_returns item).choose = h at *
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, hashed, added]

theorem item_good {a : Nat} (size : Size a) (item : Term) : Good (mark a (hashOf item)) :=
  mark_good size (hash_returns item).choose_spec.2

/-- The sketch of a list of items. -/
noncomputable def listMarks (a : Nat) : List Term → Bits
  | [] => noBits
  | item :: items => join (mark a (hashOf item)) (listMarks a items)

theorem listMarks_good {a : Nat} (size : Size a) (items : List Term) : Good (listMarks a items) := by
  induction items with
  | nil => exact noBits_good
  | cons item items ih => exact join_good (item_good size item) ih

theorem listMarks_append (a : Nat) (left right : List Term) :
    listMarks a (left ++ right) = join (listMarks a left) (listMarks a right) := by
  induction left with
  | nil => rw [listMarks, join_comm, join_none]; rfl
  | cons item left ih => simp only [List.cons_append, listMarks, ih, join_assoc]

theorem add_all_returns {a : Nat} (size : Size a) (items : List Term) : ∀ w : Bits,
    «add_all/2» (sketch a w) (Term.list items) = .ok (sketch a (join w (listMarks a items))) := by
  induction items with
  | nil =>
    intro w
    rw [«add_all/2».eq_def]
    simp only [Term.getMapKeys]
    simp [listMarks, join_none]
  | cons item items ih =>
    intro w
    rw [«add_all/2».eq_def]
    simp only [Term.getMapKeys]
    simp [-Int.natCast_mul, add_returns size, ih, listMarks, join_assoc]

theorem new_returns {m a : Nat} (some : 1 ≤ m) (most : m ≤ 65536) (rounded : (m + 15) / 16 = a) :
    «new/1» (.integer m) = .ok (sketch a noBits) := by
  have size : Size a := ⟨by omega, by omega⟩
  have made := BlocksProof.new_returns size.count
  have quotient : ((m : Int) + 16 - 1).tdiv 16 = a := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have slots : (a : Int) * 16 = ((a * 16 : Nat) : Int) := by omega
  unfold «new/1»
  simp [-Int.natCast_mul, show (1 : Int) ≤ m by omega, show (m : Int) ≤ 65536 by omega, quotient,
    made, slots]

/-! Merging. -/

theorem max_words_returns (n : Nat) : ∀ w v : Block,
    Elixir.Probably.Blocks.«max_words/2» (Term.list (entries n fun j => .integer (w j : Nat)))
        (Term.list (entries n fun j => .integer (v j : Nat))) =
      .ok (Term.list (entries n fun j => .integer (max (w j) (v j) : Nat))) := by
  induction n with
  | zero => intro w v; rw [Elixir.Probably.Blocks.«max_words/2».eq_def]; simp [entries]
  | succ n ih =>
    intro w v
    have rest := ih (fun j => w (j + 1)) fun j => v (j + 1)
    have top : max ((w 0 : Nat) : Int) (v 0 : Int) = ((max (w 0) (v 0) : Nat) : Int) := by omega
    rw [Elixir.Probably.Blocks.«max_words/2».eq_def]
    simp only [entries, Erlang.erlang.«max/2_integers», top, ok_bind, rest]
    rfl

theorem max_merges : Merges (.atom "max") max := by
  intro w v
  unfold Elixir.Probably.Blocks.«merge_block/3» block
  simp only [to_list_returns, ok_bind, max_words_returns]
  exact to_tuple_returns _ (by decide)

theorem merge_returns {a : Nat} (size : Size a) (w v : Bits) :
    «merge/2» (sketch a w) (sketch a v) = .ok (sketch a (join w v)) := by
  have merged := BlocksProof.merge_returns max_merges size.count w v
  unfold «merge/2»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, size_of size, merged, Erlang.erlang.«and/2»]

end MinHashProof
