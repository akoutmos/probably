module

public import NewLemmas
public import SubsetLemmas
public import Elixir.Probably.BinaryFuseLawsTest

@[expose] public section

namespace FuseProof
open Lynx BytesProof ItemsProof Elixir.Probably.BinaryFuse Elixir.Probably.BinaryFuseLawsTest

/-! What the laws need on top of the functions themselves. -/

theorem bits_valid {bits : Term} (valid : «bits?/1» bits = .ok Term.true) :
    ∃ b : Nat, bits = .integer b ∧ (b = 8 ∨ b = 16) := by
  unfold «bits?/1» at valid
  cases bits with
  | integer n =>
    by_cases eight : n = 8
    · exact ⟨8, by rw [eight]; rfl, .inl rfl⟩
    by_cases sixteen : n = 16
    · exact ⟨16, by rw [sixteen]; rfl, .inr rfl⟩
    simp [eight, sixteen] at valid
  | _ => simp at valid

/-- A filter has every item that it was made from. -/
theorem new_member {bits : Nat} (either : bits = 8 ∨ bits = 16) {items : List Term} {item : Term}
    (mem : item ∈ items) : ∃ f, «new/2» (Term.list items) (.integer bits) = .ok f ∧
      «member?/2» f item = .ok Term.true := by
  obtain ⟨seed, wide, segments, table, hs, good, same, _, _, made⟩ := new_returns either items
  refine ⟨_, made, ?_⟩
  have has : hashOf item ∈ hs := (same _).mpr (List.mem_map.mpr ⟨item, mem, rfl⟩)
  rw [member_returns good (hash_is item)]
  by_cases here : found bits seed wide segments table (hashOf item) = true
  · rw [ite_eq_left (.inl here)]
  · rw [ite_eq_left (.inr (List.mem_filter.mpr ⟨has, by simp [here]⟩))]

/-- Lists with the same items give the same filter. -/
theorem new_same {bits : Nat} (either : bits = 8 ∨ bits = 16) {xs ys : List Term}
    (left : ∀ x ∈ xs, x ∈ ys) (right : ∀ y ∈ ys, y ∈ xs) :
    «new/2» (Term.list xs) (.integer bits) = «new/2» (Term.list ys) (.integer bits) := by
  obtain ⟨_, _, _, _, as, _, sameA, upA, madeA, _⟩ := new_returns either xs
  obtain ⟨_, _, _, _, bs, _, sameB, upB, madeB, _⟩ := new_returns either ys
  have : as = bs := up_ext upA upB fun h => by
    rw [sameA, sameB, List.mem_map, List.mem_map]
    exact ⟨fun ⟨x, mem, is⟩ => ⟨x, left x mem, is⟩, fun ⟨y, mem, is⟩ => ⟨y, right y mem, is⟩⟩
  rw [madeA, madeB, this]

/-! The textbook version. -/

theorem power_returns (n : Nat) : «power/1» (.integer n) = .ok (.integer (2 ^ n : Nat)) := by
  induction n with
  | zero => rw [«power/1».eq_def]; rfl
  | succ n ih =>
    have less : ((n + 1 : Nat) : Int) - 1 = n := by omega
    have twice := mul_nat 2 (2 ^ n)
    simp only [Int.cast_ofNat_Int] at twice
    rw [«power/1».eq_def]
    split
    · rename_i same; simp at same; omega
    · simp only [Erlang.erlang.«-/2_integers», less, ok_bind, ih, twice, Nat.pow_succ, Nat.mul_comm]

theorem div_nat (a b : Nat) (some : b ≠ 0) : Erlang.erlang.«div/2» (.integer a) (.integer b) =
    .ok (.integer (a / b : Nat)) := by
  rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by omega)]; simp

theorem rem_nat (a b : Nat) (some : b ≠ 0) : Erlang.erlang.«rem/2» (.integer a) (.integer b) =
    .ok (.integer (a % b : Nat)) := by
  have some' : (b : Int) ≠ 0 := by omega
  simp [Erlang.erlang.«rem/2», some, Int.tmod_eq_emod_of_nonneg]

theorem simple_cell {bits count p : Nat} {table : List UInt8} (either : bits = 8 ∨ bits = 16)
    (size : 8 * table.length = bits * count) (within : p < count) :
    «cell/3» (bin table) (.integer bits) (.integer p) = .ok (.integer (cell bits table p)) := by
  rcases either with rfl | rfl
  · unfold «cell/3» cell
    exact at_returns (by omega)
  · have left := at_returns (show 2 * p < table.length by omega)
    have right := at_returns (show 2 * p + 1 < table.length by omega)
    have twice := mul_nat 2 p
    have high := mul_nat (table.getD (2 * p) 0).toNat 256
    have next := add_nat (2 * p) 1
    simp only [Int.cast_ofNat_Int] at twice high next
    unfold «cell/3» cell
    simp only [Int.cast_ofNat_Int, twice, ok_bind, left, high, next, right, add_nat]
    rw [Nat.mul_comm 256]
    rfl

theorem has_numbers (h : Nat) (hs : List Nat) :
    Elixir.Probably.LawHelpers.«has?/2» (numbers hs) (.integer h) =
      .ok (if h ∈ hs then Term.true else Term.false) := by
  induction hs with
  | nil => rw [Elixir.Probably.LawHelpers.«has?/2».eq_def]; rfl
  | cons k hs ih =>
    rw [show numbers (k :: hs) = .cons (.integer k) (numbers hs) from rfl,
      Elixir.Probably.LawHelpers.«has?/2».eq_def]
    by_cases same : h = k
    · subst same; simp
    · simp [ih, same, Int.ofNat_inj]

theorem textbook_returns {bits seed wide segments : Nat} {table : List UInt8} {rest : List Nat}
    (good : Good bits seed wide segments table rest) (item : Term) :
    «textbook?/7» (.integer bits) (.integer seed) (.integer wide) (.integer segments) (bin table)
        (numbers rest) item =
      .ok (if found bits seed wide segments table (hashOf item) ∨ hashOf item ∈ rest
        then Term.true else Term.false) := by
  have power : 2 ^ wide ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have power' : 2 ^ (58 - bits) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have top := div_nat (one seed (hashOf item) * segments) 4294967296 (by decide)
  have half := div_nat (other seed (hashOf item)) 65536 (by decide)
  have next := add_nat (segment seed segments (hashOf item)) 1
  have last := add_nat (segment seed segments (hashOf item)) 2
  have less : (58 : Int) - bits = ((58 - bits : Nat) : Int) := by
    rcases good.either with rfl | rfl <;> rfl
  simp only [Int.cast_ofNat_Int] at top half next last
  obtain ⟨a, b, c⟩ := inside (seed := seed) good.shape (hashOf item)
  have cellA := simple_cell good.either good.size a
  have cellB := simple_cell good.either good.size b
  have cellC := simple_cell good.either good.size c
  unfold first at cellA
  unfold second at cellB
  unfold third at cellC
  unfold «textbook?/7»
  simp only [hash_is, one_is seed (hashOf item), other_is seed (hashOf item), power_returns, ok_bind, mul_nat, top]
  rw [show one seed (hashOf item) * segments / 4294967296 = segment seed segments (hashOf item)
    from rfl]
  simp only [mul_nat, rem_nat _ _ power, add_nat, next, last, half, cellA, cellB, cellC, ok_bind,
    xor_nat, Erlang.erlang.«-/2_integers», less, power_returns, div_nat _ _ power', has_numbers]
  rw [show found bits seed wide segments table (hashOf item) = decide
    (cell bits table (segment seed segments (hashOf item) * 2 ^ wide +
        one seed (hashOf item) % 2 ^ wide) ^^^
      (cell bits table ((segment seed segments (hashOf item) + 1) * 2 ^ wide +
          other seed (hashOf item) % 2 ^ wide) ^^^
        cell bits table ((segment seed segments (hashOf item) + 2) * 2 ^ wide +
          other seed (hashOf item) / 65536 % 2 ^ wide)) = hashOf item / 2 ^ (58 - bits)) from rfl]
  generalize cell bits table _ ^^^ _ = x
  generalize hashOf item / 2 ^ (58 - bits) = y
  by_cases same : x = y
  · subst same; simp
  · simp [Erlang.erlang.«=:=/2», Int.ofNat_inj, same]

end FuseProof
