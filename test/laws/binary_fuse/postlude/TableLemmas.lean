module

public import FuseShape
public import HashLemmas

@[expose] public section

namespace FuseProof
open Lynx BytesProof Elixir.Probably.BinaryFuse

/-! Where a hash is looked up, and what it must find there. -/

/-- The seed and the sizes, as `places/2` gets them. -/
abbrev shape (seed wide segments : Nat) : Term :=
  .tuple #[.integer seed, .integer wide, .integer segments]

theorem draw (t : Term) : ∃ n : Nat,
    Erlang.erlang.«phash2/2» t (.integer 4294967296) = .ok (.integer n) ∧ n < 2 ^ 32 :=
  Erlang.erlang.phash2_range_bounded t (2 ^ 32) (by decide) (by decide)

/-- The two random numbers of a hash. -/
noncomputable def one (seed : Nat) (h : Int) : Nat :=
  Classical.choose (draw (.tuple #[.integer seed, .integer h]))
noncomputable def other (seed : Nat) (h : Int) : Nat :=
  Classical.choose (draw (.tuple #[.integer h, .integer seed]))

theorem one_is (seed : Nat) (h : Int) : Erlang.erlang.«phash2/2»
    (.tuple #[.integer seed, .integer h]) (.integer 4294967296) = .ok (.integer (one seed h)) :=
  (Classical.choose_spec (draw _)).1
theorem one_small (seed : Nat) (h : Int) : one seed h < 2 ^ 32 :=
  (Classical.choose_spec (draw _)).2
theorem other_is (seed : Nat) (h : Int) : Erlang.erlang.«phash2/2»
    (.tuple #[.integer h, .integer seed]) (.integer 4294967296) = .ok (.integer (other seed h)) :=
  (Classical.choose_spec (draw _)).1

noncomputable def segment (seed segments : Nat) (h : Int) : Nat := one seed h * segments / 2 ^ 32

noncomputable def first (seed wide segments : Nat) (h : Int) : Nat :=
  segment seed segments h * 2 ^ wide + one seed h % 2 ^ wide
noncomputable def second (seed wide segments : Nat) (h : Int) : Nat :=
  (segment seed segments h + 1) * 2 ^ wide + other seed h % 2 ^ wide
noncomputable def third (seed wide segments : Nat) (h : Int) : Nat :=
  (segment seed segments h + 2) * 2 ^ wide + other seed h / 65536 % 2 ^ wide

theorem add_nat (a b : Nat) : Erlang.erlang.«+/2» (.integer a) (.integer b) =
    .ok (.integer (a + b : Nat)) := by simp
theorem mul_nat (a b : Nat) : Erlang.erlang.«*/2» (.integer a) (.integer b) =
    .ok (.integer (a * b : Nat)) := by simp
theorem bsr_nat (a n : Nat) : Erlang.erlang.«bsr/2» (.integer a) (.integer n) =
    .ok (.integer (a / 2 ^ n : Nat)) := by
  rw [← Nat.shiftRight_eq_div_pow]; rfl
theorem xor_nat (a b : Nat) : Erlang.erlang.«bxor/2» (.integer a) (.integer b) =
    .ok (.integer (a ^^^ b : Nat)) := rfl
theorem mask_nat (a n : Nat) : Erlang.erlang.«band/2» (.integer a) (.integer (2 ^ n - 1)) =
    .ok (.integer (a % 2 ^ n : Nat)) := by
  rw [Erlang.erlang.«band/2_mask» a n (by omega)]; simp

theorem places_returns (seed wide segments : Nat) (h : Int) :
    «places/2» (.integer h) (shape seed wide segments) = .ok (.tuple #[
      .integer (first seed wide segments h), .integer (second seed wide segments h),
      .integer (third seed wide segments h)]) := by
  have mask : Erlang.erlang.«bsl/2» (.integer 1) (.integer wide) = .ok (.integer (2 ^ wide)) := by
    have := bsl_returns 1 wide
    simpa using this
  have less : Erlang.erlang.«-/2» (.integer (2 ^ wide)) (.integer 1) =
      .ok (.integer (2 ^ wide - 1)) := by simp
  have top := bsr_nat (one seed h * segments) 32
  have half := bsr_nat (other seed h) 16
  have next := add_nat (segment seed segments h) 1
  have last := add_nat (segment seed segments h) 2
  simp only [Int.cast_ofNat_Int] at top half next last
  unfold «places/2» shape
  simp only [one_is, other_is, ok_bind, mask, less, mul_nat, top]
  rw [show one seed h * segments / 2 ^ 32 = segment seed segments h from rfl]
  simp only [bsl_returns, mask_nat, ok_bind, add_nat, next, last, half]
  rfl

theorem inside {seed wide segments : Nat} (size : Shape wide segments) (h : Int) :
    first seed wide segments h < cells wide segments ∧
      second seed wide segments h < cells wide segments ∧
      third seed wide segments h < cells wide segments := by
  have within : segment seed segments h < segments := by
    have := one_small seed h
    have some := size.some
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right this some)
  have power : 0 < 2 ^ wide := Nat.two_pow_pos _
  have step : ∀ (k x : Nat), k < segments + 2 → k * 2 ^ wide + x % 2 ^ wide < cells wide segments := by
    intro k x low
    have := Nat.mod_lt x power
    have : (k + 1) * 2 ^ wide ≤ (segments + 2) * 2 ^ wide := Nat.mul_le_mul_right _ low
    rw [Nat.succ_mul] at this
    unfold cells
    omega
  exact ⟨step _ _ (by omega), step _ _ (by omega), step _ _ (by omega)⟩

/-- The fingerprint in a cell. -/
def cell (bits : Nat) (table : List UInt8) (p : Nat) : Nat :=
  if bits = 8 then (table.getD p 0).toNat
  else 256 * (table.getD (2 * p) 0).toNat + (table.getD (2 * p + 1) 0).toNat

theorem cell_returns {bits count p : Nat} {table : List UInt8} (either : bits = 8 ∨ bits = 16)
    (size : 8 * table.length = bits * count) (within : p < count) :
    «at/3» (bin table) (.integer p) (.integer bits) = .ok (.integer (cell bits table p)) := by
  rcases either with rfl | rfl
  · unfold «at/3» cell
    exact at_returns (by omega)
  · have left := at_returns (show 2 * p < table.length by omega)
    have right := at_returns (show 2 * p + 1 < table.length by omega)
    have twice := mul_nat 2 p
    have high := mul_nat 256 (table.getD (2 * p) 0).toNat
    have next := add_nat (2 * p) 1
    simp only [Int.cast_ofNat_Int] at twice high next
    unfold «at/3» cell
    simp only [Int.cast_ofNat_Int, twice, ok_bind, left, high, next, right, add_nat]
    rfl

/-- Whether the table has a hash. -/
noncomputable def found (bits seed wide segments : Nat) (table : List UInt8) (h : Nat) : Bool :=
  decide (cell bits table (first seed wide segments h) ^^^
    (cell bits table (second seed wide segments h) ^^^
      cell bits table (third seed wide segments h)) = h / 2 ^ (58 - bits))

theorem fingerprint_returns {bits : Nat} (either : bits = 8 ∨ bits = 16) (h : Nat) :
    «fingerprint/2» (.integer h) (.integer bits) = .ok (.integer (h / 2 ^ (58 - bits) : Nat)) := by
  have less : (58 : Int) - bits = ((58 - bits : Nat) : Int) := by omega
  unfold «fingerprint/2»
  simp only [Erlang.erlang.«-/2_integers», less, ok_bind, bsr_nat]

theorem in_table_returns {bits seed wide segments : Nat} {table : List UInt8}
    (either : bits = 8 ∨ bits = 16) (size : Shape wide segments)
    (whole : 8 * table.length = bits * cells wide segments) (h : Nat) :
    «in_table?/4» (.integer h) (bin table) (.integer bits) (shape seed wide segments) =
      .ok (if found bits seed wide segments table h then Term.true else Term.false) := by
  obtain ⟨a, b, c⟩ := inside (seed := seed) size h
  unfold «in_table?/4»
  simp only [places_returns, ok_bind, cell_returns either whole a, cell_returns either whole b,
    cell_returns either whole c, xor_nat, fingerprint_returns either]
  unfold found
  by_cases same : cell bits table (first seed wide segments h) ^^^
    (cell bits table (second seed wide segments h) ^^^
      cell bits table (third seed wide segments h)) = h / 2 ^ (58 - bits)
  · simp only [same, decide_true, ite_true]; exact Erlang.erlang.«=:=/2_self» _
  · simp only [same, decide_false]
    simp [-Int.natCast_ediv, Erlang.erlang.«=:=/2», Int.ofNat_inj, same]

/-- The hashes that are not in the table. -/
theorem missing_returns {bits seed wide segments : Nat} {table : List UInt8}
    (either : bits = 8 ∨ bits = 16) (size : Shape wide segments)
    (whole : 8 * table.length = bits * cells wide segments) (hs : List Nat) :
    «missing/4» (numbers hs) (bin table) (.integer bits) (shape seed wide segments) =
      .ok (numbers (hs.filter fun h => !found bits seed wide segments table h)) := by
  induction hs with
  | nil => rw [«missing/4».eq_def]; rfl
  | cons h hs ih =>
    rw [show numbers (h :: hs) = .cons (.integer h) (numbers hs) from rfl, «missing/4».eq_def]
    simp only [in_table_returns either size whole, ok_bind, ih]
    by_cases here : found bits seed wide segments table h = true
    · simp [here, Term.isMember, Term.true]
    · simp [here, Term.isMember, Term.false, numbers, pure, Except.pure]

theorem member_numbers (h : Nat) (hs : List Nat) : Erlang.lists.«member/2» (.integer h) (numbers hs) =
    .ok (if h ∈ hs then Term.true else Term.false) := by
  unfold numbers
  rw [Erlang.lists.«member/2_list»]
  congr 1
  by_cases mem : h ∈ hs
  · simp [mem, Int.ofNat_inj]
  · simp [mem, Int.ofNat_inj]

/-- What `member?/2` returns for an item with the given hash. -/
theorem member_returns {bits seed wide segments h : Nat} {table : List UInt8} {rest : List Nat}
    (good : Good bits seed wide segments table rest) {item : Term}
    (hash : Elixir.Probably.Hash.«hash/1» item = .ok (.integer h)) :
    «member?/2» (filter bits seed wide segments table rest) item =
      .ok (if found bits seed wide segments table h ∨ h ∈ rest then Term.true else Term.false) := by
  unfold «member?/2»
  simp only [Term.getMapKeys]
  have looked := in_table_returns (seed := seed) good.either good.shape good.size h
  by_cases here : found bits seed wide segments table h = true
  · simp [hash, looked, here]
  · simp [hash, looked, here, member_numbers]

end FuseProof
