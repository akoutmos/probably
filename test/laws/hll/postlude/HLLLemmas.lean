module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Lynx.Modules.Erlang.binary
public import HLLShape
public import ItemLemmas
public import Elixir.Probably.HLL

@[expose] public section

namespace HLLProof
open Lynx Lynx.Term.Bitstring ItemsProof Elixir.Probably.HLL

/-! What the sketch does to its registers. -/

/-- The larger byte of each position. -/
def join (a b : List UInt8) : List UInt8 := List.zipWith max a b

/-- Zeros everywhere but at `i`. -/
def unit (m i : Nat) (k : UInt8) : List UInt8 := (List.replicate m 0).set i k

theorem byte_max (a b : UInt8) : (max a b).toNat = max a.toNat b.toNat := by
  simp only [UInt8.max_def, Nat.max_def, UInt8.le_iff_toNat_le]; split <;> rfl

theorem join_length (a b : List UInt8) : (join a b).length = min a.length b.length := by
  simp [join]

theorem join_comm (a b : List UInt8) : join a b = join b a := by
  apply List.ext_getElem
  · simp [join, Nat.min_comm]
  · intro i _ _
    simp only [join, List.getElem_zipWith]
    apply UInt8.toNat_inj.mp; rw [byte_max, byte_max]; exact Nat.max_comm _ _

theorem join_assoc (a b c : List UInt8) : join (join a b) c = join a (join b c) := by
  apply List.ext_getElem
  · simp [join, Nat.min_assoc]
  · intro i _ _
    simp only [join, List.getElem_zipWith]
    apply UInt8.toNat_inj.mp; simp [byte_max, Nat.max_assoc]

theorem join_self (a : List UInt8) : join a a = a := by
  apply List.ext_getElem
  · simp [join]
  · intro i _ _
    simp only [join, List.getElem_zipWith]
    apply UInt8.toNat_inj.mp; simp [byte_max]

theorem join_zeros (a : List UInt8) : join a (List.replicate a.length 0) = a := by
  apply List.ext_getElem
  · simp [join]
  · intro i _ _
    simp only [join, List.getElem_zipWith, List.getElem_replicate]
    apply UInt8.toNat_inj.mp; simp [byte_max]

theorem join_within {a b : List UInt8} {h : Nat} (ha : ∀ x ∈ a, x.toNat ≤ h)
    (hb : ∀ x ∈ b, x.toNat ≤ h) : ∀ x ∈ join a b, x.toNat ≤ h := by
  intro x mem
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  simp only [join, List.getElem_zipWith, byte_max]
  exact Nat.max_le.mpr ⟨ha _ (List.getElem_mem _), hb _ (List.getElem_mem _)⟩

theorem unit_within {m i h : Nat} {k : UInt8} (hk : k.toNat ≤ h) :
    ∀ x ∈ unit m i k, x.toNat ≤ h := by
  intro x mem
  rcases List.mem_or_eq_of_mem_set mem with old | rfl
  · rw [List.eq_of_mem_replicate old]; simp
  · exact hk

/-- Raising one register joins with a unit. -/
theorem join_unit (a : List UInt8) (i : Nat) (k : UInt8) (within : i < a.length) :
    join a (unit a.length i k) = if a[i].toNat < k.toNat then a.set i k else a := by
  apply List.ext_getElem
  · split <;> simp [join, unit]
  · intro j h1 h2
    apply UInt8.toNat_inj.mp
    simp only [join, unit, List.getElem_zipWith, byte_max, List.getElem_set, List.getElem_replicate]
    by_cases same : i = j
    · subst same
      by_cases lt : a[i].toNat < k.toNat <;> simp [lt] <;> omega
    · by_cases lt : a[i].toNat < k.toNat <;> simp [lt, same]

/-! What the translated functions return. -/

theorem ok_bind {α β : Type} (value : α) (next : α → Except Lynx.Exception β) :
    (Except.ok value >>= next) = next value := rfl

theorem ok_bind' {α β : Type} (value : α) (next : α → Except Lynx.Exception β) :
    (Except.ok value).bind next = next value := rfl

/-- The higher of two registers, as a byte of a binary. -/
theorem max_segment (a b : UInt8) :
    integerSegment (.integer (max (a.toNat : Int) (b.toNat : Int))) (.integer 8) 1 Bool.false =
      .ok (bin [max a b]) := byte_segment _ _ (by rw [byte_max]; omega)

/-- Every step takes sixteen registers of both sketches.

`simp` has to write out the steps that hold by definition. Otherwise the kernel looks for them
again by unfolding all 32 matches, and takes 6 seconds instead of 0.2. -/
theorem max_bytes_returns (steps : Nat) : ∀ left right acc : List UInt8,
    left.length = 16 * steps → right.length = 16 * steps →
      «max_bytes/3» (bin left) (bin right) (bin acc) = .ok (bin (acc ++ join left right)) := by
  induction steps with
  | zero =>
    intro left right acc noLeft noRight
    obtain rfl := List.eq_nil_of_length_eq_zero noLeft
    obtain rfl := List.eq_nil_of_length_eq_zero noRight
    rw [«max_bytes/3».eq_def]
    simp [matchInteger_byte_nil, matchEnd_byte_nil, join]
  | succ steps ih =>
    intro left right acc sameLeft sameRight
    iterate 16
      obtain ⟨_, left, rfl⟩ := List.exists_cons_of_length_pos (l := left) (by omega)
      obtain ⟨_, right, rfl⟩ := List.exists_cons_of_length_pos (l := right) (by omega)
      rw [List.length_cons] at sameLeft sameRight
    rw [«max_bytes/3».eq_def]
    simp (implicitDefEqProofs := false) only [matchInteger_byte, extract_some, matchTail_bin,
      Erlang.erlang.«max/2_integers», ok_bind, ok_bind', bin_segment, max_segment, append_bytes]
    rw [ih _ _ _ (by omega) (by omega)]
    simp [join]

theorem merge_returns {n : Nat} {left right : List UInt8} (goodLeft : Good n left)
    (goodRight : Good n right) :
    «merge/2» (sk (.integer n) (bin left)) (sk (.integer n) (bin right)) =
      .ok (sk (.integer n) (bin (join left right))) := by
  have steps : 2 ^ n = 16 * 2 ^ (n - 4) := by
    rw [show 16 = 2 ^ 4 by rfl, ← Nat.pow_add, Nat.add_sub_cancel' goodLeft.low]
  have bytes : «max_bytes/3» (bin left) (bin right) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) =
      .ok (bin (join left right)) := by
    simpa using max_bytes_returns _ left right [] (goodLeft.length.trans steps)
      (goodRight.length.trans steps)
  unfold «merge/2»
  simp [Term.getMapKeys, bytes]

/-! Adding items. -/

/-- The number of zeros before the first one, among the lowest `left` bits. -/
def zeros (bits : Nat) : Nat → Nat
  | 0 => 0
  | left + 1 => if bits % 2 = 1 then 0 else 1 + zeros (bits / 2) left

theorem zeros_bound (left : Nat) : ∀ bits, zeros bits left ≤ left := by
  induction left with
  | zero => intro _; exact Nat.le_refl _
  | succ left ih => intro bits; have := ih (bits / 2); unfold zeros; split <;> omega

theorem rank_returns (left : Nat) : ∀ bits rank : Nat,
    «rank/3» (.integer bits) (.integer left) (.integer rank) =
      .ok (.integer ((rank + zeros bits left : Nat) : Int)) := by
  induction left with
  | zero => intro bits rank; rw [«rank/3».eq_def]; simp [zeros]
  | succ left ih =>
    intro bits rank
    have masked := Erlang.erlang.«band/2_mask» (bits : Int) 1 (by omega)
    rw [show (2 ^ 1 - 1 : Int) = 1 by decide, show (2 ^ 1 : Int) = 2 by decide] at masked
    have shifted : Erlang.erlang.«bsr/2» (.integer bits) (.integer 1) =
        .ok (.integer ((bits / 2 : Nat) : Int)) := by
      rw [show bits / 2 = bits >>> 1 from (Nat.shiftRight_eq_div_pow bits 1).symm]; rfl
    have rest := ih (bits / 2) (rank + 1)
    have odd : ((bits : Int) % 2 = 1) = (bits % 2 = 1) := by apply propext; omega
    have fewer : ((left + 1 : Nat) : Int) - 1 = (left : Int) := by omega
    have more : (rank : Int) + 1 = ((rank + 1 : Nat) : Int) := by omega
    rw [«rank/3».eq_def]
    by_cases one : bits % 2 = 1
    · simp [masked, odd, one, zeros, show (0 : Int) < left + 1 by omega]
    · simp only [Erlang.erlang.«>/2_integers», show (0 : Int) < ((left + 1 : Nat) : Int) by omega,
        ite_true, Except.guard, Except.tryWith, masked, shifted, bind, Except.bind,
        Erlang.erlang.«==/2_integers», odd, one, ite_false, Erlang.erlang.«-/2_integers»,
        Erlang.erlang.«+/2_integers», fewer, more, rest, zeros]
      simp [Term.true, Term.false, Nat.add_assoc]

theorem part_returns (bytes : List UInt8) (i n : Nat) (within : i + n ≤ bytes.length) :
    Erlang.erlang.«binary_part/3» (bin bytes) (.integer i) (.integer n) =
      .ok (bin ((bytes.drop i).take n)) := by
  have natural : ¬ ((n : Int) < 0) := by omega
  have inside : (0 : Int) ≤ i ∧ (i : Int) ≤ i + n ∧ (i + n : Int) ≤ (bytes.length : Int) := by omega
  have stop : ((i : Int) + n).toNat = i + n := by omega
  simp [Erlang.erlang.«binary_part/3», natural, ByteArray.size, stop, ByteArray.extract, inside]
  apply ByteArray.ext
  simp [ByteArray.copySlice]

theorem raise_returns (bytes : List UInt8) (i k : Nat) (within : i < bytes.length) (small : k < 256) :
    «raise_register/3» (bin bytes) (.integer i) (.integer k) =
      .ok (bin (join bytes (unit bytes.length i (UInt8.ofNat k)))) := by
  have byte : (UInt8.ofNat k).toNat = k := by simp [Nat.mod_eq_of_lt small]
  rw [join_unit _ _ _ within, byte]
  unfold «raise_register/3»
  rw [Erlang.binary.at_binary _ _ within]
  by_cases lt : bytes[i].toNat < k
  · have first := part_returns bytes 0 i (by omega)
    have last := part_returns bytes (i + 1) (bytes.length - (i + 1)) (by omega)
    have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
    rw [show ((bytes.length - (i + 1) : Nat) : Int) = bytes.length - (i + 1) by omega] at last
    simp only [Int.natCast_add, Int.cast_ofNat_Int, List.drop_zero] at first last
    have tail : List.take (bytes.length - (i + 1)) (List.drop (i + 1) bytes) =
        List.drop (i + 1) bytes := List.take_of_length_le (by simp)
    rw [tail] at last
    simp [lt, first, last, size, byte_segment (UInt8.ofNat k) k (by rw [byte]), Except.bind]
    rw [bin_segment, bin_segment]
    simp only [append_bytes]
    rw [List.set_eq_take_append_cons_drop, ite_eq_left within]
    rfl
  · simp [lt]

/-- The register that a hash picks. -/
def picked (n h : Nat) : Nat := h % 2 ^ n
/-- What a hash raises that register to. -/
def rankOf (n h : Nat) : Nat := zeros (h / 2 ^ n) (58 - n) + 1

/-- Adding a hash joins the registers with a unit that depends on the hash alone. -/
theorem add_hash_exact {n h : Nat} (low : 4 ≤ n) (high : n ≤ 16) (small : h < 2 ^ 58)
    {bytes : List UInt8} (length : bytes.length = 2 ^ n) :
    «add_hash/2» (sk (.integer n) (bin bytes)) (.integer h) =
      .ok (sk (.integer n)
        (bin (join bytes (unit (2 ^ n) (picked n h) (UInt8.ofNat (rankOf n h)))))) := by
  have ranked := rank_returns (58 - n) (h / 2 ^ n) 1
  have bound := zeros_bound (58 - n) (h / 2 ^ n)
  have index : h % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  rw [Nat.add_comm, show zeros (h / 2 ^ n) (58 - n) + 1 = rankOf n h from rfl] at ranked
  have raised := raise_returns bytes (picked n h) (rankOf n h) (by unfold picked; omega)
    (by unfold rankOf; omega)
  rw [length] at raised
  generalize rankOf n h = rank at *
  have mask : Erlang.erlang.«band/2» (.integer h) (.integer (2 ^ n - 1)) =
      .ok (.integer ((h % 2 ^ n : Nat) : Int)) := by
    rw [Erlang.erlang.«band/2_mask» h n (by omega)]; simp
  have shifted : Erlang.erlang.«bsr/2» (.integer h) (.integer n) =
      .ok (.integer ((h / 2 ^ n : Nat) : Int)) := by
    rw [← Nat.shiftRight_eq_div_pow]; rfl
  have width : (58 - n : Int) = ((58 - n : Nat) : Int) := by omega
  have small' : (h : Int) < 288230376151711744 := by omega
  simp only [Int.cast_ofNat_Int] at ranked
  unfold picked at *
  unfold «add_hash/2»
  simp [Term.getMapKeys, show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, small',
    bsl_one]
  simp only [mask, shifted, width, bind, Except.bind, ranked, raised]

theorem rankOf_byte {n : Nat} (low : 4 ≤ n) (high : n ≤ 16) (h : Nat) :
    (UInt8.ofNat (rankOf n h)).toNat = rankOf n h ∧ rankOf n h ≤ 59 - n := by
  have bound := zeros_bound (58 - n) (h / 2 ^ n)
  unfold rankOf
  exact ⟨by simp [Nat.mod_eq_of_lt (show zeros (h / 2 ^ n) (58 - n) + 1 < 256 by omega)], by omega⟩

/-- The hash of an item. -/
noncomputable def hashOf (item : Term) : Nat := (hash_returns item).choose

theorem add_exact {n : Nat} (low : 4 ≤ n) (high : n ≤ 16) (item : Term) {bytes : List UInt8}
    (length : bytes.length = 2 ^ n) :
    «add/2» (sk (.integer n) (bin bytes)) item =
      .ok (sk (.integer n) (bin (join bytes
        (unit (2 ^ n) (picked n (hashOf item)) (UInt8.ofNat (rankOf n (hashOf item))))))) := by
  obtain ⟨hashed, small⟩ := (hash_returns item).choose_spec
  have added := add_hash_exact low high small length
  unfold hashOf «add/2»
  generalize (hash_returns item).choose = h at *
  simp [Term.getMapKeys, hashed, added]

theorem add_returns (n : Nat) (low : 4 ≤ n) (high : n ≤ 16) (item : Term) :
    ∃ i : Nat, ∃ k : UInt8, i < 2 ^ n ∧ k.toNat ≤ 59 - n ∧ ∀ bytes : List UInt8,
      bytes.length = 2 ^ n →
        «add/2» (sk (.integer n) (bin bytes)) item =
          .ok (sk (.integer n) (bin (join bytes (unit (2 ^ n) i k)))) := by
  obtain ⟨byte, bound⟩ := rankOf_byte low high (hashOf item)
  exact ⟨_, _, Nat.mod_lt _ (Nat.two_pow_pos n), by omega, fun _ length =>
    add_exact low high item length⟩

theorem zeros_good (n : Nat) (low : 4 ≤ n) (high : n ≤ 16) : Good n (List.replicate (2 ^ n) 0) :=
  ⟨low, high, by simp, fun x mem => by rw [List.eq_of_mem_replicate mem]; simp⟩

theorem join_good {n : Nat} {a b : List UInt8} (ha : Good n a) (hb : Good n b) :
    Good n (join a b) :=
  ⟨ha.low, ha.high, by simp [join_length, ha.length, hb.length], join_within ha.within hb.within⟩

theorem unit_good {n i : Nat} {k : UInt8} (low : 4 ≤ n) (high : n ≤ 16) (rank : k.toNat ≤ 59 - n) :
    Good n (unit (2 ^ n) i k) := ⟨low, high, by simp [unit], unit_within rank⟩

theorem zeros_join {n : Nat} {a : List UInt8} (good : Good n a) :
    join (List.replicate (2 ^ n) 0) a = a := by
  rw [join_comm, ← good.length, join_zeros]

/-- Adding a list joins the registers with registers that depend on the list alone. -/
theorem add_all_returns (n : Nat) (low : 4 ≤ n) (high : n ≤ 16) (items : List Term) :
    ∃ added : List UInt8, Good n added ∧ ∀ bytes : List UInt8, bytes.length = 2 ^ n →
      «add_all/2» (sk (.integer n) (bin bytes)) (Term.list items) =
        .ok (sk (.integer n) (bin (join bytes added))) := by
  induction items with
  | nil =>
    refine ⟨_, zeros_good n low high, fun bytes length => ?_⟩
    rw [← length, join_zeros]
    rw [«add_all/2».eq_def]
    simp [Term.getMapKeys]
  | cons item items ih =>
    obtain ⟨rest, good, adds⟩ := ih
    obtain ⟨i, k, index, rank, one⟩ := add_returns n low high item
    refine ⟨join (unit (2 ^ n) i k) rest, join_good (unit_good low high rank) good,
      fun bytes length => ?_⟩
    have first := one bytes length
    have others := adds (join bytes (unit (2 ^ n) i k)) (by simp [join_length, unit, length])
    rw [«add_all/2».eq_def]
    simp [Term.getMapKeys, first, others, join_assoc]

theorem add_all_append (sketch : Term) (left right : List Term) (n : Nat) (low : 4 ≤ n)
    (high : n ≤ 16) (bytes : List UInt8) (length : bytes.length = 2 ^ n)
    (eq : sketch = sk (.integer n) (bin bytes)) :
    «add_all/2» sketch (Term.list (left ++ right)) =
      («add_all/2» sketch (Term.list left) >>= fun added =>
        «add_all/2» added (Term.list right)) := by
  subst eq
  induction left generalizing bytes with
  | nil => conv => { rhs; rw [«add_all/2».eq_def] }; simp [Term.getMapKeys]
  | cons item left ih =>
    obtain ⟨i, k, index, rank, one⟩ := add_returns n low high item
    have first := one bytes length
    have next := ih (join bytes (unit (2 ^ n) i k)) (by simp [join_length, unit, length])
    conv => { lhs; rw [«add_all/2».eq_def] }
    conv => { rhs; rw [«add_all/2».eq_def] }
    simp [Term.getMapKeys, first, next]

theorem new_returns (n : Nat) (low : 4 ≤ n) (high : n ≤ 16) :
    «new/1» (.integer n) = .ok (sk (.integer n) (bin (List.replicate (2 ^ n) 0))) := by
  have big : 2 ^ n ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) high
  have copies := Erlang.binary.copy_count [0] (2 ^ n) (by omega) (.inr (.inr (by simp; omega)))
  have flat : (List.replicate (2 ^ n) [(0 : UInt8)]).flatten = List.replicate (2 ^ n) 0 := by
    simp
  rw [flat] at copies
  unfold «new/1»
  simp only [Erlang.erlang.«is_integer/1»]
  simp [show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, bsl_one]
  simp at copies
  simp [copies]

/-! What each register holds. -/

/-- The highest rank of the items that pick a register. -/
noncomputable def highest (n i : Nat) : List Term → Nat
  | [] => 0
  | item :: items =>
    if picked n (hashOf item) = i then max (highest n i items) (rankOf n (hashOf item))
    else highest n i items

theorem join_unit_at {a : List UInt8} {m i j : Nat} (k : UInt8) (length : a.length = m)
    (within : i < m) :
    ((join a (unit m j k)).getD i 0).toNat =
      if j = i then max (a.getD i 0).toNat k.toNat else (a.getD i 0).toNat := by
  have left : i < (join a (unit m j k)).length := by simp [join_length, unit, length, within]
  have right : i < a.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem left,
    List.getElem?_eq_getElem right]
  simp only [Option.getD_some]
  simp only [join, unit, List.getElem_zipWith, byte_max, List.getElem_set, List.getElem_replicate]
  split <;> simp

theorem add_all_register {n i : Nat} (low : 4 ≤ n) (high : n ≤ 16) (within : i < 2 ^ n)
    (items : List Term) : ∀ bytes : List UInt8, bytes.length = 2 ^ n →
    ∃ out : List UInt8, ∃ inside : i < out.length,
      «add_all/2» (sk (.integer n) (bin bytes)) (Term.list items) =
        .ok (sk (.integer n) (bin out)) ∧
      out[i].toNat = max (bytes.getD i 0).toNat (highest n i items) := by
  induction items with
  | nil =>
    intro bytes length
    refine ⟨bytes, by omega, ?_, ?_⟩
    · rw [«add_all/2».eq_def]; simp [Term.getMapKeys]
    · simp [highest, List.getD_eq_getElem?_getD, show i < bytes.length by omega]
  | cons item items ih =>
    intro bytes length
    have first := add_exact low high item length
    obtain ⟨byte, _⟩ := rankOf_byte low high (hashOf item)
    obtain ⟨out, inside, others, holds⟩ := ih _
      (show (join bytes (unit (2 ^ n) (picked n (hashOf item))
        (UInt8.ofNat (rankOf n (hashOf item))))).length = 2 ^ n by simp [join_length, unit, length])
    refine ⟨out, inside, ?_, ?_⟩
    · rw [«add_all/2».eq_def]
      simp [Term.getMapKeys, first, others]
    · rw [holds, join_unit_at _ length within, byte, highest]
      split <;> omega

end HLLProof
