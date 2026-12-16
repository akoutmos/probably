module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Lynx.Modules.Erlang.binary
public import Elixir.Probably.HLL

@[expose] public section

namespace HLLProof
open Lynx Lynx.Term.Bitstring Elixir.Probably.HLL

/-! The registers as a list of bytes, and what the sketch does to them. -/

/-- A binary holding the given bytes. -/
abbrev bin (bytes : List UInt8) : Term := .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

/-- The struct `%Probably.HLL{precision: p, registers: registers}`. -/
abbrev sk (p registers : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Probably.HLL"), (.atom "precision", p),
    (.atom "registers", registers)]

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

theorem byte_segment (b : UInt8) (n : Int) (eq : n = b.toNat) :
    integerSegment (.integer n) (.integer 8) 1 Bool.false = .ok (bin [b]) := by
  subst eq; exact integerSegment_byte b

theorem toBits_length' (bytes : ByteArray) (last : Fin 8) :
    (toBits bytes last).length = bitSize bytes last := by simp [toBits]

theorem matchTail_bin (bytes : List UInt8) :
    matchTail (bin bytes) (.atom "all") 8 = Bool.true := by
  have whole : bitSize ⟨bytes.toArray⟩ 0 % 8 = 0 := by
    rw [← toBits_length', toBits_length_aligned]; omega
  simp [matchTail, whole]

theorem bin_segment (bytes : List UInt8) :
    binarySegment (bin bytes) (.atom "all") 8 = .ok (bin bytes) := binarySegment_aligned _

theorem max_bytes_returns (left right acc : List UInt8) (same : left.length = right.length) :
    «max_bytes/3» (bin left) (bin right) (bin acc) = .ok (bin (acc ++ join left right)) := by
  induction left generalizing right acc with
  | nil =>
    cases right with
    | nil =>
      rw [«max_bytes/3».eq_def]
      simp [matchInteger_byte_nil, matchEnd_byte_nil, join]
    | cons => simp at same
  | cons a left ih =>
    cases right with
    | nil => simp at same
    | cons b right =>
      have top : max (a.toNat : Int) (b.toNat : Int) = ((max a b).toNat : Int) := by
        rw [byte_max]; omega
      rw [«max_bytes/3».eq_def]
      simp only [matchInteger_byte, extract_some, matchTail_bin, Erlang.erlang.«max/2_integers»]
      have step := ih right (acc ++ [max a b]) (by simpa using same)
      simp only [bind, Except.bind, bin_segment, byte_segment (max a b) _ top, append_bytes]
      rw [step]
      simp [join]

theorem merge_returns (n : Int) (left right : List UInt8) (same : left.length = right.length) :
    «merge/2» (sk (.integer n) (bin left)) (sk (.integer n) (bin right)) =
      .ok (sk (.integer n) (bin (join left right))) := by
  have bytes : «max_bytes/3» (bin left) (bin right) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) =
      .ok (bin (join left right)) := by
    simpa using max_bytes_returns left right [] same
  unfold «merge/2»
  simp [Term.getMapKeys, bytes]

theorem ranks_within_returns (bytes : List UInt8) (h : Nat) :
    «ranks_within?/2» (bin bytes) (.integer h) =
      .ok (if ∀ x ∈ bytes, x.toNat ≤ h then Term.true else Term.false) := by
  induction bytes with
  | nil =>
    rw [«ranks_within?/2».eq_def]
    simp [matchInteger_byte_nil, matchEnd_byte_nil, Term.true]
  | cons b bytes ih =>
    rw [«ranks_within?/2».eq_def]
    simp only [matchInteger_byte, extract_some, matchTail_bin, Erlang.erlang.«=</2_integers»]
    by_cases low : b.toNat ≤ h
    · simp [low, ih]
    · simp [low]

theorem bsl_one (n : Nat) :
    Erlang.erlang.«bsl/2» (.integer 1) (.integer n) = .ok (.integer ((2 ^ n : Nat) : Int)) := by
  simp [Erlang.erlang.«bsl/2», Int.shiftLeft_eq]

/-- A list of registers that a sketch of precision `n` can hold. -/
structure Good (n : Nat) (bytes : List UInt8) : Prop where
  low : 4 ≤ n
  high : n ≤ 16
  length : bytes.length = 2 ^ n
  within : ∀ x ∈ bytes, x.toNat ≤ 59 - n

theorem valid_of_good {n : Nat} {bytes : List UInt8} (good : Good n bytes) :
    «valid?/1» (sk (.integer n) (bin bytes)) = .ok Term.true := by
  obtain ⟨low, high, length, within⟩ := good
  have sub : (59 - n : Int) = ((59 - n : Nat) : Int) := by omega
  have ranks := ranks_within_returns bytes (59 - n)
  rw [ite_eq_left within, ← sub] at ranks
  unfold «valid?/1»
  simp [Term.getMapKeys, Erlang.erlang.«byte_size/1», bsl_one, ByteArray.size, length, ranks,
    show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, Term.true]

theorem good_of_valid {p registers : Term}
    (valid : «valid?/1» (sk p registers) = .ok Term.true) :
    ∃ (n : Nat) (bytes : List UInt8), p = .integer n ∧ registers = bin bytes ∧ Good n bytes := by
  unfold «valid?/1» at valid
  cases p <;> simp [Term.getMapKeys] at valid
  rename_i p
  by_cases low : 4 ≤ p
  case neg => simp [low] at valid
  by_cases high : p ≤ 16
  case neg => simp [low, high] at valid
  obtain ⟨n, rfl⟩ : ∃ n : Nat, p = n := ⟨p.toNat, by omega⟩
  cases registers <;> simp [low, high] at valid
  rename_i bytes last aligned
  by_cases whole : last = 0
  case neg =>
    have other : Erlang.erlang.«is_binary/1» (.bitstring bytes last aligned) = .ok Term.false := by
      unfold Erlang.erlang.«is_binary/1»
      split
      · rename_i same; cases same; exact absurd rfl whole
      · rfl
    simp [other, Term.false] at valid
  subst whole
  obtain ⟨⟨bytes⟩⟩ := bytes
  by_cases length : bytes.length = 2 ^ n
  · refine ⟨n, bytes, rfl, rfl, by omega, by omega, length, ?_⟩
    have ranks := ranks_within_returns bytes (59 - n)
    rw [show ((59 - n : Nat) : Int) = 59 - n by omega] at ranks
    by_cases within : ∀ x ∈ bytes, x.toNat ≤ 59 - n
    · exact within
    · simp [bsl_one, Erlang.erlang.«byte_size/1», ByteArray.size, length, ranks, within] at valid
  · have length' : ¬ (bytes.length : Int) = 2 ^ n := by exact_mod_cast length
    simp [bsl_one, Erlang.erlang.«byte_size/1», ByteArray.size, length'] at valid

/-! Adding items. -/

theorem rank_returns (bits : Int) (left rank : Nat) :
    ∃ k : Nat, «rank/3» (.integer bits) (.integer left) (.integer rank) = .ok (.integer k) ∧
      k ≤ rank + left := by
  induction left generalizing bits rank with
  | zero => exact ⟨rank, by rw [«rank/3».eq_def]; simp, by omega⟩
  | succ left ih =>
    obtain ⟨low, masked⟩ : ∃ low : Int,
        Erlang.erlang.«band/2» (.integer bits) (.integer 1) = .ok (.integer low) := by
      cases bits <;> exact ⟨_, rfl⟩
    obtain ⟨next, shifted⟩ : ∃ next : Int,
        Erlang.erlang.«bsr/2» (.integer bits) (.integer 1) = .ok (.integer next) := by
      cases bits <;> exact ⟨_, rfl⟩
    obtain ⟨k, returns, bound⟩ := ih next (rank + 1)
    by_cases one : low = 1
    · exact ⟨rank, by rw [«rank/3».eq_def]; simp [masked, one, show (0 : Int) < left + 1 by omega],
        by omega⟩
    · refine ⟨k, ?_, by omega⟩
      rw [«rank/3».eq_def]
      simp [masked, shifted, one, show (0 : Int) < left + 1 by omega]
      simpa using returns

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

/-- Adding a hash joins the registers with a unit that depends on the hash alone. -/
theorem add_hash_returns (n h : Nat) (low : 4 ≤ n) (high : n ≤ 16) (small : h < 2 ^ 58) :
    ∃ i : Nat, ∃ k : UInt8, i < 2 ^ n ∧ k.toNat ≤ 59 - n ∧ ∀ bytes : List UInt8,
      bytes.length = 2 ^ n →
        «add_hash/2» (sk (.integer n) (bin bytes)) (.integer h) =
          .ok (sk (.integer n) (bin (join bytes (unit (2 ^ n) i k)))) := by
  obtain ⟨k, ranked, bound⟩ := rank_returns ((h >>> n : Nat) : Int) (58 - n) 1
  have byte : (UInt8.ofNat k).toNat = k := by simp [Nat.mod_eq_of_lt (show k < 256 by omega)]
  have index : h % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  refine ⟨h % 2 ^ n, UInt8.ofNat k, index, by omega, ?_⟩
  intro bytes length
  have raised := raise_returns bytes (h % 2 ^ n) k (by omega) (by omega)
  rw [length] at raised
  have mask : Erlang.erlang.«band/2» (.integer h) (.integer (2 ^ n - 1)) =
      .ok (.integer ((h % 2 ^ n : Nat) : Int)) := by
    rw [Erlang.erlang.«band/2_mask» h n (by omega)]; simp
  have shifted : Erlang.erlang.«bsr/2» (.integer h) (.integer n) =
      .ok (.integer ((h >>> n : Nat) : Int)) := rfl
  have width : (58 - n : Int) = ((58 - n : Nat) : Int) := by omega
  have small' : (h : Int) < 288230376151711744 := by omega
  simp only [Int.cast_ofNat_Int] at ranked
  unfold «add_hash/2»
  simp [Term.getMapKeys, show (4 : Int) ≤ n by omega, show (n : Int) ≤ 16 by omega, small',
    bsl_one]
  simp only [mask, shifted, width, bind, Except.bind, ranked, raised]

theorem add_returns (n : Nat) (low : 4 ≤ n) (high : n ≤ 16) (item : Term) :
    ∃ i : Nat, ∃ k : UInt8, i < 2 ^ n ∧ k.toNat ≤ 59 - n ∧ ∀ bytes : List UInt8,
      bytes.length = 2 ^ n →
        «add/2» (sk (.integer n) (bin bytes)) item =
          .ok (sk (.integer n) (bin (join bytes (unit (2 ^ n) i k)))) := by
  obtain ⟨h, hashed, small⟩ := hash_returns item
  obtain ⟨i, k, index, rank, adds⟩ := add_hash_returns n h low high small
  refine ⟨i, k, index, rank, fun bytes length => ?_⟩
  have added := adds bytes length
  unfold «add/2»
  simp [Term.getMapKeys, hashed, added]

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

end HLLProof
