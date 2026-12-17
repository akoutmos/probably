module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Elixir.Probably.IBLT
public import SizeLemmas

@[expose] public section

namespace IBLTProof
open Lynx Lynx.Term.Bitstring Elixir.Probably.IBLT

/-! Items as numbers, and back. -/

abbrev bin (bytes : List UInt8) : Term := .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

/-- An integer of at most 64 bits, or a binary of at most 255 bytes. -/
def Item (t : Term) : Prop :=
  (∃ n : Int, t = .integer n ∧ -9223372036854775808 ≤ n ∧ n < 9223372036854775808) ∨
    ∃ bytes : List UInt8, t = bin bytes ∧ bytes.length ≤ 255

theorem Item.canonical {t : Term} (is : Item t) : t.Canonical := by
  rcases is with ⟨n, rfl, _⟩ | ⟨bytes, rfl, _⟩
  · exact .integer _
  · exact .bitstring _ _ _

/-- The bits of a string with a 1 in front. -/
def marked (bytes : List UInt8) : List Bool := integerBits 1 8 false ++ toBits ⟨bytes.toArray⟩ 0

theorem marked_length (bytes : List UInt8) : (marked bytes).length = (bytes.length + 1) * 8 := by
  simp only [marked, List.length_append, integerBits_length, toBits_length_aligned]
  simp [ByteArray.size]; omega

/-- The number of an item. -/
def num : Term → Int
  | .integer n => n + 9223372036854775808 + 36893488147419103232
  | .bitstring bytes _ _ => decodeInteger (marked bytes.data.toList) false
  | _ => 0

theorem decode_append (a b : List Bool) : decodeInteger (a ++ b) false =
    decodeInteger a false * 2 ^ b.length + decodeInteger b false := by
  have step : ∀ (b : List Bool) (v : Nat),
      b.foldl (fun value bit => value * 2 + if bit then 1 else 0) v =
        v * 2 ^ b.length + b.foldl (fun value bit => value * 2 + if bit then 1 else 0) 0 := by
    intro b
    induction b with
    | nil => intro v; simp
    | cons x b ih =>
      intro v
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (v * 2 + _), ih (0 * 2 + _), Nat.pow_succ, Nat.add_mul, Nat.add_mul]
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [Nat.mul_assoc v 2, Nat.mul_comm 2 (2 ^ b.length)]
      omega
  simp only [decodeInteger, Bool.false_eq_true, ite_false, List.foldl_append]
  exact step b _

/-- A string's number starts with the 1 that was put in front. -/
theorem marked_bounds (bytes : List UInt8) :
    256 ^ bytes.length ≤ decodeInteger (marked bytes) false ∧
      decodeInteger (marked bytes) false < 2 * 256 ^ bytes.length := by
  have rest := decodeInteger_lt (toBits ⟨bytes.toArray⟩ 0)
  have length : (toBits ⟨bytes.toArray⟩ 0).length = bytes.length * 8 := by
    rw [toBits_length_aligned]; simp [ByteArray.size]
  have one : decodeInteger (integerBits 1 8 false) false = 1 := by decide
  rw [marked, decode_append, one, length, pow_bytes]
  rw [length, pow_bytes] at rest
  omega

theorem bin_bits (bytes : List UInt8) : bin bytes = ofBits (toBits ⟨bytes.toArray⟩ 0) :=
  (ofBits_toBits_aligned _).symm

theorem whole_bits (bytes : List UInt8) : binarySegment (bin bytes) (.atom "all") 8 =
    .ok (ofBits (toBits ⟨bytes.toArray⟩ 0)) := by
  have size : (toBits ⟨bytes.toArray⟩ 0).length % 8 = 0 := by rw [toBits_length_aligned]; omega
  rw [bin_bits]
  simp only [binarySegment, ofBits, pack_bitSize]
  simp [size]

theorem number_returns {x : Term} (is : Item x) : «number/1» x = .ok (.integer (num x)) := by
  rcases is with ⟨n, rfl, _, _⟩ | ⟨bytes, rfl, short⟩
  · unfold «number/1»; simp [num]
  · have s16 := fun v : Int => segment_bits v 16
    have s8 := fun v : Int => segment_bits v 8
    simp only [Int.cast_ofNat_Int] at s16 s8
    have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
    have more : (bytes.length : Int) + 1 = ((bytes.length + 1 : Nat) : Int) := by omega
    have first : ∀ tail, matchInteger (ofBits (integerBits ((bytes.length + 1 : Nat) : Int) 16 false
        ++ tail)) (.integer 16) 1 Bool.false Bool.false =
          some (.integer ((bytes.length + 1 : Nat) : Int), ofBits tail) := by
      intro tail
      have := matchInteger_prefix (integerBits ((bytes.length + 1 : Nat) : Int) 16 false) tail
      rw [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have second : matchInteger (ofBits (marked bytes)) (.integer ((bytes.length + 1 : Nat) : Int)) 8
        Bool.false Bool.false = some (.integer (decodeInteger (marked bytes) false : Nat),
          ofBits []) := by
      have := matchInteger_prefix (marked bytes) []
      rw [List.append_nil, marked_length] at this
      rw [match_bytes]; exact this
    unfold «number/1»
    split
    · rename_i same; cases same
    · simp only [size, ok_bind, Erlang.erlang.«+/2_integers», more, s16, s8, whole_bits,
        Except.bind, append_bits]
      rw [show integerBits 1 8 false ++ toBits ⟨bytes.toArray⟩ 0 = marked bytes from rfl]
      simp only [first, extract_some, matchTail_bits, second, matchEnd_bits]
      rfl

theorem num_bytes (bytes : List UInt8) : num (bin bytes) = decodeInteger (marked bytes) false :=
  rfl

/-- The item that a number comes from, if there is one. -/
theorem item_step (v : Nat) (some : 0 < v) (other : v < 36893488147419103232 ∨
    55340232221128654848 ≤ v) : «item/1» (.integer v) =
      extract (matchInteger (ofBits (integerBits v (size v * 8) false)) (.integer 8) 1 Bool.false
          Bool.false)
        (fun mark rest => match mark with
          | .integer 1 => match matchTail rest (.atom "all") 8 with
            | Bool.true => if size v ≤ 256 then .ok (.tuple #[.atom "ok", rest])
              else .ok (.atom "error")
            | _ => .ok (.atom "error")
          | _ => .ok (.atom "error"))
        (fun _ => .ok (.atom "error")) := by
  have range : ¬ ((36893488147419103232 : Int) ≤ v ∧ (v : Int) < 55340232221128654848) := by omega
  unfold «item/1»
  by_cases few : size v ≤ 256
  · have few' : (size v : Int) ≤ 256 := by omega
    by_cases low : (36893488147419103232 : Int) ≤ v
    · have high : ¬ (v : Int) < 55340232221128654848 := fun high => range ⟨low, high⟩
      simp [low, high, some, bytes_returns, segment_bytes, few, few']
      rfl
    · simp [low, some, bytes_returns, segment_bytes, few, few']
      rfl
  · have few' : ¬ (size v : Int) ≤ 256 := by omega
    by_cases low : (36893488147419103232 : Int) ≤ v
    · have high : ¬ (v : Int) < 55340232221128654848 := fun high => range ⟨low, high⟩
      simp [low, high, some, bytes_returns, segment_bytes, few, few']
      rfl
    · simp [low, some, bytes_returns, segment_bytes, few, few']
      rfl

theorem bits_back (bits : List Bool) : integerBits (decodeInteger bits false) bits.length false = bits :=
  integerBits_decodeInteger bits

theorem whole_tail_bits {bits : List Bool} (whole : bits.length % 8 = 0) :
    matchTail (ofBits bits) (.atom "all") 8 = Bool.true := by
  simpa [matchTail, ofBits, pack_bitSize] using whole

/-- Every item comes back from its number. -/
theorem item_number {x : Term} (is : Item x) :
    «item/1» (.integer (num x)) = .ok (.tuple #[.atom "ok", x]) := by
  rcases is with ⟨n, rfl, low, high⟩ | ⟨bytes, rfl, short⟩
  · have low' : (36893488147419103232 : Int) ≤ num (.integer n) := by simp only [num]; omega
    have high' : num (.integer n) < (55340232221128654848 : Int) := by simp only [num]; omega
    have back : num (.integer n) - 36893488147419103232 - 9223372036854775808 = n := by
      simp only [num]; omega
    unfold «item/1»
    simp only [Erlang.erlang.«>=/2_integers», Erlang.erlang.«</2_integers», low', high',
      ite_true, Except.andAlso_true, Except.guard_ok, Term.true, Erlang.erlang.«-/2_integers»,
      ok_bind, back]
    rfl
  · obtain ⟨above, under⟩ := marked_bounds bytes
    have exact : size (decodeInteger (marked bytes) false) = bytes.length + 1 :=
      size_exact _ _ above (by rw [Nat.pow_succ]; omega)
    have positive : 0 < decodeInteger (marked bytes) false :=
      Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) above
    have other : decodeInteger (marked bytes) false < 36893488147419103232 ∨
        55340232221128654848 ≤ decodeInteger (marked bytes) false := by
      by_cases few : bytes.length ≤ 8
      · have := Nat.pow_le_pow_right (n := 256) (by decide) few
        left; omega
      · have := Nat.pow_le_pow_right (n := 256) (by decide) (show 9 ≤ bytes.length by omega)
        right; omega
    have back : integerBits (decodeInteger (marked bytes) false) ((bytes.length + 1) * 8) false =
        marked bytes := by
      have := bits_back (marked bytes)
      rwa [marked_length] at this
    have first : matchInteger (ofBits (marked bytes)) (.integer 8) 1 Bool.false Bool.false =
        some (.integer 1, ofBits (toBits ⟨bytes.toArray⟩ 0)) := by
      have := matchInteger_prefix (integerBits 1 8 false) (toBits ⟨bytes.toArray⟩ 0)
      rw [integerBits_length, show decodeInteger (integerBits 1 8 false) false = 1 by decide] at this
      exact this
    rw [num_bytes, item_step _ positive other, exact, back, first, extract_some]
    simp only [whole_tail_bits (show (toBits ⟨bytes.toArray⟩ 0).length % 8 = 0 by
      rw [toBits_length_aligned]; omega), show bytes.length + 1 ≤ 256 by omega, ite_true, bin_bits]

/-- Whole bytes are a binary. -/
theorem bits_bin {bits : List Bool} (whole : bits.length % 8 = 0) :
    ∃ bytes : List UInt8, ofBits bits = bin bytes ∧ bytes.length * 8 = bits.length := by
  have whole' : (⟨bits.length % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 := Fin.ext whole
  refine ⟨(pack bits).data.toList, ?_, ?_⟩
  · unfold ofBits bin; congr
  · have size := pack_bitSize bits
    rw [whole'] at size
    unfold bitSize at size
    have same : (pack bits).data.toList.length = (pack bits).size := by
      rw [Array.length_toList]; rfl
    rw [same]
    split at size
    · omega
    · simpa using size

/-- Any number gives an item, or an error. -/
theorem item_safe (n : Int) : «item/1» (.integer n) = .ok (.atom "error") ∨
    ∃ x, Item x ∧ «item/1» (.integer n) = .ok (.tuple #[.atom "ok", x]) := by
  by_cases integer : 36893488147419103232 ≤ n ∧ n < 55340232221128654848
  · obtain ⟨low, high⟩ := integer
    refine .inr ⟨.integer (n - 36893488147419103232 - 9223372036854775808),
      .inl ⟨_, rfl, by omega, by omega⟩, ?_⟩
    unfold «item/1»
    simp only [Erlang.erlang.«>=/2_integers», Erlang.erlang.«</2_integers», low, high,
      ite_true, Except.andAlso_true, Except.guard_ok, Term.true, Erlang.erlang.«-/2_integers»,
      ok_bind]
    rfl
  by_cases positive : 0 < n
  case neg =>
    refine .inl ?_
    unfold «item/1»
    simp [show ¬ (36893488147419103232 : Int) ≤ n by omega, positive]
  obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  rw [item_step v (by omega) (by omega)]
  have filled : 1 ≤ size v := by unfold size; split <;> omega
  have front := matchInteger_take (integerBits v (size v * 8) false) 8
    (by rw [integerBits_length]; omega)
  simp only [Int.cast_ofNat_Int] at front
  rw [front, extract_some]
  split
  case h_2 => exact .inl rfl
  split
  case h_2 => exact .inl rfl
  split
  case isFalse => exact .inl rfl
  rename_i few
  have length : ((integerBits v (size v * 8) false).drop 8).length = (size v - 1) * 8 := by
    rw [List.length_drop, integerBits_length]; omega
  obtain ⟨bytes, same, count⟩ := bits_bin (bits := (integerBits v (size v * 8) false).drop 8)
    (by rw [length]; omega)
  refine .inr ⟨bin bytes, .inr ⟨bytes, rfl, by omega⟩, by rw [same]⟩

end IBLTProof
