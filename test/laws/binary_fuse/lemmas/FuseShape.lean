module

public import ByteLemmas
public import Elixir.Probably.BinaryFuse

@[expose] public section

namespace FuseProof
open Lynx BytesProof Elixir.Probably.BinaryFuse

/-! What a binary fuse filter looks like, and when it is valid. -/

theorem ok_bind (value : Term) (next : Term → Except Lynx.Exception Term) :
    (Except.ok value >>= next) = next value := by
  simp only [bind, Except.bind]

/-- The struct `%Probably.BinaryFuse{}`. -/
abbrev struct (bits seed wide segments table rest : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Probably.BinaryFuse"), (.atom "bits", bits),
    (.atom "seed", seed), (.atom "segment_bits", wide), (.atom "segments", segments),
    (.atom "fingerprints", table), (.atom "rest", rest)]

def numbers (hs : List Nat) : Term := Term.list (hs.map fun h => .integer (h : Nat))

/-- Hashes from low to high, without the same one twice. -/
def Up (hs : List Nat) : Prop := hs.Pairwise (· < ·)

/-- How many segments there are, and how many cells each has: `2 ^ wide`. -/
structure Shape (wide segments : Nat) : Prop where
  low : 2 ≤ wide
  high : wide ≤ 16
  some : 1 ≤ segments
  most : segments ≤ 65536

def cells (wide segments : Nat) : Nat := (segments + 2) * 2 ^ wide

structure Good (bits seed wide segments : Nat) (table : List UInt8) (rest : List Nat) : Prop where
  either : bits = 8 ∨ bits = 16
  early : seed < 32
  shape : Shape wide segments
  size : 8 * table.length = bits * cells wide segments
  up : Up rest
  small : ∀ h ∈ rest, h < 2 ^ 58

abbrev filter (bits seed wide segments : Nat) (table : List UInt8) (rest : List Nat) : Term :=
  struct (.integer bits) (.integer seed) (.integer wide) (.integer segments) (bin table)
    (numbers rest)

theorem bsl_returns (a n : Nat) : Erlang.erlang.«bsl/2» (.integer a) (.integer n) =
    .ok (.integer (a * 2 ^ n : Nat)) := by
  simp [Erlang.erlang.«bsl/2», Int.shiftLeft_eq]

theorem ascending_returns (hs : List Nat) : ∀ low : Int,
    ((Up hs ∧ (∀ h ∈ hs, low < (h : Int) ∧ h < 2 ^ 58)) ∧
      «ascending?/2» (numbers hs) (.integer low) = .ok Term.true) ∨
    (¬ (Up hs ∧ (∀ h ∈ hs, low < (h : Int) ∧ h < 2 ^ 58)) ∧
      «ascending?/2» (numbers hs) (.integer low) = .ok Term.false) := by
  induction hs with
  | nil => intro low; exact .inl ⟨⟨List.Pairwise.nil, by simp⟩, by rw [«ascending?/2».eq_def]; rfl⟩
  | cons h hs ih =>
    intro low
    have step : «ascending?/2» (numbers (h :: hs)) (.integer low) = Except.guard
        (Except.andAlso (Erlang.erlang.«is_integer/1» (.integer h))
          (Except.andAlso (Erlang.erlang.«>/2» (.integer h) (.integer low))
            (Erlang.erlang.«</2» (.integer h) (.integer 288230376151711744))))
        (fun _ => «ascending?/2» (numbers hs) (.integer h)) (fun _ => pure (.atom "false")) := by
      rw [show numbers (h :: hs) = .cons (.integer h) (numbers hs) from rfl,
        «ascending?/2».eq_def]
    rw [step]
    by_cases above : low < (h : Int)
    case neg => exact .inr ⟨fun good => above (good.2 h List.mem_cons_self).1, by simp [above]⟩
    by_cases small : h < 2 ^ 58
    case neg =>
      refine .inr ⟨fun good => small (good.2 h List.mem_cons_self).2, ?_⟩
      simp [above, show ¬ (h : Int) < 288230376151711744 by omega]
    have small' : (h : Int) < 288230376151711744 := by omega
    rcases ih h with ⟨⟨up, all⟩, returned⟩ | ⟨bad, returned⟩
    · refine .inl ⟨⟨List.pairwise_cons.mpr ⟨fun k mem => ?_, up⟩, fun k mem => ?_⟩,
        by simp [above, small', returned]⟩
      · have := (all k mem).1; omega
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨above, small⟩
        · have := all k mem; exact ⟨by omega, this.2⟩
    · refine .inr ⟨fun good => bad ?_, by simp [above, small', returned]⟩
      obtain ⟨up, all⟩ := good
      obtain ⟨first, up⟩ := List.pairwise_cons.mp up
      exact ⟨up, fun k mem => ⟨by have := first k mem; omega,
        (all k (List.mem_cons_of_mem _ mem)).2⟩⟩

/-- What `valid?/1` returns, when there are numbers where they belong. -/
theorem valid_returns (bits seed wide segments : Nat) (table : List UInt8) (rest : List Nat) :
    (Good bits seed wide segments table rest ∧
      «valid?/1» (filter bits seed wide segments table rest) = .ok Term.true) ∨
    (¬ Good bits seed wide segments table rest ∧
      «valid?/1» (filter bits seed wide segments table rest) = .ok Term.false) := by
  have size : Erlang.erlang.«byte_size/1» (bin table) = .ok (.integer table.length) := rfl
  have no : Erlang.erlang.«=:=/2» (.atom "false") (.atom "true") = .ok (.atom "false") := by
    simp [Erlang.erlang.«=:=/2»]
  have two : (segments : Int) + 2 = ((segments + 2 : Nat) : Int) := by omega
  have shift := bsl_returns (segments + 2) wide
  by_cases b : bits = 8 ∨ bits = 16
  case neg =>
    refine .inr ⟨fun good => b good.either, ?_⟩
    have b1 : ¬ (bits : Int) = 8 := by omega
    have b2 : ¬ (bits : Int) = 16 := by omega
    unfold «valid?/1»
    simp [Term.getMapKeys, Term.isMember, b1, b2, no]
  have member : Term.isMember (.integer bits) [.integer 8, .integer 16] = .atom "true" := by
    rcases b with rfl | rfl <;> simp [Term.isMember]
  by_cases s : seed < 32
  case neg =>
    refine .inr ⟨fun good => s good.early, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, member, show ¬ (seed : Int) < 32 by omega, no]
  have s' : (seed : Int) < 32 := by omega
  by_cases w1 : 2 ≤ wide
  case neg =>
    refine .inr ⟨fun good => w1 good.shape.low, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, member, s', show ¬ (2 : Int) ≤ wide by omega, no]
  have w1' : (2 : Int) ≤ wide := by omega
  by_cases w2 : wide ≤ 16
  case neg =>
    refine .inr ⟨fun good => w2 good.shape.high, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, member, s', w1', show ¬ (wide : Int) ≤ 16 by omega, no]
  have w2' : (wide : Int) ≤ 16 := by omega
  by_cases g1 : 1 ≤ segments
  case neg =>
    refine .inr ⟨fun good => g1 good.shape.some, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, member, s', w1', w2', show ¬ (1 : Int) ≤ segments by omega, no]
  have g1' : (1 : Int) ≤ segments := by omega
  by_cases g2 : segments ≤ 65536
  case neg =>
    refine .inr ⟨fun good => g2 good.shape.most, ?_⟩
    unfold «valid?/1»
    simp [Term.getMapKeys, member, s', w1', w2', g1', show ¬ (segments : Int) ≤ 65536 by omega, no]
  have g2' : (segments : Int) ≤ 65536 := by omega
  have left : (8 : Int) * table.length = ((8 * table.length : Nat) : Int) := by omega
  have right : (bits : Int) * ((segments + 2) * 2 ^ wide : Nat) =
      ((bits * cells wide segments : Nat) : Int) := by
    unfold cells; rw [Int.natCast_mul bits]
  -- All that is left are the number of cells and the hashes.
  have rest_step : «valid?/1» (filter bits seed wide segments table rest) =
      if 8 * table.length = bits * cells wide segments then
        «ascending?/2» (numbers rest) (.integer (-1)) else .ok Term.false := by
    unfold «valid?/1»
    simp only [Term.getMapKeys]
    by_cases l : 8 * table.length = bits * cells wide segments
    · have same : Erlang.erlang.«=:=/2» (.integer ((8 * table.length : Nat) : Int))
          (.integer ((bits * cells wide segments : Nat) : Int)) = .ok (.atom "true") := by
        rw [l]; exact Erlang.erlang.«=:=/2_self» _
      simp only [Int.natCast_add, Int.cast_ofNat_Int] at shift
      simp [-Int.natCast_mul, member, s', w1', w2', g1', g2', size, left, shift, right, l]
    · have same : Erlang.erlang.«=:=/2» (.integer ((8 * table.length : Nat) : Int))
          (.integer ((bits * cells wide segments : Nat) : Int)) = .ok (.atom "false") := by
        have l' : ¬ ((8 * table.length : Nat) : Int) = ((bits * cells wide segments : Nat) : Int) :=
          fun same => l (Int.ofNat.inj same)
        simp only [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide]
        simp [-Int.natCast_mul, l']
      simp only [Int.natCast_add, Int.cast_ofNat_Int] at shift
      simp [-Int.natCast_mul, member, s', w1', w2', g1', g2', size, left, shift, right, same, l, no]
  rw [rest_step]
  by_cases l : 8 * table.length = bits * cells wide segments
  case neg => exact .inr ⟨fun good => l good.size, by rw [ite_eq_right l]⟩
  rw [ite_eq_left l]
  rcases ascending_returns rest (-1) with ⟨⟨up, all⟩, returned⟩ | ⟨bad, returned⟩
  · exact .inl ⟨⟨b, s, ⟨w1, w2, g1, g2⟩, l, up, fun h mem => (all h mem).2⟩, returned⟩
  · exact .inr ⟨fun good => bad ⟨good.up, fun h mem => ⟨by omega, good.small h mem⟩⟩, returned⟩

theorem valid_of_good {bits seed wide segments : Nat} {table : List UInt8} {rest : List Nat}
    (good : Good bits seed wide segments table rest) :
    «valid?/1» (filter bits seed wide segments table rest) = .ok Term.true := by
  rcases valid_returns bits seed wide segments table rest with ⟨_, valid⟩ | ⟨bad, _⟩
  · exact valid
  · exact absurd good bad

/-! Whatever terms are valid, they are those of a good filter. -/

theorem guard_true {check : Except Exception Term} {body other : Unit → Except Exception Term}
    (no : other () ≠ .ok Term.true) (returned : Except.guard check body other = .ok Term.true) :
    check = .ok Term.true ∧ body () = .ok Term.true := by
  cases check with
  | error e => cases e <;> first | exact absurd returned no | simp at returned
  | ok value =>
    rw [Except.guard_ok] at returned
    split at returned
    · exact ⟨rfl, returned⟩
    · exact absurd returned no

/-- A check inside a guard, where an error counts as false. -/
theorem try_true {check : Except Exception Term}
    (passed : Except.tryWith (do
        let value ← check
        Erlang.erlang.«=:=/2» value (.atom "true")) (fun value => pure value)
      (fun _ => pure (.atom "false")) = .ok Term.true) : check = .ok Term.true := by
  cases check with
  | error e => cases e <;> simp [Except.tryWith, bind, Except.bind, pure, Except.pure] at passed
  | ok value =>
    simp [pure, Except.pure, Erlang.erlang.«=:=/2»] at passed
    rw [passed]; rfl

theorem bits_member {bits : Term}
    (member : Term.isMember bits [.integer 8, .integer 16] = .atom "true") :
    ∃ b : Nat, bits = .integer b := by
  cases bits with
  | integer n =>
    by_cases eight : n = 8
    · exact ⟨8, by rw [eight]; rfl⟩
    by_cases sixteen : n = 16
    · exact ⟨16, by rw [sixteen]; rfl⟩
    simp [Term.isMember, eight, sixteen] at member
  | _ => simp [Term.isMember] at member

theorem whole_bytes {table : Term} (whole : Erlang.erlang.«is_binary/1» table = .ok Term.true) :
    ∃ bytes : List UInt8, table = bin bytes := by
  cases table with
  | bitstring bytes last aligned =>
    by_cases zero : last = 0
    · subst zero; exact ⟨bytes.data.toList, rfl⟩
    · have other : Erlang.erlang.«is_binary/1» (.bitstring bytes last aligned) = .ok Term.false := by
        unfold Erlang.erlang.«is_binary/1»
        split <;> simp_all
      rw [other] at whole
      simp at whole
  | _ => simp [Erlang.erlang.«is_binary/1»] at whole

theorem whole_number {value : Term}
    (whole : Erlang.erlang.«is_integer/1» value = .ok Term.true) : ∃ n : Int, value = .integer n := by
  cases value <;> first | exact ⟨_, rfl⟩ | simp [Erlang.erlang.«is_integer/1»] at whole

theorem ascending_shape (rest : Term) : ∀ low : Term, (low = .integer (-1) ∨ ∃ n : Nat,
    low = .integer n) → «ascending?/2» rest low = .ok Term.true → ∃ hs : List Nat, rest = numbers hs := by
  induction rest with
  | cons head tail _ ih =>
    intro low start valid
    rw [«ascending?/2».eq_def] at valid
    simp only at valid
    obtain ⟨checked, others⟩ := guard_true (by simp [pure, Except.pure]) valid
    obtain ⟨whole, checked⟩ := (Except.andAlso_eq_true _ _ _).mp checked
    obtain ⟨above, _⟩ := (Except.andAlso_eq_true _ _ _).mp checked
    obtain ⟨n, rfl⟩ : ∃ n : Int, head = .integer n := by
      cases head <;> first | exact ⟨_, rfl⟩ | simp [Erlang.erlang.«is_integer/1»] at whole
    have positive : 0 ≤ n := by
      rcases start with rfl | ⟨m, rfl⟩ <;>
        (apply Classical.byContradiction; intro no
         simp at above; omega)
    obtain ⟨h, rfl⟩ := Int.eq_ofNat_of_zero_le positive
    obtain ⟨hs, rfl⟩ := ih _ (.inr ⟨h, rfl⟩) others
    exact ⟨h :: hs, rfl⟩
  | nil => exact fun _ _ _ => ⟨[], rfl⟩
  | _ => intro _ _ valid; rw [«ascending?/2».eq_def] at valid; simp [pure, Except.pure] at valid

theorem good_of_valid {bits seed wide segments table rest : Term}
    (valid : «valid?/1» (struct bits seed wide segments table rest) = .ok Term.true) :
    ∃ (b s w g : Nat) (t : List UInt8) (r : List Nat), bits = .integer b ∧ seed = .integer s ∧
      wide = .integer w ∧ segments = .integer g ∧ table = bin t ∧ rest = numbers r ∧
      Good b s w g t r := by
  have shape : ∃ (b s w g : Nat) (t : List UInt8) (r : List Nat), bits = .integer b ∧
      seed = .integer s ∧ wide = .integer w ∧ segments = .integer g ∧ table = bin t ∧
      rest = numbers r := by
    have checked := valid
    unfold «valid?/1» at checked
    simp only [Term.getMapKeys] at checked
    obtain ⟨passed, hashes⟩ := guard_true (by simp [pure, Except.pure]) checked
    have all := try_true passed
    simp only at all hashes
    obtain ⟨hb, all⟩ := (Except.andAlso_eq_true _ _ _).mp all
    obtain ⟨hs, all⟩ := (Except.andAlso_eq_true _ _ _).mp all
    obtain ⟨s, rfl⟩ := whole_number hs
    obtain ⟨hs, all⟩ := (Except.andAlso_eq_true _ _ _).mp all
    obtain ⟨_, all⟩ := (Except.andAlso_eq_true _ _ _).mp all
    obtain ⟨hw, all⟩ := (Except.andAlso_eq_true _ _ _).mp all
    obtain ⟨w, rfl⟩ := whole_number hw
    obtain ⟨hw, all⟩ := (Except.andAlso_eq_true _ _ _).mp all
    obtain ⟨_, all⟩ := (Except.andAlso_eq_true _ _ _).mp all
    obtain ⟨hg, all⟩ := (Except.andAlso_eq_true _ _ _).mp all
    obtain ⟨g, rfl⟩ := whole_number hg
    obtain ⟨hg, all⟩ := (Except.andAlso_eq_true _ _ _).mp all
    obtain ⟨_, all⟩ := (Except.andAlso_eq_true _ _ _).mp all
    obtain ⟨ht, _⟩ := (Except.andAlso_eq_true _ _ _).mp all
    simp at hs hw hg
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ w by omega)
    obtain ⟨g, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ g by omega)
    obtain ⟨r, rfl⟩ := ascending_shape _ _ (.inl rfl) hashes
    obtain ⟨b, rfl⟩ := bits_member (Except.ok.inj hb)
    obtain ⟨t, rfl⟩ := whole_bytes ht
    exact ⟨b, s, w, g, t, r, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, s, w, g, t, r, rfl, rfl, rfl, rfl, rfl, rfl⟩ := shape
  rcases valid_returns b s w g t r with ⟨good, _⟩ | ⟨_, no⟩
  · exact ⟨b, s, w, g, t, r, rfl, rfl, rfl, rfl, rfl, rfl, good⟩
  · rw [show «valid?/1» _ = _ from no] at valid; simp at valid

end FuseProof
