module

public import Lynx
public import Lynx.Modules.Erlang.erlang

@[expose] public section

namespace KeptProof
open Lynx Lynx.Term.Bitstring

/-! Items of the sketches that keep the items themselves. -/

/-- A binary holding the given bytes. -/
abbrev bin (bytes : List UInt8) : Term := .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

/-- An integer of at most 64 bits, or a binary of at most 65,535 bytes. -/
def Item (t : Term) : Prop :=
  (∃ n : Int, t = .integer n ∧ -9223372036854775808 ≤ n ∧ n < 9223372036854775808) ∨
    ∃ bytes : List UInt8, t = bin bytes ∧ bytes.length ≤ 65535

/-- What guards check of an item. -/
def itemGuard (t : Term) : Except Exception Term :=
  Except.orElse
    (Except.andAlso (Erlang.erlang.«is_integer/1» t)
      (Except.andAlso (Erlang.erlang.«>=/2» t (.integer (-9223372036854775808)))
        (Erlang.erlang.«</2» t (.integer 9223372036854775808))))
    (Except.andAlso (Erlang.erlang.«is_binary/1» t) do
      let size ← Erlang.erlang.«byte_size/1» t
      Erlang.erlang.«=</2» size (.integer 65535))

theorem item_cases (t : Term) :
    (Item t ∧ itemGuard t = .ok Term.true) ∨ (¬ Item t ∧ itemGuard t = .ok Term.false) := by
  have other : (∀ n, t ≠ .integer n) → (∀ bytes, t ≠ bin bytes) → ¬ Item t := by
    rintro ints bins (⟨n, same, _⟩ | ⟨bytes, same, _⟩)
    · exact ints n same
    · exact bins bytes same
  cases t with
  | integer n =>
    by_cases low : -9223372036854775808 ≤ n
    · by_cases high : n < 9223372036854775808
      · refine .inl ⟨.inl ⟨n, rfl, low, high⟩, ?_⟩
        simp [itemGuard, low, high, Except.orElse]
      · refine .inr ⟨?_, by simp [itemGuard, low, high, Except.orElse]⟩
        rintro (⟨m, same, _, under⟩ | ⟨_, same, _⟩)
        · injection same with same; omega
        · cases same
    · refine .inr ⟨?_, by simp [itemGuard, low, Except.orElse]⟩
      rintro (⟨m, same, above, _⟩ | ⟨_, same, _⟩)
      · injection same with same; omega
      · cases same
  | bitstring bytes last aligned =>
    by_cases whole : last = 0
    · subst whole
      obtain ⟨⟨bytes⟩⟩ := bytes
      have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
      by_cases short : bytes.length ≤ 65535
      · refine .inl ⟨.inr ⟨bytes, rfl, short⟩, ?_⟩
        have short' : (bytes.length : Int) ≤ 65535 := by omega
        simp [itemGuard, Except.orElse, size, short']
      · refine .inr ⟨?_, ?_⟩
        · rintro (⟨_, same, _⟩ | ⟨other, same, under⟩)
          · cases same
          · injection same with same
            injection same with same
            have : bytes = other := by injection same
            subst this; exact short under
        · have short' : ¬ (bytes.length : Int) ≤ 65535 := by omega
          simp [itemGuard, Except.orElse, size, short']
    · refine .inr ⟨other (fun _ => by intro h; cases h) ?_, ?_⟩
      · intro bytes same
        injection same with _ same
        exact whole same
      · have no : Erlang.erlang.«is_binary/1» (.bitstring bytes last aligned) = .ok Term.false := by
          unfold Erlang.erlang.«is_binary/1»
          split
          · rename_i same; cases same; exact absurd rfl whole
          · rfl
        simp [itemGuard, Except.orElse, no, Term.false]
  | _ => exact .inr ⟨other (fun _ => by intro h; cases h) (fun _ => by intro h; cases h), rfl⟩

theorem Item.canonical {t : Term} (is : Item t) : t.Canonical := by
  rcases is with ⟨n, rfl, _⟩ | ⟨bytes, rfl, _⟩
  · exact .integer _
  · exact .bitstring _ _ _

end KeptProof
