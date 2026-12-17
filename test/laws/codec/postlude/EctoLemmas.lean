module

public import DecodeLemmas
public import Elixir.Probably.Ecto

@[expose] public section

namespace HLLProof
open Lynx Lynx.Term.Bitstring CodecProof Elixir.Probably.HLL Elixir.Probably.Codec Elixir.Probably.Ecto

theorem dump_returns {n sum : Nat} {bytes : List UInt8} {dumper params : Term}
    (summed : «checksum/2» (.integer n) (bin bytes) = .ok (.integer sum)) :
    «dump/3» (sk (.integer n) (bin bytes)) dumper params =
      .ok (.tuple #[.atom "ok", ofBits (fields 1 n sum (toBits ⟨bytes.toArray⟩ 0))]) := by
  unfold «dump/3»
  simp [Term.getMapKeys, encode_returns summed]

theorem load_fields {n sum : Nat} {bytes : List UInt8} {loader params : Term} (good : Good n bytes)
    (bound : sum < 2 ^ 32)
    (summed : «checksum/2» (.integer n) (bin bytes) = .ok (.integer sum)) :
    «load/3» (ofBits (fields 1 n sum (toBits ⟨bytes.toArray⟩ 0))) loader params =
      .ok (.tuple #[.atom "ok", sk (.integer n) (bin bytes)]) := by
  have decoded := decode_fields good bound summed
  unfold «load/3»
  unfold ofBits at decoded ⊢
  simp [decoded, Term.getMapKeys]

theorem load_safe (column : Term) {loader params : Term} :
    (column = .atom "nil" ∧
        «load/3» column loader params = .ok (.tuple #[.atom "ok", .atom "nil"])) ∨
      «load/3» column loader params = .ok (.atom "error") ∨
      ∃ (n : Nat) (bytes : List UInt8), Good n bytes ∧
        «load/3» column loader params = .ok (.tuple #[.atom "ok", sk (.integer n) (bin bytes)]) := by
  by_cases none : column = .atom "nil"
  · subst none; exact .inl ⟨rfl, by simp [«load/3»]⟩
  · rcases decode_safe column with
      ⟨reason, failed⟩ | ⟨n, bytes, good, decoded⟩ | ⟨n, k, w, _, _, decoded⟩
    · refine .inr (.inl ?_)
      unfold «load/3»
      split
      · rename_i eq; simp_all
      · simp [failed]
    · refine .inr (.inr ⟨n, bytes, good, ?_⟩)
      unfold «load/3»
      split
      · rename_i eq; simp_all
      · simp [decoded, Term.getMapKeys]
    · refine .inr (.inl ?_)
      unfold «load/3»
      split
      · rename_i eq; simp_all
      · simp [decoded, Term.getMapKeys]

end HLLProof
