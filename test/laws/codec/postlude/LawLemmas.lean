module

public import EctoLemmas
public import Elixir.Probably.CodecLawsTest

@[expose] public section

namespace Elixir.Probably.CodecLawsTest
open Lynx HLLProof CodecProof

/-! What the helpers of the laws return. -/

theorem hll_eq (p registers : Term) : «hll/2» p registers = .ok (sk p registers) := rfl

theorem bloom_eq (blocks hashes t : Term) : «bloom/3» blocks hashes t =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Probably.Bloom"), (.atom "blocks", blocks),
      (.atom "hashes", hashes), (.atom "tree", t)]) := rfl

theorem valid_hll {n : Nat} {bytes : List UInt8} (good : HLLProof.Good n bytes) :
    «valid?/1» (sk (.integer n) (bin bytes)) = .ok Term.true := by
  unfold «valid?/1»
  simp [Term.getMapKeys, valid_of_good good]

theorem valid_bloom {n k : Nat} {w : BloomProof.Bits} (size : BloomProof.Size n k)
    (good : BloomProof.Good w) : «valid?/1» (BloomProof.filter n k w) = .ok Term.true := by
  unfold «valid?/1»
  simp [Term.getMapKeys, BloomProof.valid_of_good size good]

end Elixir.Probably.CodecLawsTest
