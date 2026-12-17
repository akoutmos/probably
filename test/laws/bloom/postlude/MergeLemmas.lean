module

public import BloomLemmas

@[expose] public section

namespace BloomProof
open Lynx BlocksProof Elixir.Probably.Bloom

/-! Merging. -/

theorem or_words_returns (n : Nat) : ∀ w v : Block,
    Elixir.Probably.Blocks.«or_words/2» (Term.list (entries n fun j => .integer (w j : Nat)))
        (Term.list (entries n fun j => .integer (v j : Nat))) =
      .ok (Term.list (entries n fun j => .integer (orBlock w v j : Nat))) := by
  induction n with
  | zero => intro w v; rw [Elixir.Probably.Blocks.«or_words/2».eq_def]; simp [entries]
  | succ n ih =>
    intro w v
    have rest := ih (fun j => w (j + 1)) fun j => v (j + 1)
    rw [Elixir.Probably.Blocks.«or_words/2».eq_def]
    simp only [entries, bor_returns, ok_bind, rest]
    rfl

theorem or_merges : Merges (.atom "or") (· ||| ·) := by
  intro w v
  unfold Elixir.Probably.Blocks.«merge_block/3» block
  simp only [to_list_returns, ok_bind, or_words_returns]
  exact to_tuple_returns _ (by decide)

theorem merge_returns {n k : Nat} (size : Size n k) (w v : Bits) :
    «merge/2» (filter n k w) (filter n k v) = .ok (filter n k (orBits w v)) := by
  have merged := BlocksProof.merge_returns or_merges size.blocks w v
  unfold «merge/2»
  simp [Term.getMapKeys, size_of size, merged, Erlang.erlang.«and/2»]
  rfl

end BloomProof
