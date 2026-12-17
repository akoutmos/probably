module

public import CutLemmas
public import MisraGriesShape

@[expose] public section

namespace MisraGriesProof
open Lynx EntriesProof

/-! Building maps from lists, and comparing them. -/

theorem ok_bind (value : Term) (next : Term → Except Lynx.Exception Term) :
    (Except.ok value >>= next) = next value := by
  simp only [bind, Except.bind]

/-- Putting items into an empty map one by one, when they are all different. -/
theorem put_new {es : Entries} {x : Term} (none : find es x = none) (n : Nat) :
    put x n es = es ++ [(x, n)] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [find] at none
    split at none
    · cases none
    · rename_i other
      rw [put, ite_eq_right other, ih none]; rfl

/-- Putting items into a map one by one, as `maps:from_list/1` does. -/
def putAll (es : Entries) : Entries → Entries
  | [] => es
  | f :: fs => putAll (put f.1 f.2 es) fs

theorem putAll_enc (fs : Entries) : ∀ es : Entries,
    Term.mapPutAll (enc es) (enc fs) = enc (putAll es fs) := by
  induction fs with
  | nil => intro es; rfl
  | cons f fs ih =>
    intro es
    show Term.mapPutAll (Term.mapPut f.1 (.integer f.2) (enc es)) (enc fs) = _
    rw [put_enc, ih]; rfl

theorem putAll_new (fs : Entries) : ∀ es : Entries, Distinct (es ++ fs) →
    putAll es fs = es ++ fs := by
  induction fs with
  | nil => intro es _; simp [putAll]
  | cons f fs ih =>
    intro es distinct
    have apart : find es f.1 = none := look_none fun e mem same => by
      have := (List.pairwise_append.mp distinct).2.2 e mem f List.mem_cons_self
      exact this same.symm
    rw [putAll, put_new apart, ih _ (by simpa using distinct)]
    simp

theorem from_list_returns (fs : Entries) :
    Erlang.maps.«from_list/1» (pairs fs) = .ok (.map (enc (putAll [] fs))) := by
  have made := putAll_enc fs []
  have listed := Term.pairList?_list (enc fs)
  rw [← pairs_enc] at listed
  simp only [Erlang.maps.«from_list/1», listed]
  rw [← made]; rfl

/-- Two sketches with the same counters are equal, whatever order their maps are in. -/
theorem same_sketch {size total error : Nat} {es fs : Entries} (distinct : Distinct es)
    (perm : fs.Perm es) :
    Same (sketch size (enc es) total error) (sketch size (enc fs) total error) := by
  have inner : Term.compareExact (Term.fuel (.map (enc es)) (.map (enc fs))) (.map (enc es))
      (.map (enc fs)) = .eq := by
    refine Term.map_compareExact_eq_of_lookup _ _ fun q => ?_
    rw [lookup_enc, lookup_enc, find_perm distinct perm]
    cases find es q with
    | none => exact .none
    | some n => exact .some (Term.compareExact_self _)
  refine Term.map_compareExact_eq_of_lookup _ _ fun q => ?_
  simp only [Term.mapLookup_cons, Term.mapLookup_nil]
  split
  · exact .some (Term.compareExact_self _)
  split
  · exact .some (Term.compareExact_self _)
  split
  · exact .some inner
  split
  · exact .some (Term.compareExact_self _)
  split
  · exact .some (Term.compareExact_self _)
  · exact .none

theorem equal_of_same {a b : Term} (same : Same a b) :
    Erlang.erlang.«=:=/2» a b = .ok Term.true := by
  simp [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide, same]

theorem sketches_equal {size total error : Nat} {es fs : Entries} (distinct : Distinct es)
    (perm : fs.Perm es) :
    Erlang.erlang.«=:=/2» (sketch size (enc es) total error) (sketch size (enc fs) total error) =
      .ok Term.true := equal_of_same (same_sketch distinct perm)

end MisraGriesProof
