module

public import TopLemmas

@[expose] public section

namespace MisraGriesProof
open Lynx EntriesProof Elixir.Probably.MisraGries

/-! Whole lists of items. -/

/-- How often an item is in a list. -/
def occ (items : List Term) (x : Term) : Nat :=
  match items with
  | [] => 0
  | item :: items => (if Same x item then 1 else 0) + occ items x

theorem add_all_returns {size : Nat} (items : List Term) : ∀ {total error : Nat} {es : Entries},
    Good size es total error → (∀ item ∈ items, Item item) →
    total + items.length ≤ 72057594037927935 →
    ∃ (fs : Entries) (error' : Nat),
      «add_all/2» (sketch size (enc es) total error) (Term.list items) =
        .ok (sketch size (enc fs) (total + items.length) error') ∧
      Good size fs (total + items.length) error' ∧ Follows es fs error error' (occ items) := by
  induction items with
  | nil =>
    intro total error es good _ _
    refine ⟨es, error, ?_, good, fun x => by simp [occ]⟩
    rw [«add_all/2».eq_def]; simp [Term.getMapKeys]
  | cons item items ih =>
    intro total error es good all under
    simp only [List.length_cons] at under ⊢
    obtain ⟨fs, error', added, good', one⟩ := add_returns (amount := 1) good
      (all item List.mem_cons_self) (by omega)
    obtain ⟨gs, error'', rest, good'', more⟩ := ih good'
      (fun x mem => all x (List.mem_cons_of_mem _ mem)) (by omega)
    rw [show total + 1 + items.length = total + (items.length + 1) by omega] at rest good''
    refine ⟨gs, error'', ?_, good'', fun x => ?_⟩
    · rw [«add_all/2».eq_def]
      simp only [Int.cast_ofNat_Int] at added
      simp only [Term.getMapKeys]
      simp [-Int.natCast_add, added, rest]
    · have := one x
      have := more x
      simp only [occ] at *
      constructor <;> omega

/-! Sketches with the same counts are equal, whatever order their maps are in. -/

theorem find_of_look {es : Entries} (counters : Counters es) (x : Term) :
    find es x = if look es x = 0 then none else some (look es x) := by
  unfold look
  cases found : find es x with
  | none => rfl
  | some n =>
    obtain ⟨e, mem, _, rfl⟩ := find_mem found
    have := (counters e mem).2
    simp [show e.2 ≠ 0 by omega]

theorem Item.canonical {t : Term} (is : Item t) : t.Canonical := by
  rcases is with ⟨n, rfl, _⟩ | ⟨bytes, rfl, _⟩
  · exact .integer _
  · exact .bitstring _ _ _

theorem perm_of_look {es fs : Entries} (distinctE : Distinct es) (distinctF : Distinct fs)
    (countersE : Counters es) (countersF : Counters fs) (same : ∀ x, look es x = look fs x) :
    es.Perm fs := by
  have part : ∀ {es fs : Entries}, Distinct es → Counters es → Counters fs →
      (∀ x, look es x = look fs x) → ∀ e ∈ es, e ∈ fs := by
    intro es fs distinct countersE countersF same e mem
    have found := mem_find distinct mem
    rw [find_of_look countersE, same, ← find_of_look countersF] at found
    obtain ⟨f, inside, equal, count⟩ := find_mem found
    have key : e.1 = f.1 := Term.eq_of_canonical (countersE e mem).1.canonical
      (countersF f inside).1.canonical equal
    rw [show e = f from Prod.ext key count.symm]
    exact inside
  exact (List.perm_ext_iff_of_nodup distinctE.nodup distinctF.nodup).mpr fun e =>
    ⟨part distinctE countersE countersF same e,
      part distinctF countersF countersE (fun x => (same x).symm) e⟩

theorem merge_either_way {size a b errorA errorB : Nat} {es fs : Entries}
    (goodA : Good size es a errorA) (goodB : Good size fs b errorB)
    (under : a + b ≤ 72057594037927935) :
    ∃ (gs hs : Entries) (error : Nat),
      «merge/2» (sketch size (enc es) a errorA) (sketch size (enc fs) b errorB) =
        .ok (sketch size (enc gs) (a + b) error) ∧
      «merge/2» (sketch size (enc fs) b errorB) (sketch size (enc es) a errorA) =
        .ok (sketch size (enc hs) (a + b) error) ∧ Distinct gs ∧ hs.Perm gs := by
  obtain ⟨fs', gs, permF, permG, mergedG, goodG, _⟩ := merge_returns goodA goodB under
  obtain ⟨es', hs, permE, permH, mergedH, goodH, _⟩ := merge_returns goodB goodA (by omega)
  have both : (bumpAll es fs').Perm (bumpAll fs es') := by
    refine perm_of_look (distinct_bumpAll _ goodA.distinct) (distinct_bumpAll _ goodB.distinct)
      (counters_bumpAll _ (goodB.counters.perm permF) goodA.counters)
      (counters_bumpAll _ (goodA.counters.perm permE) goodB.counters) fun x => ?_
    have left : look fs' x = look fs x := by rw [look, find_perm goodB.distinct permF]; rfl
    have right : look es' x = look es x := by rw [look, find_perm goodA.distinct permE]; rfl
    rw [look_bumpAll _ _ (goodB.distinct.perm permF), look_bumpAll _ _ (goodA.distinct.perm permE),
      left, right, Nat.add_comm]
  have cut := cutOf_perm (both.map Prod.snd) size
  have kept : (cutBack size (bumpAll es fs')).Perm (cutBack size (bumpAll fs es')) := by
    unfold cutBack; rw [cut]; exact lowered_perm _ both
  refine ⟨gs, hs, _, mergedG, ?_, goodG.distinct, permH.trans (kept.symm.trans permG.symm)⟩
  rw [mergedH, cut, Nat.add_comm b a, Nat.add_comm errorB errorA]

end MisraGriesProof
