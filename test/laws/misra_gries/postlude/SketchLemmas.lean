module

public import MisraGriesLemmas

@[expose] public section

namespace MisraGriesProof
open Lynx EntriesProof Elixir.Probably.MisraGries

/-! Whole sketches. What is taken off the counters is added to the error. -/

theorem counters_cut {size : Nat} {es : Entries} (counters : Counters es) :
    Counters (cutBack size es) := by
  intro f mem
  obtain ⟨e, inside, rfl, more⟩ := lowered_mem mem
  exact ⟨(counters e inside).1, by simp only; omega⟩

theorem counters_put {x : Term} {n : Nat} {es : Entries} (item : Item x) (some : 1 ≤ n)
    (counters : Counters es) : Counters (put x n es) := by
  intro e mem
  rcases put_mem mem with old | rfl | ⟨f, inside, rfl⟩
  · exact counters e old
  · exact ⟨item, some⟩
  · exact ⟨(counters f inside).1, some⟩

theorem counters_bumpAll (fs : Entries) (counters' : Counters fs) : ∀ {es : Entries},
    Counters es → Counters (bumpAll es fs) := by
  induction fs with
  | nil => intro es counters; exact counters
  | cons f fs ih =>
    intro es counters
    have first := counters' f List.mem_cons_self
    exact ih (fun e mem => counters' e (List.mem_cons_of_mem _ mem))
      (counters_put first.1 (by have := first.2; omega) counters)

/-- Cutting back what was just counted gives a valid sketch again. -/
theorem finish {size total error : Nat} {es : Entries} (some : 1 ≤ size) (most : size ≤ 65535)
    (distinct : Distinct es) (counters : Counters es)
    (share : sum es + (size + 1) * error ≤ total) (under : total ≤ 72057594037927935) :
    ∃ fs : Entries, fs.Perm (cutBack size es) ∧
      «cut_back/3» (.map (enc es)) (.integer size) (.integer error) =
        .ok (.tuple #[.map (enc fs),
          .integer ((error + cutOf size (es.map Prod.snd) : Nat) : Int)]) ∧
      Good size fs total (error + cutOf size (es.map Prod.snd)) ∧
      ∀ x, look fs x = look es x - cutOf size (es.map Prod.snd) := by
  obtain ⟨fs, perm, cut⟩ := cut_back_returns some distinct (fun e mem => (counters e mem).2) error
  obtain ⟨few, taken⟩ := cut_facts some es
  have apart : Distinct (cutBack size es) := distinct_lowered _ distinct
  refine ⟨fs, perm, cut, ⟨some, most, apart.perm perm, (counters_cut counters).perm perm, ?_, ?_,
    under⟩, fun x => ?_⟩
  · rw [perm.length_eq]; exact few
  · rw [sum_perm perm, Nat.mul_add]; omega
  · rw [look, find_perm apart perm]; exact look_lowered _ distinct x

theorem add_up_returns {total amount : Nat} (under : total + amount ≤ 72057594037927935) :
    «add_up/2» (.integer total) (.integer amount) =
      .ok (.integer ((total + amount : Nat) : Int)) := by
  have sum : (total : Int) + amount = ((total + amount : Nat) : Int) := by omega
  unfold «add_up/2»
  simp [-Int.natCast_add, sum, show ((total + amount : Nat) : Int) ≤ 72057594037927935 by omega]

/-- What a sketch says about every item after counting, given what it said before: the
estimate grows by what was counted, except for what is added to the error. -/
def Follows (es fs : Entries) (error error' : Nat) (added : Term → Nat) : Prop :=
  ∀ x, look fs x ≤ look es x + added x ∧
    look es x + added x + error ≤ look fs x + error'

theorem add_returns {size total error amount : Nat} {es : Entries} {item : Term}
    (good : Good size es total error) (is : Item item)
    (under : total + amount ≤ 72057594037927935) :
    ∃ (fs : Entries) (error' : Nat),
      «add/3» (sketch size (enc es) total error) item (.integer amount) =
        .ok (sketch size (enc fs) (total + amount) error') ∧
      Good size fs (total + amount) error' ∧
      Follows es fs error error' fun x => if Same x item then amount else 0 := by
  obtain ⟨some, most, distinct, counters, few, share, _⟩ := id good
  by_cases none : amount = 0
  · subst none
    refine ⟨es, error, ?_, good, fun x => by simp⟩
    unfold «add/3»
    rcases is with ⟨n, rfl, low, high⟩ | ⟨bytes, rfl, short⟩
    · simp [Term.getMapKeys, low, high, Except.orElse]
    · have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
      simp [Term.getMapKeys, Except.orElse, size, show (bytes.length : Int) ≤ 65535 by omega]
  · obtain ⟨fs, perm, cut, good', looks⟩ := finish (error := error) some most
      (distinct_put (x := item) (n := look es item + amount) distinct)
      (counters_put is (by omega) counters)
      (by have := sum_bump item amount es; unfold bump at this; rw [this]; omega) under
    refine ⟨fs, _, ?_, good', fun x => ?_⟩
    · have counted := count_returns es item amount
      have total' := add_up_returns under
      have positive : 0 < amount := by omega
      have low' : (1 : Int) ≤ size := by omega
      have high' : (size : Int) ≤ 65535 := by omega
      unfold bump at counted
      unfold «add/3»
      simp only
      split
      · rename_i zero; injection zero; omega
      · rcases is with ⟨n, rfl, low, high⟩ | ⟨bytes, rfl, short⟩
        · simp [-Int.natCast_add, Term.getMapKeys, low, high, Except.orElse, positive, low',
            high', total', counted, cut]
        · have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
          simp [-Int.natCast_add, Term.getMapKeys, Except.orElse, size,
            show (bytes.length : Int) ≤ 65535 by omega, positive, low', high', total', counted, cut]
    · have grown := look_bump item amount es x
      unfold bump at grown
      rw [looks, grown]
      simp only
      constructor <;> omega

theorem merge_returns {size a b errorA errorB : Nat} {es fs : Entries}
    (goodA : Good size es a errorA) (goodB : Good size fs b errorB)
    (under : a + b ≤ 72057594037927935) :
    ∃ (fs' gs : Entries), fs'.Perm fs ∧ gs.Perm (cutBack size (bumpAll es fs')) ∧
      «merge/2» (sketch size (enc es) a errorA) (sketch size (enc fs) b errorB) =
        .ok (sketch size (enc gs) (a + b)
          (errorA + errorB + cutOf size ((bumpAll es fs').map Prod.snd))) ∧
      Good size gs (a + b) (errorA + errorB + cutOf size ((bumpAll es fs').map Prod.snd)) ∧
      ∀ x, look gs x = look es x + look fs x - cutOf size ((bumpAll es fs').map Prod.snd) := by
  obtain ⟨some, most, distinct, counters, few, share, _⟩ := goodA
  obtain ⟨fs', perm, listed⟩ := to_list_returns goodB.distinct
  have share' := goodB.share
  have both : sum (bumpAll es fs') + (size + 1) * (errorA + errorB) ≤ a + b := by
    rw [sum_bumpAll, sum_perm perm, Nat.mul_add]; omega
  obtain ⟨gs, perm', cut, good, looks⟩ := finish (error := errorA + errorB) some most
    (distinct_bumpAll fs' distinct) (counters_bumpAll fs' (goodB.counters.perm perm) counters)
    both under
  refine ⟨fs', gs, perm, perm', ?_, good, fun x => ?_⟩
  · have counted := count_all_returns fs' es
    have total := add_up_returns under
    have errors : (errorA : Int) + errorB = ((errorA + errorB : Nat) : Int) := by omega
    unfold «merge/2»
    simp [-Int.natCast_add, Term.getMapKeys, show (1 : Int) ≤ size by omega,
      show (size : Int) ≤ 65535 by omega, total, listed, counted, errors, cut,
      Erlang.erlang.«and/2»]
  · have same : look fs' x = look fs x := by rw [look, find_perm goodB.distinct perm]; rfl
    rw [looks, look_bumpAll fs' es (goodB.distinct.perm perm), same]

theorem new_returns {size : Nat} (some : 1 ≤ size) (most : size ≤ 65535) :
    «new/1» (.integer size) = .ok (sketch size (enc []) 0 0) := by
  unfold «new/1»
  simp [show (1 : Int) ≤ size by omega, show (size : Int) ≤ 65535 by omega, enc]

theorem new_good {size : Nat} (some : 1 ≤ size) (most : size ≤ 65535) : Good size [] 0 0 :=
  ⟨some, most, List.Pairwise.nil, fun _ mem => (by cases mem), by simp, by simp [sum], by decide⟩

theorem estimate_returns {size total error : Nat} (es : Entries) (item : Term) :
    «estimate/2» (sketch size (enc es) total error) item = .ok (.integer (look es item : Nat)) := by
  have keys := keys_single es item
  unfold «estimate/2»
  cases found : find es item with
  | none => simp only [found] at keys; simp [Term.getMapKeys] at keys ⊢; simp [keys, look, found]
  | some n => simp only [found] at keys; simp [Term.getMapKeys] at keys ⊢; simp [keys, look, found]

theorem error_returns {size total error : Nat} (entries : List (Term × Term)) :
    «error/1» (sketch size entries total error) = .ok (.integer error) := by
  unfold «error/1»; simp [Term.getMapKeys]

theorem total_returns {size total error : Nat} (entries : List (Term × Term)) :
    «total/1» (sketch size entries total error) = .ok (.integer total) := by
  unfold «total/1»; simp [Term.getMapKeys]

end MisraGriesProof
