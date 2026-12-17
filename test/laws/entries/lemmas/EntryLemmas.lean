module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Lynx.Modules.Erlang.maps

@[expose] public section

namespace EntriesProof
open Lynx

/-! Counters as a list of items with a count each, and what maps do to them. Items
are the same when `===` says so. -/

/-- Whether two terms are the same item. -/
abbrev Same (a b : Term) : Prop := Term.compareExact (Term.fuel a b) a b = .eq

theorem same_self (a : Term) : Same a a := Term.compareExact_self a
theorem Same.symm {a b : Term} (h : Same a b) : Same b a := Term.compareExact_eq_symm h
theorem Same.trans {a b c : Term} (h : Same a b) (h' : Same b c) : Same a c :=
  Term.compareExact_eq_trans h h'

abbrev Entries := List (Term × Nat)

/-- The bindings of a map with these counters. -/
def enc (es : Entries) : List (Term × Term) := es.map fun e => (e.1, .integer e.2)

/-- The count of an item, if it has one. -/
def find {α : Type} (es : List (Term × α)) (x : Term) : Option α :=
  match es with
  | [] => none
  | e :: es => if Same x e.1 then some e.2 else find es x

/-- The count of an item, or zero. -/
def look (es : Entries) (x : Term) : Nat := (find es x).getD 0

/-- What all counters hold together. -/
def sum (es : Entries) : Nat := (es.map Prod.snd).sum

def Distinct {α : Type} (es : List (Term × α)) : Prop := es.Pairwise fun a b => ¬ Same a.1 b.1

theorem lookup_enc (es : Entries) (x : Term) :
    Term.mapLookup (enc es) x = (find es x).map fun n => .integer n := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [enc, List.map_cons, Term.mapLookup_cons, find]
    split
    · rfl
    · exact ih

theorem lookup_raw (entries : List (Term × Term)) (x : Term) :
    Term.mapLookup entries x = find entries x := by
  induction entries with
  | nil => rfl
  | cons e es ih => rw [Term.mapLookup_cons, find, ih]

theorem find_congr {α : Type} {x y : Term} (same : Same x y) (es : List (Term × α)) : find es x = find es y := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have : Same x e.1 ↔ Same y e.1 := ⟨same.symm.trans, same.trans⟩
    simp only [find, this, ih]

theorem find_mem {α : Type} {es : List (Term × α)} {x : Term} {n : α} (found : find es x = some n) :
    ∃ e ∈ es, Same x e.1 ∧ e.2 = n := by
  induction es with
  | nil => cases found
  | cons e es ih =>
    rw [find] at found
    split at found
    · rename_i same; injection found with found
      exact ⟨e, List.mem_cons_self, same, found⟩
    · obtain ⟨f, mem, rest⟩ := ih found
      exact ⟨f, List.mem_cons_of_mem _ mem, rest⟩

theorem mem_find {α : Type} {es : List (Term × α)} (distinct : Distinct es) {e : Term × α} (mem : e ∈ es) :
    find es e.1 = some e.2 := by
  induction es with
  | nil => cases mem
  | cons f es ih =>
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [find, ite_eq_left (same_self _)]
    · have other : ¬ Same e.1 f.1 := fun same => apart e mem same.symm
      simp only [find, other, ite_false, ih rest mem]

/-- Only one counter can be for an item. -/
theorem mem_unique {α : Type} {es : List (Term × α)} (distinct : Distinct es) {e f : Term × α} (he : e ∈ es)
    (hf : f ∈ es) (same : Same e.1 f.1) : e = f := by
  induction es with
  | nil => cases he
  | cons g es ih =>
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp distinct
    rcases List.mem_cons.mp he with first | inE
    · rcases List.mem_cons.mp hf with first' | inF
      · rw [first, first']
      · exact absurd (first ▸ same) (apart f inF)
    · rcases List.mem_cons.mp hf with first' | inF
      · exact absurd (first' ▸ same.symm) (apart e inE)
      · exact ih rest inE inF

theorem Distinct.nodup {α : Type} {es : List (Term × α)} (distinct : Distinct es) : es.Nodup :=
  distinct.imp fun {a b} apart equal => apart (by rw [equal]; exact same_self _)

theorem Distinct.perm {α : Type} {es fs : List (Term × α)} (distinct : Distinct es) (perm : fs.Perm es) :
    Distinct fs :=
  (perm.pairwise_iff fun apart same => apart (Same.symm same)).mpr distinct

theorem find_perm {α : Type} {es fs : List (Term × α)} (distinct : Distinct es) (perm : fs.Perm es) (x : Term) :
    find fs x = find es x := by
  have distinct' := distinct.perm perm
  cases found : find fs x with
  | some n =>
    obtain ⟨e, mem, same, rfl⟩ := find_mem found
    rw [find_congr same, mem_find distinct (perm.mem_iff.mp mem)]
  | none =>
    cases found' : find es x with
    | none => rfl
    | some n =>
      obtain ⟨e, mem, same, rfl⟩ := find_mem found'
      rw [find_congr same, mem_find distinct' (perm.mem_iff.mpr mem)] at found
      cases found

theorem sum_perm {es fs : Entries} (perm : fs.Perm es) : sum fs = sum es :=
  (perm.map Prod.snd).foldr_eq' (fun _ _ _ _ _ => by omega) 0

/-! Enumerating a map gives its bindings, in some order. -/

theorem enumerate_raw {entries : List (Term × Term)} (distinct : Distinct entries) :
    (Term.mapEntries entries).Perm entries := by
  have apart : Distinct (Term.mapEntries entries) := Term.mapEntries_distinct entries
  refine (List.perm_ext_iff_of_nodup apart.nodup distinct.nodup).mpr fun e =>
    ⟨Term.mem_of_mem_mapEntries, fun mem => ?_⟩
  have found := mem_find distinct mem
  rw [← lookup_raw, ← Term.mapLookup_mapEntries, lookup_raw] at found
  obtain ⟨f, inside, same, value⟩ := find_mem found
  rw [mem_unique distinct mem (Term.mem_of_mem_mapEntries inside) same]
  exact inside

theorem distinct_enc {es : Entries} : Distinct (enc es) ↔ Distinct es := by
  unfold Distinct enc; rw [List.pairwise_map]

/-- Lists that encode to a list of bindings are found among them. -/
theorem perm_enc {entries : List (Term × Term)} {es : Entries} (perm : entries.Perm (enc es)) :
    ∃ fs : Entries, entries = enc fs ∧ fs.Perm es := by
  let back := fun e : Term × Term => (e.1, match e.2 with | .integer n => n.toNat | _ => 0)
  have undo : (enc es).map back = es := by simp [enc, back, Function.comp_def]
  refine ⟨entries.map back, ?_, undo ▸ perm.map back⟩
  rw [enc, List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun e mem => ?_)
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
  simp [back]

theorem enc_inj {es fs : Entries} (same : enc es = enc fs) : es = fs := by
  let back := fun e : Term × Term => (e.1, match e.2 with | .integer n => n.toNat | _ => 0)
  have undo : ∀ es, (enc es).map back = es := by intro es; simp [enc, back, Function.comp_def]
  rw [← undo es, same, undo]

theorem enumerate {es : Entries} (distinct : Distinct es) :
    ∃ fs : Entries, Term.mapEntries (enc es) = enc fs ∧ fs.Perm es :=
  perm_enc (enumerate_raw (distinct_enc.mpr distinct))

/-- Entries of a map as Elixir's two-tuples. -/
def pairs (es : Entries) : Term := Term.list (es.map fun e => .tuple #[e.1, .integer e.2])

theorem to_list_returns {es : Entries} (distinct : Distinct es) : ∃ fs : Entries, fs.Perm es ∧
    Erlang.maps.«to_list/1» (.map (enc es)) = .ok (pairs fs) := by
  obtain ⟨fs, same, perm⟩ := enumerate distinct
  refine ⟨fs, perm, ?_⟩
  simp only [Erlang.maps.«to_list/1», same]
  simp only [enc, pairs, List.map_map, Function.comp_def]

theorem dups_none (as : List Term) : as.Pairwise (fun a b => ¬ Same a b) →
    as.eraseDupsBy (fun a b => Term.equalExact (Term.fuel a b) a b) = as := by
  induction as with
  | nil => intro _; rfl
  | cons a as ih =>
    intro distinct
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp distinct
    rw [List.eraseDupsBy_cons, List.filter_eq_self.mpr, ih rest]
    intro b mem
    have : ¬ Same b a := fun same => apart b mem same.symm
    simp [Term.equalExact_eq_decide, this]

theorem map_size_raw {entries : List (Term × Term)} (distinct : Distinct entries) :
    Erlang.erlang.«map_size/1» (.map entries) = .ok (.integer entries.length) := by
  simp only [Erlang.erlang.«map_size/1»]
  rw [dups_none]
  · simp
  · rw [List.pairwise_map]; exact distinct

theorem map_size_returns {es : Entries} (distinct : Distinct es) :
    Erlang.erlang.«map_size/1» (.map (enc es)) = .ok (.integer es.length) := by
  rw [map_size_raw (distinct_enc.mpr distinct)]; simp [enc]

end EntriesProof
