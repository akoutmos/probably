module

public import EntryLemmas

@[expose] public section

namespace EntriesProof
open Lynx

theorem look_same {e : Term × Nat} {es : Entries} {x : Term} (same : Same x e.1) :
    look (e :: es) x = e.2 := by
  rw [look, find, ite_eq_left same]; rfl

theorem look_other {e : Term × Nat} {es : Entries} {x : Term} (other : ¬ Same x e.1) :
    look (e :: es) x = look es x := by
  rw [look, find, ite_eq_right other]; rfl

theorem look_zero {es : Entries} {x : Term} (none : find es x = none) : look es x = 0 := by
  rw [look, none]; rfl

/-! Counting an item. -/

/-- Give an item a count, in place of the one it may have. -/
def put (x : Term) (n : Nat) : Entries → Entries
  | [] => [(x, n)]
  | e :: es => if Same x e.1 then (e.1, n) :: es else e :: put x n es

/-- Count an item some more. -/
def bump (x : Term) (m : Nat) (es : Entries) : Entries := put x (look es x + m) es

theorem put_enc (x : Term) (n : Nat) (es : Entries) :
    Term.mapPut x (.integer n) (enc es) = enc (put x n es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases same : Same x e.1
    · rw [put, ite_eq_left same]
      exact Term.mapPut_cons_same same
    · rw [put, ite_eq_right same]
      exact (Term.mapPut_cons_other same).trans (congrArg _ ih)

theorem find_put (x : Term) (n : Nat) (es : Entries) (y : Term) :
    find (put x n es) y = if Same y x then some n else find es y := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases same : Same x e.1
    · rw [put, ite_eq_left same, find, find]
      by_cases here : Same y x
      · rw [ite_eq_left here, ite_eq_left (here.trans same)]
      · have : ¬ Same y e.1 := fun h => here (h.trans same.symm)
        rw [ite_eq_right here, ite_eq_right this, ite_eq_right this]
    · rw [put, ite_eq_right same, find, find, ih]
      by_cases here : Same y e.1
      · have : ¬ Same y x := fun h => same (h.symm.trans here)
        rw [ite_eq_left here, ite_eq_left here, ite_eq_right this]
      · rw [ite_eq_right here, ite_eq_right here]

theorem look_bump (x : Term) (m : Nat) (es : Entries) (y : Term) :
    look (bump x m es) y = look es y + if Same y x then m else 0 := by
  unfold look bump
  rw [find_put]
  by_cases here : Same y x
  · rw [ite_eq_left here, ite_eq_left here, find_congr here]; rfl
  · rw [ite_eq_right here, ite_eq_right here]; rfl

theorem put_mem {x : Term} {n : Nat} {es : Entries} {e : Term × Nat} (mem : e ∈ put x n es) :
    e ∈ es ∨ (e = (x, n)) ∨ ∃ f ∈ es, e = (f.1, n) := by
  induction es with
  | nil => simp [put] at mem; exact .inr (.inl mem)
  | cons f es ih =>
    rw [put] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr (.inr ⟨f, List.mem_cons_self, rfl⟩)
      · exact .inl (List.mem_cons_of_mem _ mem)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl List.mem_cons_self
      · rcases ih mem with old | new | ⟨g, inside, same⟩
        · exact .inl (List.mem_cons_of_mem _ old)
        · exact .inr (.inl new)
        · exact .inr (.inr ⟨g, List.mem_cons_of_mem _ inside, same⟩)

theorem distinct_put {x : Term} {n : Nat} {es : Entries} (distinct : Distinct es) :
    Distinct (put x n es) := by
  induction es with
  | nil => exact List.pairwise_singleton _ _
  | cons e es ih =>
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp distinct
    rw [put]
    split
    · exact List.pairwise_cons.mpr ⟨apart, rest⟩
    · rename_i other
      refine List.pairwise_cons.mpr ⟨fun f mem => ?_, ih rest⟩
      rcases put_mem mem with old | rfl | ⟨g, inside, rfl⟩
      · exact apart f old
      · exact fun same => other same.symm
      · exact apart g inside

theorem sum_cons (e : Term × Nat) (es : Entries) : sum (e :: es) = e.2 + sum es := by
  simp [sum]

theorem sum_bump (x : Term) (m : Nat) (es : Entries) : sum (bump x m es) = sum es + m := by
  unfold bump
  induction es with
  | nil => simp [put, look, find, sum]
  | cons e es ih =>
    by_cases same : Same x e.1
    · rw [look_same same, put, ite_eq_left same, sum_cons, sum_cons]; simp only; omega
    · rw [look_other same, put, ite_eq_right same, sum_cons, sum_cons, ih]; omega

/-- Count all that another list has. -/
def bumpAll (es : Entries) : Entries → Entries
  | [] => es
  | f :: fs => bumpAll (bump f.1 f.2 es) fs

theorem sum_bumpAll (fs : Entries) : ∀ es, sum (bumpAll es fs) = sum es + sum fs := by
  induction fs with
  | nil => intro es; simp [bumpAll, sum]
  | cons f fs ih => intro es; rw [bumpAll, ih, sum_bump, sum_cons]; omega

theorem distinct_bumpAll (fs : Entries) : ∀ {es}, Distinct es → Distinct (bumpAll es fs) := by
  induction fs with
  | nil => intro es distinct; exact distinct
  | cons f fs ih => intro es distinct; exact ih (distinct_put distinct)

theorem look_none {es : Entries} {x : Term} (apart : ∀ e ∈ es, ¬ Same x e.1) : find es x = none := by
  cases found : find es x with
  | none => rfl
  | some n =>
    obtain ⟨e, mem, same, _⟩ := find_mem found
    exact absurd same (apart e mem)

theorem look_bumpAll (fs : Entries) : ∀ (es : Entries), Distinct fs → ∀ x,
    look (bumpAll es fs) x = look es x + look fs x := by
  induction fs with
  | nil => intro es _ x; rfl
  | cons f fs ih =>
    intro es distinct x
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp distinct
    rw [bumpAll, ih _ rest, look_bump]
    by_cases same : Same x f.1
    · have : find fs x = none := look_none fun e mem h => apart e mem (same.symm.trans h)
      rw [look_same same, look_zero this, ite_eq_left same, Nat.add_zero]
    · rw [look_other same, ite_eq_right same, Nat.add_zero]

/-! Taking something off every counter. -/

def lowered (c : Nat) : Entries → Entries
  | [] => []
  | e :: es => if c < e.2 then (e.1, e.2 - c) :: lowered c es else lowered c es

theorem lowered_mem {c : Nat} {es : Entries} {f : Term × Nat} (mem : f ∈ lowered c es) :
    ∃ e ∈ es, f = (e.1, e.2 - c) ∧ c < e.2 := by
  induction es with
  | nil => cases mem
  | cons e es ih =>
    rw [lowered] at mem
    split at mem
    · rename_i more
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨e, List.mem_cons_self, rfl, more⟩
      · obtain ⟨g, inside, same⟩ := ih mem
        exact ⟨g, List.mem_cons_of_mem _ inside, same⟩
    · obtain ⟨g, inside, same⟩ := ih mem
      exact ⟨g, List.mem_cons_of_mem _ inside, same⟩

theorem lowered_perm (c : Nat) {es fs : Entries} (perm : fs.Perm es) :
    (lowered c fs).Perm (lowered c es) := by
  have same : ∀ es : Entries, lowered c es =
      es.filterMap fun e => if c < e.2 then some (e.1, e.2 - c) else none := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih => rw [lowered, List.filterMap_cons, ih]; split <;> simp_all
  rw [same, same]
  exact perm.filterMap _

theorem distinct_lowered (c : Nat) {es : Entries} (distinct : Distinct es) :
    Distinct (lowered c es) := by
  induction es with
  | nil => exact distinct
  | cons e es ih =>
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp distinct
    rw [lowered]
    split
    · refine List.pairwise_cons.mpr ⟨fun f mem => ?_, ih rest⟩
      obtain ⟨g, inside, rfl, _⟩ := lowered_mem mem
      exact apart g inside
    · exact ih rest

theorem look_lowered (c : Nat) {es : Entries} (distinct : Distinct es) (x : Term) :
    look (lowered c es) x = look es x - c := by
  induction es with
  | nil => simp [lowered, look, find]
  | cons e es ih =>
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp distinct
    by_cases same : Same x e.1
    · have none : find (lowered c es) x = none := look_none fun f mem h => by
        obtain ⟨g, inside, rfl, _⟩ := lowered_mem mem
        exact apart g inside (same.symm.trans h)
      rw [lowered, look_same same]
      split
      · exact look_same (e := (e.1, e.2 - c)) same
      · rw [look_zero none]; omega
    · rw [lowered, look_other same]
      split
      · exact (look_other (e := (e.1, e.2 - c)) same).trans (ih rest)
      · exact ih rest

theorem length_lowered (c : Nat) (es : Entries) :
    (lowered c es).length = (es.map Prod.snd).countP fun n => decide (c < n) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [lowered, List.map_cons, List.countP_cons]
    split <;> simp_all

/-- What is taken off is taken off every counter that has as much. -/
theorem sum_lowered (c : Nat) (es : Entries) :
    sum (lowered c es) + ((es.map Prod.snd).countP fun n => decide (c ≤ n)) * c ≤ sum es := by
  induction es with
  | nil => simp [lowered, sum]
  | cons e es ih =>
    rw [lowered, List.map_cons, List.countP_cons, sum_cons, Nat.add_mul]
    split
    · rw [sum_cons, ite_eq_left (decide_eq_true (show c ≤ e.2 by omega))]
      simp only; omega
    · by_cases equal : c ≤ e.2
      · rw [ite_eq_left (decide_eq_true equal)]; omega
      · rw [ite_eq_right (by simpa using equal)]; omega

/-! Choosing what to take off. -/

/-- The highest count that is not among the `size` highest, once there are more than
twice that many. -/
def cutOf (size : Nat) (ns : List Nat) : Nat :=
  if ns.length ≤ 2 * size then 0 else (ns.mergeSort).getD (ns.length - size - 1) 0

theorem sorted (ns : List Nat) : (ns.mergeSort).Pairwise (· ≤ ·) := by
  have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) ns
  exact this.imp fun h => by simpa using h

theorem cutOf_perm {ns ms : List Nat} (perm : ns.Perm ms) (size : Nat) :
    cutOf size ns = cutOf size ms := by
  have same : ns.mergeSort = ms.mergeSort :=
    List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h h' => Nat.le_antisymm h h')
      (sorted ns) (sorted ms)
      ((List.mergeSort_perm _ _).trans (perm.trans (List.mergeSort_perm _ _).symm))
  unfold cutOf
  rw [same, perm.length_eq]

/-- In an ascending list, as many are at least as high as one of them as come from it on,
and no more are higher than come after it. -/
theorem around {ns : List Nat} (ascending : ns.Pairwise (· ≤ ·)) {i : Nat} (within : i < ns.length) :
    ns.length - i ≤ (ns.countP fun n => decide (ns[i] ≤ n)) ∧
      (ns.countP fun n => decide (ns[i] < n)) ≤ ns.length - i - 1 := by
  have order := List.pairwise_iff_getElem.mp ascending
  constructor
  · have whole : ns = ns.take i ++ ns.drop i := (List.take_append_drop i ns).symm
    have tail : (ns.drop i).countP (fun n => decide (ns[i] ≤ n)) = (ns.drop i).length := by
      rw [List.countP_eq_length]
      intro n mem
      obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mem
      rw [List.getElem_drop]
      simp only [decide_eq_true_eq]
      rcases Nat.eq_zero_or_pos j with rfl | some
      · exact Nat.le_refl _
      · exact order i (i + j) within (by simp at lt; omega) (by omega)
    have split : ns.countP (fun n => decide (ns[i] ≤ n)) =
        (ns.take i).countP (fun n => decide (ns[i] ≤ n)) +
          (ns.drop i).countP (fun n => decide (ns[i] ≤ n)) := by
      rw [← List.countP_append, List.take_append_drop]
    rw [split, tail, List.length_drop]; omega
  · have head : (ns.take (i + 1)).countP (fun n => decide (ns[i] < n)) = 0 := by
      rw [List.countP_eq_zero]
      intro n mem
      obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mem
      rw [List.getElem_take]
      simp only [decide_eq_true_eq, Nat.not_lt]
      have : j ≤ i := by simp at lt; omega
      rcases Nat.lt_or_eq_of_le this with lt' | rfl
      · exact order j i (by omega) within lt'
      · exact Nat.le_refl _
    have split : ns.countP (fun n => decide (ns[i] < n)) =
        (ns.take (i + 1)).countP (fun n => decide (ns[i] < n)) +
          (ns.drop (i + 1)).countP (fun n => decide (ns[i] < n)) := by
      rw [← List.countP_append, List.take_append_drop]
    have := List.countP_le_length (p := fun n => decide (ns[i] < n)) (l := ns.drop (i + 1))
    rw [split, head]
    rw [List.length_drop] at this
    omega

/-- The counters after cutting back. -/
def cutBack (size : Nat) (es : Entries) : Entries := lowered (cutOf size (es.map Prod.snd)) es

theorem lowered_zero {es : Entries} (positive : ∀ e ∈ es, 1 ≤ e.2) : lowered 0 es = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [lowered, ite_eq_left (show 0 < e.2 from positive e List.mem_cons_self),
      ih fun f mem => positive f (List.mem_cons_of_mem _ mem)]
    rfl

/-- The reason for the error bound: more than `size` counters lose the whole cut. -/
theorem cut_facts {size : Nat} (some : 1 ≤ size) (es : Entries) :
    (cutBack size es).length ≤ 2 * size ∧
      sum (cutBack size es) + (size + 1) * cutOf size (es.map Prod.snd) ≤ sum es := by
  by_cases few : es.length ≤ 2 * size
  · have none : cutOf size (es.map Prod.snd) = 0 := by simp [cutOf, few]
    have := length_lowered 0 es
    have := List.countP_le_length (p := fun n => decide (0 < n)) (l := es.map Prod.snd)
    have := sum_lowered 0 es
    unfold cutBack
    rw [none]
    simp at *
    constructor <;> omega
  · generalize same : es.map Prod.snd = ns
    have length : ns.length = es.length := by rw [← same]; simp
    have perm := List.mergeSort_perm ns fun a b => decide (a ≤ b)
    have length' := perm.length_eq
    have within : ns.length - size - 1 < (ns.mergeSort).length := by omega
    obtain ⟨many, high⟩ := around (sorted ns) within
    have cut : cutOf size ns = (ns.mergeSort)[ns.length - size - 1] := by
      rw [cutOf, ite_eq_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem within]
      rfl
    rw [← cut, perm.countP_eq] at many high
    have kept := length_lowered (cutOf size ns) es
    have taken := sum_lowered (cutOf size ns) es
    rw [same] at kept taken
    have enough : size + 1 ≤ ns.countP fun n => decide (cutOf size ns ≤ n) := by omega
    have := Nat.mul_le_mul_right (cutOf size ns) enough
    unfold cutBack
    rw [same]
    constructor <;> omega

end EntriesProof
