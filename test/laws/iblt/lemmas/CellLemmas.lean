module

public import EntryLemmas

@[expose] public section

namespace IBLTProof
open Lynx EntriesProof

/-! Cells, as maps from places to three numbers that wrap around. Nothing here is about
Elixir's code. -/

/-- How many items are in a cell, their hashes added up, and the items added up. -/
structure Cell where
  count : Int
  check : Int
  sum : Int
deriving DecidableEq

def zero : Cell := ⟨0, 0, 0⟩
def Cell.add (a b : Cell) : Cell := ⟨a.count + b.count, a.check + b.check, a.sum + b.sum⟩
def Cell.times (n : Int) (a : Cell) : Cell := ⟨n * a.count, n * a.check, n * a.sum⟩

/-- The number from `-half` to `half - 1` that is a multiple of `2 * half` away. -/
def wrap (half n : Int) : Int := (n + half) % (2 * half) - half

/-- Where counts and hashes wrap around, and where items do. -/
abbrev half : Int := 36028797018963968
set_option exponentiation.threshold 4096 in
def halfSum : Int := (2 ^ 2111 : Nat)

set_option exponentiation.threshold 4096 in
theorem halfSum_pos : 0 < halfSum := Int.natCast_pos.mpr (Nat.pow_pos (by decide))

theorem wrap_within {h : Int} (some : 0 < h) (n : Int) : -h ≤ wrap h n ∧ wrap h n < h := by
  unfold wrap
  have := Int.emod_nonneg (n + h) (show 2 * h ≠ 0 by omega)
  have := Int.emod_lt_of_pos (n + h) (show 0 < 2 * h by omega)
  omega

theorem wrap_small {h n : Int} (low : -h ≤ n) (high : n < h) : wrap h n = n := by
  unfold wrap
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- Wrapping early changes nothing. -/
theorem wrap_add (h a b : Int) : wrap h (wrap h a + b) = wrap h (a + b) := by
  unfold wrap
  rw [show (a + h) % (2 * h) - h + b + h = (a + h) % (2 * h) + b by omega, Int.emod_add_emod,
    show a + h + b = a + b + h by omega]

theorem wrap_zero {h : Int} (some : 0 < h) : wrap h 0 = 0 := wrap_small (by omega) some

def Cell.wrapped (a : Cell) : Cell :=
  ⟨wrap half a.count, wrap half a.check, wrap halfSum a.sum⟩

theorem wrapped_add (a b : Cell) : (a.wrapped.add b).wrapped = (a.add b).wrapped := by
  simp only [Cell.wrapped, Cell.add, wrap_add]

theorem add_comm (a b : Cell) : a.add b = b.add a := by
  simp only [Cell.add, Int.add_comm]

theorem wrapped_add' (a b : Cell) : (a.add b.wrapped).wrapped = (a.add b).wrapped := by
  rw [add_comm, wrapped_add, add_comm]

theorem wrapped_zero : zero.wrapped = zero := by
  simp only [Cell.wrapped, zero, wrap_zero (show 0 < half by decide), wrap_zero halfSum_pos]

theorem zero_add (a : Cell) : zero.add a = a := by simp [Cell.add, zero]
theorem add_zero (a : Cell) : a.add zero = a := by simp [Cell.add, zero]
theorem add_assoc (a b c : Cell) : (a.add b).add c = a.add (b.add c) := by
  simp only [Cell.add, Int.add_assoc]

theorem wrapped_wrapped (a : Cell) : a.wrapped.wrapped = a.wrapped := by
  have := wrapped_add a zero
  rwa [add_zero, add_zero] at this

/-- A cell whose numbers do not wrap around. -/
def Cell.Small (a : Cell) : Prop :=
  (-half ≤ a.count ∧ a.count < half) ∧ (-half ≤ a.check ∧ a.check < half) ∧
    (-halfSum ≤ a.sum ∧ a.sum < halfSum)

theorem wrapped_small (a : Cell) : a.wrapped.Small :=
  ⟨wrap_within (by decide) _, wrap_within (by decide) _, wrap_within halfSum_pos _⟩

theorem small_wrapped {a : Cell} (small : a.Small) : a.wrapped = a := by
  obtain ⟨⟨l1, h1⟩, ⟨l2, h2⟩, ⟨l3, h3⟩⟩ := small
  simp only [Cell.wrapped, wrap_small l1 h1, wrap_small l2 h2, wrap_small l3 h3]

/-! What is in a table: for each place, what would be there if nothing wrapped around. -/

abbrev Content := Nat → Cell

def none : Content := fun _ => zero
def Content.add (a b : Content) : Content := fun p => (a p).add (b p)
def Content.times (n : Int) (a : Content) : Content := fun p => (a p).times n
/-- Only one cell, at one place. -/
def at' (p : Nat) (c : Cell) : Content := fun q => if q = p then c else zero

/-- Contents that no table tells apart. -/
def Like (a b : Content) : Prop := ∀ p, (a p).wrapped = (b p).wrapped

theorem Like.refl (a : Content) : Like a a := fun _ => rfl
theorem Like.symm {a b : Content} (like : Like a b) : Like b a := fun p => (like p).symm
theorem Like.trans {a b c : Content} (first : Like a b) (second : Like b c) : Like a c :=
  fun p => (first p).trans (second p)

theorem Like.of_eq {a b : Content} (same : ∀ p, a p = b p) : Like a b := fun p => by rw [same p]

theorem Like.add {a b c d : Content} (first : Like a b) (second : Like c d) :
    Like (a.add c) (b.add d) := fun p => by
  show ((a p).add (c p)).wrapped = ((b p).add (d p)).wrapped
  rw [← wrapped_add, first p, wrapped_add, ← wrapped_add', second p, wrapped_add']

theorem wrap_times (h n a : Int) : wrap h (n * wrap h a) = wrap h (n * a) := by
  unfold wrap
  congr 1
  apply Int.emod_emod_of_dvd _ (Int.dvd_refl _) |>.symm.trans
  have split : n * ((a + h) % (2 * h) - h) + h = n * a + h + (2 * h) * (-(n * ((a + h) / (2 * h)))) := by
    have := Int.emod_add_mul_ediv (a + h) (2 * h)
    have : (a + h) % (2 * h) - h = a - (2 * h) * ((a + h) / (2 * h)) := by omega
    rw [this, Int.mul_sub, Int.mul_neg, Int.mul_left_comm n]
    omega
  rw [split, Int.add_mul_emod_self_left, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

theorem Like.times {a b : Content} (like : Like a b) (n : Int) :
    Like (a.times n) (b.times n) := fun p => by
  have same := like p
  simp only [Cell.wrapped, Cell.mk.injEq] at same
  simp only [Content.times, Cell.times, Cell.wrapped, Cell.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← wrap_times, same.1, wrap_times]
  · rw [← wrap_times, same.2.1, wrap_times]
  · rw [← wrap_times, same.2.2, wrap_times]

/-! Maps of cells. -/

/-- A cell as Elixir has it. -/
abbrev term (c : Cell) : Term := .tuple #[.integer c.count, .integer c.check, .integer c.sum]

theorem term_inj {a b : Cell} (same : term a = term b) : a = b := by
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  simpa [term] using same

/-- The entries of a map that holds a content: each place once, only places in the table, and
no cells without anything in them. -/
structure Holds (size : Nat) (entries : List (Term × Term)) (content : Content) : Prop where
  distinct : Distinct entries
  typed : ∀ e ∈ entries, ∃ (p : Nat) (c : Cell), e = (.integer p, term c) ∧ p < size ∧ c ≠ zero ∧
    c.Small
  look : ∀ p : Nat, Term.mapLookup entries (.integer p) =
    if (content p).wrapped = zero then Option.none else some (term (content p).wrapped)

theorem integer_same {a : Term} {n : Int} : Same a (.integer n) ↔ a = .integer n :=
  Term.compareExact_eq_integer a n

theorem Holds.like {size : Nat} {entries : List (Term × Term)} {a b : Content}
    (holds : Holds size entries a) (like : Like a b) : Holds size entries b :=
  ⟨holds.distinct, holds.typed, fun p => by rw [holds.look, like p]⟩

/-- Only terms that are places are found. -/
theorem Holds.only {size : Nat} {entries : List (Term × Term)} {content : Content}
    (holds : Holds size entries content) {q v : Term} (found : Term.mapLookup entries q = some v) :
    ∃ p : Nat, q = .integer p := by
  rw [lookup_raw] at found
  obtain ⟨e, mem, same, _⟩ := find_mem found
  obtain ⟨p, c, rfl, _⟩ := holds.typed e mem
  exact ⟨p, integer_same.mp same⟩

/-- Tables with the same content are the same, whatever order their maps are in. -/
theorem Holds.same {size : Nat} {es fs : List (Term × Term)} {a b : Content}
    (left : Holds size es a) (right : Holds size fs b) (like : Like a b) :
    Same (.map es) (.map fs) := by
  refine Term.map_compareExact_eq_of_lookup _ _ fun q => ?_
  have right := right.like like.symm
  cases found : Term.mapLookup es q with
  | some v =>
    obtain ⟨p, rfl⟩ := left.only found
    rw [left.look] at found
    rw [right.look, found]
    exact .some (Term.compareExact_self _)
  | none =>
    cases found' : Term.mapLookup fs q with
    | none => exact .none
    | some v =>
      obtain ⟨p, rfl⟩ := right.only found'
      rw [left.look] at found
      rw [right.look, found] at found'
      cases found'

theorem Holds.empty (size : Nat) : Holds size [] none :=
  ⟨List.Pairwise.nil, fun _ mem => (by cases mem), fun p => by
    simp [none, wrapped_zero, Term.mapLookup_nil]⟩

/-- A table without anything in it has no entries. -/
theorem Holds.nothing {size : Nat} {entries : List (Term × Term)} {content : Content}
    (holds : Holds size entries content) (like : Like content none) : entries = [] := by
  cases entries with
  | nil => rfl
  | cons e es =>
    obtain ⟨p, c, rfl, _⟩ := holds.typed e List.mem_cons_self
    have look := holds.look p
    rw [like p] at look
    simp [none, wrapped_zero, Term.mapLookup_cons] at look

theorem Holds.something {size : Nat} {entries : List (Term × Term)} {content : Content}
    (holds : Holds size entries content) (empty : entries = []) : Like content none := by
  subst empty
  intro p
  have look := holds.look p
  rw [Term.mapLookup_nil] at look
  split at look
  · rename_i zero; rw [zero]; exact wrapped_zero.symm
  · cases look

theorem distinct_put {es : List (Term × Term)} (k v : Term) (distinct : Distinct es) :
    Distinct (Term.mapPut k v es) := by
  induction es with
  | nil => exact List.pairwise_singleton _ _
  | cons e es ih =>
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp distinct
    by_cases same : Same k e.1
    · rw [Term.mapPut_cons_same same]
      exact List.pairwise_cons.mpr ⟨apart, rest⟩
    · rw [Term.mapPut_cons_other same]
      refine List.pairwise_cons.mpr ⟨fun f mem equal => ?_, ih rest⟩
      have found : (Term.mapLookup (Term.mapPut k v es) e.1).isSome :=
        (Term.mapLookup_isSome _ _).mpr ⟨f, mem, equal⟩
      rw [Term.mapLookup_mapPut, ite_eq_right fun h => same (Same.symm h)] at found
      obtain ⟨g, inner, equal'⟩ := (Term.mapLookup_isSome _ _).mp found
      exact apart g inner equal'

/-- The order of the entries does not matter. -/
theorem Holds.perm {size : Nat} {es fs : List (Term × Term)} {content : Content}
    (holds : Holds size es content) (perm : fs.Perm es) : Holds size fs content :=
  ⟨holds.distinct.perm perm, fun e mem => holds.typed e (perm.mem_iff.mp mem), fun p => by
    rw [lookup_raw, find_perm holds.distinct perm, ← lookup_raw, holds.look]⟩

/-- Putting a cell at a place, or taking it away when nothing is left. -/
theorem Holds.put {size : Nat} {entries : List (Term × Term)} {content : Content}
    (holds : Holds size entries content) {p : Nat} (inside : p < size) (c : Cell) :
    ((content p).add c).wrapped ≠ zero →
      Holds size (Term.mapPut (.integer p) (term ((content p).add c).wrapped) entries)
        (content.add (at' p c)) := by
  intro some
  refine ⟨?_, ?_, fun q => ?_⟩
  · exact distinct_put _ _ holds.distinct
  · intro e mem
    have keys : ∀ {es : List (Term × Term)} {v : Term} {e : Term × Term},
        e ∈ Term.mapPut (.integer p) v es → e = (.integer p, v) ∨ e ∈ es := by
      intro es v e
      induction es with
      | nil => intro mem; exact .inl (List.mem_singleton.mp mem)
      | cons f es ih =>
        intro mem
        by_cases same : Same (.integer p) f.1
        · rw [Term.mapPut_cons_same same] at mem
          rcases List.mem_cons.mp mem with rfl | mem
          · rw [integer_same.mp (Same.symm same)]; exact .inl rfl
          · exact .inr (List.mem_cons_of_mem _ mem)
        · rw [Term.mapPut_cons_other same] at mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact .inr List.mem_cons_self
          · rcases ih mem with new | old
            · exact .inl new
            · exact .inr (List.mem_cons_of_mem _ old)
    rcases keys mem with rfl | mem
    · exact ⟨p, _, rfl, inside, some, wrapped_small _⟩
    · exact holds.typed e mem
  · rw [Term.mapLookup_mapPut]
    by_cases here : q = p
    · subst here
      rw [ite_eq_left (Term.compareExact_self _)]
      simp [Content.add, at', some]
    · have other : ¬ Same (.integer q) (.integer p) := fun same => here (by
        have := integer_same.mp same; injection this with this; omega)
      rw [ite_eq_right other, holds.look]
      simp [Content.add, at', here, add_zero]

theorem Holds.remove {size : Nat} {entries : List (Term × Term)} {content : Content}
    (holds : Holds size entries content) {p : Nat} (c : Cell)
    (nothing : ((content p).add c).wrapped = zero) :
    Holds size (entries.filter fun entry =>
        !Term.equalExact (Term.fuel (.integer p) entry.1) (.integer p) entry.1)
      (content.add (at' p c)) := by
  refine ⟨holds.distinct.sublist List.filter_sublist, fun e mem =>
    holds.typed e (List.mem_filter.mp mem).1, fun q => ?_⟩
  have filtered := Term.mapLookup_filter entries (.integer p) (.integer q)
  simp only [Term.equalExact_eq_decide] at filtered ⊢
  rw [filtered]
  by_cases here : q = p
  · subst here
    rw [ite_eq_left (Term.compareExact_self _)]
    simp [Content.add, at', nothing]
  · have other : ¬ Same (.integer q) (.integer p) := fun same => here (by
      have := integer_same.mp same; injection this with this; omega)
    rw [ite_eq_right other, holds.look]
    simp [Content.add, at', here, add_zero]

end IBLTProof
