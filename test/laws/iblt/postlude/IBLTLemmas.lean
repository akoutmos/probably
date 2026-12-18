module

public import IBLTShape
public import NumberLemmas
public import HashLemmas
public import Lynx.Modules.Erlang.lists

@[expose] public section

namespace IBLTProof
open Lynx EntriesProof Elixir.Probably.IBLT

/-! What the functions return, in terms of what is in a table. -/

theorem tmod_wrap {h : Int} (some : 0 < h) (n : Int) :
    (if (n + h).tmod (2 * h) < 0 then (n + h).tmod (2 * h) + h else (n + h).tmod (2 * h) - h) =
      wrap h n := by
  unfold wrap
  by_cases sign : 0 ≤ n + h
  · rw [Int.tmod_eq_emod_of_nonneg sign]
    have := Int.emod_nonneg (n + h) (show 2 * h ≠ 0 by omega)
    rw [ite_eq_right (by omega)]
  · have negative : n + h = -(-(n + h)) := by omega
    have positive : 0 ≤ -(n + h) := by omega
    generalize -(n + h) = m at negative positive
    rw [negative, Int.neg_tmod, Int.tmod_eq_emod_of_nonneg positive]
    have low := Int.emod_nonneg m (show 2 * h ≠ 0 by omega)
    have high := Int.emod_lt_of_pos m (show 0 < 2 * h by omega)
    have split := Int.emod_add_mul_ediv m (2 * h)
    by_cases zero : m % (2 * h) = 0
    · rw [zero]
      have : -m % (2 * h) = 0 := Int.emod_eq_zero_of_dvd
        (Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero zero))
      rw [this]; simp
    · have : -m % (2 * h) = 2 * h - m % (2 * h) := by
        have same : -m = (2 * h - m % (2 * h)) + 2 * h * (-(m / (2 * h)) - 1) := by
          rw [Int.mul_sub, Int.mul_neg]; omega
        rw [same, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [this, ite_eq_left (by omega)]; omega

theorem wrap_returns {h : Int} (some : 0 < h) (n : Int) :
    «wrap/2» (.integer n) (.integer h) = .ok (.integer (wrap h n)) := by
  have minus : Erlang.erlang.«-/1» (.integer h) = .ok (.integer (-h)) := rfl
  have no : Erlang.erlang.«=:=/2» (.atom "false") (.atom "true") = .ok (.atom "false") := by
    simp [Erlang.erlang.«=:=/2»]
  have rest : Erlang.erlang.«rem/2» (.integer (n + h)) (.integer (2 * h)) =
      .ok (.integer ((n + h).tmod (2 * h))) := by
    simp [Erlang.erlang.«rem/2», show ¬ h = 0 by omega]
  unfold «wrap/2»
  by_cases inside : -h ≤ n ∧ n < h
  · simp [minus, inside.1, inside.2, wrap_small inside.1 inside.2]
  · have outer := tmod_wrap some n
    by_cases low : -h ≤ n
    · have high : ¬ n < h := fun high => inside ⟨low, high⟩
      by_cases sign : (n + h).tmod (2 * h) < 0 <;> simp only [sign, ite_true, ite_false] at outer <;>
        simp [minus, low, high, no, rest, sign, outer]
    · by_cases sign : (n + h).tmod (2 * h) < 0 <;> simp only [sign, ite_true, ite_false] at outer <;>
        simp [minus, low, no, rest, sign, outer]

/-- Adding to the cell at a place. -/
theorem store_returns {size : Nat} {es : List (Term × Term)} {content : Content}
    (holds : Holds size es content) {p : Nat} (inside : p < size) (a b : Cell)
    (same : (content p).wrapped = a.wrapped) :
    ∃ es', «store/5» (.map es) (.integer p) (.integer (a.count + b.count))
        (.integer (a.check + b.check)) (.integer (a.sum + b.sum)) = .ok (.map es') ∧
      Holds size es' (content.add (at' p b)) := by
  have full : ((content p).add b).wrapped = (a.add b).wrapped := by
    rw [← wrapped_add, same, wrapped_add]
  have one := wrap_returns (show 0 < half by decide) (a.count + b.count)
  have two := wrap_returns (show 0 < half by decide) (a.check + b.check)
  have three := wrap_returns halfSum_pos (a.sum + b.sum)
  unfold «store/5»
  rw [halfSum_is]
  simp only [half] at one two
  rw [one, two, three]
  simp only [ok_bind]
  by_cases nothing : (a.add b).wrapped = zero
  · rw [← full] at nothing
    refine ⟨_, ?_, holds.remove b nothing⟩
    rw [full] at nothing
    simp only [Cell.wrapped, Cell.add, zero, Cell.mk.injEq] at nothing
    obtain ⟨z1, z2, z3⟩ := nothing
    simp only [half] at z1 z2
    rw [z1, z2, z3]
    rfl
  · have some := nothing
    rw [← full] at some
    refine ⟨_, ?_, holds.put inside b some⟩
    rw [full]
    split
    · rename_i z1 z2 z3
      injection z1 with z1; injection z2 with z2; injection z3 with z3
      exact absurd (by simp only [Cell.wrapped, Cell.add, half, z1, z2, z3, zero]) nothing
    · rfl

theorem blend_returns {size : Nat} {es : List (Term × Term)} {content : Content}
    (holds : Holds size es content) {p : Nat} (inside : p < size) (b : Cell) :
    ∃ es', «blend/3» (.map es) (.integer p) (term b) = .ok (.map es') ∧
      Holds size es' (content.add (at' p b)) := by
  have look := holds.look p
  have keys : Term.getMapKeys [.integer p] (.map es) =
      (Term.mapLookup es (.integer p)).toList := Term.getMapKeys_single _ _
  unfold «blend/3»
  by_cases nothing : (content p).wrapped = zero
  · rw [ite_eq_left nothing] at look
    obtain ⟨es', stored, holds'⟩ := store_returns holds inside zero b
      (nothing.trans wrapped_zero.symm)
    simp only [zero, Int.zero_add] at stored
    refine ⟨es', ?_, holds'⟩
    simp only [keys, look, Option.toList]
    exact stored
  · rw [ite_eq_right nothing] at look
    obtain ⟨es', stored, holds'⟩ := store_returns holds inside (content p).wrapped b
      (wrapped_wrapped _).symm
    refine ⟨es', ?_, holds'⟩
    simp only [keys, look, Option.toList, Erlang.erlang.«+/2_integers», ok_bind]
    exact stored

/-- The same cell at several places. -/
def spread : List Nat → Cell → Content
  | [], _ => none
  | p :: ps, c => (at' p c).add (spread ps c)

def numbers (ps : List Nat) : Term := Term.list (ps.map fun p => .integer (p : Nat))

theorem content_assoc (a b c : Content) (p : Nat) :
    ((a.add b).add c) p = (a.add (b.add c)) p := add_assoc _ _ _

theorem put_returns {size : Nat} (c : Cell) (ps : List Nat) : ∀ {es : List (Term × Term)}
    {content : Content}, Holds size es content → (∀ p ∈ ps, p < size) →
      ∃ es', «put/3» (.map es) (numbers ps) (term c) = .ok (.map es') ∧
        Holds size es' (content.add (spread ps c)) := by
  induction ps with
  | nil =>
    intro es content holds _
    refine ⟨es, by rw [«put/3».eq_def]; rfl, holds.like (.of_eq fun p => ?_)⟩
    exact (add_zero _).symm
  | cons p ps ih =>
    intro es content holds inside
    obtain ⟨es₁, blended, holds₁⟩ := blend_returns holds (inside p List.mem_cons_self) c
    obtain ⟨es₂, rest, holds₂⟩ := ih holds₁ fun q mem => inside q (List.mem_cons_of_mem _ mem)
    refine ⟨es₂, ?_, holds₂.like (.of_eq (content_assoc _ _ _))⟩
    rw [show numbers (p :: ps) = .cons (.integer p) (numbers ps) from rfl, «put/3».eq_def]
    simp only [blended, ok_bind, rest]

/-! Where an item goes, and what it adds there. -/

theorem column_returns (seed width : Nat) (small : seed < 2 ^ 29) (some : 1 ≤ width) :
    ∃ c : Nat, «column/2» (.integer seed) (.integer width) = .ok (.integer c) ∧ c < width := by
  refine ⟨(seed * width) >>> 29, ?_, ?_⟩
  · unfold «column/2»
    simp only [Erlang.erlang.«*/2_integers», ok_bind]
    rw [← Int.natCast_mul]; rfl
  · rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm width]
    exact Nat.mul_lt_mul_of_pos_right small some

theorem next_returns (seed step : Nat) :
    ∃ s : Nat, «next/2» (.integer seed) (.integer step) = .ok (.integer s) ∧ s < 2 ^ 29 := by
  have masked := Erlang.erlang.«band/2_mask» ((seed * 331804573 + step : Nat) : Int) 29 (by omega)
  refine ⟨(seed * 331804573 + step) % 2 ^ 29, ?_, Nat.mod_lt _ (by decide)⟩
  have product : (seed : Int) * 331804573 + step = ((seed * 331804573 + step : Nat) : Int) := by omega
  unfold «next/2»
  simp only [Erlang.erlang.«*/2_integers», ok_bind, Erlang.erlang.«+/2_integers», product]
  simpa using masked

/-- The places of a hash: one in each of four rows, so no two are the same. -/
theorem places_returns (h width : Nat) (some : 1 ≤ width) : ∃ ps : List Nat,
    «places/2» (.integer h) (.integer width) = .ok (numbers ps) ∧ ps.Nodup ∧ ps ≠ [] ∧
      ∀ p ∈ ps, p < 4 * width := by
  have shift : Erlang.erlang.«bsr/2» (.integer h) (.integer 29) =
      .ok (.integer ((h >>> 29 : Nat) : Int)) := rfl
  have mask : Erlang.erlang.«band/2» (.integer h) (.integer 536870911) =
      .ok (.integer ((h % 2 ^ 29 : Nat) : Int)) := by
    have := Erlang.erlang.«band/2_mask» (h : Int) 29 (by omega)
    simpa using this
  obtain ⟨s2, second, small2⟩ := next_returns (h % 2 ^ 29) (h >>> 29)
  obtain ⟨s3, third, small3⟩ := next_returns s2 (h >>> 29)
  obtain ⟨s4, fourth, small4⟩ := next_returns s3 (h >>> 29)
  obtain ⟨c1, column1, under1⟩ := column_returns _ width (Nat.mod_lt h (by decide)) some
  obtain ⟨c2, column2, under2⟩ := column_returns s2 width small2 some
  obtain ⟨c3, column3, under3⟩ := column_returns s3 width small3 some
  obtain ⟨c4, column4, under4⟩ := column_returns s4 width small4 some
  refine ⟨[c1, width + c2, 2 * width + c3, 3 * width + c4], ?_, ?_, by simp, ?_⟩
  · unfold «places/2»
    simp only [shift, mask, ok_bind, second, third, fourth, column1, column2, column3, column4,
      Erlang.erlang.«+/2_integers», Erlang.erlang.«*/2_integers»]
    simp [numbers, pure, Except.pure]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    omega
  · intro p mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    omega

theorem spread_at (c : Cell) {ps : List Nat} (apart : ps.Nodup) (p : Nat) :
    spread ps c p = if p ∈ ps then c else zero := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp apart
    show (at' q c p).add (spread ps c p) = _
    rw [ih rest]
    by_cases here : p = q
    · subst here; simp [at', fresh, add_zero]
    · simp [at', here, zero_add]

/-- The hash of an item, which exists. -/
noncomputable def hashOf (x : Term) : Nat := Classical.choose (ItemsProof.hash_returns x)

theorem hash_is (x : Term) : Elixir.Probably.Hash.«hash/1» x = .ok (.integer (hashOf x)) :=
  (Classical.choose_spec (ItemsProof.hash_returns x)).1

/-- The places of an item in a table, which exist when it has a width. -/
noncomputable def placesOf (width : Nat) (x : Term) : List Nat :=
  if some : 1 ≤ width then Classical.choose (places_returns (hashOf x) width some) else []

theorem places_are {width : Nat} (some : 1 ≤ width) (x : Term) :
    «places/2» (.integer (hashOf x)) (.integer width) = .ok (numbers (placesOf width x)) ∧
      (placesOf width x).Nodup ∧ placesOf width x ≠ [] ∧
      ∀ p ∈ placesOf width x, p < 4 * width := by
  unfold placesOf
  rw [dite_eq_left some]
  exact Classical.choose_spec (places_returns (hashOf x) width some)

/-- What one item adds to each of its cells. -/
noncomputable def unit (x : Term) : Cell := ⟨1, (hashOf x % 2 ^ 32 : Nat), num x⟩

/-- What one item adds to a table. -/
noncomputable def only (width : Nat) (x : Term) : Content := spread (placesOf width x) (unit x)

theorem check_is (x : Term) : Erlang.erlang.«band/2» (.integer (hashOf x)) (.integer 4294967295) =
    .ok (.integer (hashOf x % 2 ^ 32 : Nat)) := by
  have := Erlang.erlang.«band/2_mask» (hashOf x : Int) 32 (by omega)
  simpa using this

theorem times_zero (n : Int) : zero.times n = zero := by simp [Cell.times, zero]

theorem spread_times (ps : List Nat) (c : Cell) (n : Int) (p : Nat) :
    spread ps (c.times n) p = ((spread ps c).times n) p := by
  induction ps with
  | nil => exact (times_zero n).symm
  | cons q ps ih =>
    show (at' q (c.times n) p).add (spread ps (c.times n) p) =
      ((at' q c p).add (spread ps c p)).times n
    rw [ih]
    show (at' q (c.times n) p).add ((spread ps c p).times n) = _
    unfold at'
    by_cases here : p = q
    · simp [here, Cell.add, Cell.times, Int.mul_add]
    · simp [here, Cell.add, Cell.times, zero]

/-- Adding an item any number of times. -/
theorem change_returns {width : Nat} {es : List (Term × Term)} {content : Content}
    (good : Good width es content) {x : Term} (is : Item x) (n : Int) :
    ∃ es', «change/3» (table width es) x (.integer n) = .ok (table width es') ∧
      Good width es' (content.add ((only width x).times n)) := by
  obtain ⟨placed, _, _, inside⟩ := places_are good.some x
  obtain ⟨es', put, holds⟩ := put_returns ((unit x).times n) (placesOf width x) good.holds inside
  refine ⟨es', ?_, good.some, good.most, holds.like (.add (.refl _) (.of_eq (spread_times _ _ _)))⟩
  have some : (1 : Int) ≤ width := by have := good.some; omega
  have most : (width : Int) ≤ 375016 := by have := good.most; omega
  have cell : term ((unit x).times n) =
      .tuple #[.integer n, .integer (n * (hashOf x % 2 ^ 32 : Nat)), .integer (n * num x)] := by
    simp [term, Cell.times, unit]
  rw [cell] at put
  have hash := hash_is x
  have check := check_is x
  have number := number_returns is
  unfold «change/3»
  simp only [Term.getMapKeys]
  rcases is with ⟨m, rfl, low, high⟩ | ⟨bytes, rfl, short⟩
  · simp [-Int.natCast_emod, some, most, low, high, Except.orElse, hash, check, number, placed, put]
  · have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
    simp [-Int.natCast_emod, some, most, Except.orElse, size,
      show (bytes.length : Int) ≤ 255 by omega, hash, check, number, placed, put]

theorem new_returns {d : Nat} (some : 1 ≤ d) (most : d ≤ 1000000) : ∃ width : Nat,
    «new/1» (.integer d) = .ok (table width []) ∧ Good width [] none := by
  have some' : (1 : Int) ≤ d := by omega
  have most' : (d : Int) ≤ 1000000 := by omega
  have quotient := Erlang.erlang.«div/2_nonneg» (3 * (d : Int) + 7) 8 (by omega) (by decide)
  have width : (3 * (d : Int) + 7) / 8 + 16 = (((3 * d + 7) / 8 + 16 : Nat) : Int) := by omega
  refine ⟨(3 * d + 7) / 8 + 16, ?_, by omega, by omega, Holds.empty _⟩
  unfold «new/1»
  simp [-Int.natCast_add, some', most', quotient, width]

/-! Lists of items. -/

/-- What all items of a list add to a table. -/
noncomputable def total (width : Nat) : List Term → Content
  | [] => none
  | x :: xs => (only width x).add (total width xs)

theorem total_append (width : Nat) (xs ys : List Term) (p : Nat) :
    total width (xs ++ ys) p = ((total width xs).add (total width ys)) p := by
  induction xs with
  | nil => exact (zero_add _).symm
  | cons x xs ih =>
    show ((only width x) p).add (total width (xs ++ ys) p) = _
    rw [ih]; exact (add_assoc _ _ _).symm

theorem times_one (c : Cell) : c.times 1 = c := by simp [Cell.times]

theorem add_all_returns {width : Nat} (xs : List Term) : ∀ {es : List (Term × Term)}
    {content : Content}, Good width es content → (∀ x ∈ xs, Item x) →
      ∃ es', «add_all/2» (table width es) (Term.list xs) = .ok (table width es') ∧
        Good width es' (content.add (total width xs)) := by
  induction xs with
  | nil =>
    intro es content good _
    refine ⟨es, by rw [«add_all/2».eq_def]; simp [Term.getMapKeys], good.some, good.most,
      good.holds.like (.of_eq fun p => (add_zero _).symm)⟩
  | cons x xs ih =>
    intro es content good all
    obtain ⟨es₁, added, good₁⟩ := change_returns good (all x List.mem_cons_self) 1
    obtain ⟨es₂, rest, good₂⟩ := ih good₁ fun y mem => all y (List.mem_cons_of_mem _ mem)
    refine ⟨es₂, ?_, good₂.some, good₂.most, good₂.holds.like (.of_eq fun p => ?_)⟩
    · rw [show Term.list (x :: xs) = .cons x (Term.list xs) from rfl, «add_all/2».eq_def]
      simp only [Term.getMapKeys]
      simp [added, rest]
    · show ((content p).add ((only width x p).times 1)).add _ = _
      rw [times_one]; exact add_assoc _ _ _

/-! Merging and subtracting. -/

def cellOf : Term → Cell
  | .tuple ⟨[.integer c, .integer k, .integer s]⟩ => ⟨c, k, s⟩
  | _ => zero

/-- What the entries of a map add to a table, each a number of times. -/
def entered (n : Int) : List (Term × Term) → Content
  | [] => none
  | (.integer p, v) :: es => (at' p.toNat ((cellOf v).times n)).add (entered n es)
  | _ :: es => entered n es

theorem blend_all_returns {size : Nat} (n : Int) (fs : List (Term × Term)) :
    ∀ {es : List (Term × Term)} {content : Content}, Holds size es content →
      (∀ e ∈ fs, Fits size e) → ∃ es',
        «blend_all/3» (.map es) (Term.list (fs.map fun e => .tuple #[e.1, e.2])) (.integer n) =
          .ok (.map es') ∧ Holds size es' (content.add (entered n fs)) := by
  induction fs with
  | nil =>
    intro es content holds _
    exact ⟨es, by rw [«blend_all/3».eq_def]; rfl, holds.like (.of_eq fun p => (add_zero _).symm)⟩
  | cons f fs ih =>
    intro es content holds all
    obtain ⟨p, c, rfl, inside, _, _⟩ := all f List.mem_cons_self
    obtain ⟨es₁, blended, holds₁⟩ := blend_returns holds inside (c.times n)
    obtain ⟨es₂, rest, holds₂⟩ := ih holds₁ fun e mem => all e (List.mem_cons_of_mem _ mem)
    refine ⟨es₂, ?_, holds₂.like (.of_eq (content_assoc _ _ _))⟩
    rw [List.map_cons, show ∀ ts : List Term, Term.list (Term.tuple #[.integer p, term c] :: ts) =
      .cons (.tuple #[.integer p, term c]) (Term.list ts) from fun _ => rfl, «blend_all/3».eq_def]
    simp only [Erlang.erlang.«*/2_integers», ok_bind]
    rw [show Term.tuple #[.integer (n * c.count), .integer (n * c.check), .integer (n * c.sum)] =
      term (c.times n) from rfl, blended, ok_bind, rest]

theorem entered_find (n : Int) (size : Nat) (fs : List (Term × Term)) : Distinct fs →
    (∀ e ∈ fs, Fits size e) → ∀ p : Nat,
      entered n fs p = ((find fs (.integer p)).elim zero cellOf).times n := by
  induction fs with
  | nil => intro _ _ p; exact (times_zero n).symm
  | cons f fs ih =>
    intro distinct typed p
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp distinct
    obtain ⟨q, c, rfl, _⟩ := typed f List.mem_cons_self
    have below := ih rest (fun e mem => typed e (List.mem_cons_of_mem _ mem)) p
    show (at' (q : Int).toNat ((cellOf (term c)).times n) p).add (entered n fs p) = _
    rw [below, Int.toNat_natCast, show cellOf (term c) = c from rfl, find]
    by_cases here : p = q
    · subst here
      have none : find fs (.integer (p : Int)) = Option.none := by
        cases found : find fs (.integer (p : Int)) with
        | none => rfl
        | some v =>
          obtain ⟨e, mem, same, _⟩ := find_mem found
          exact absurd same (apart e mem)
      rw [none, ite_eq_left (same_self _)]
      show (at' p (c.times n) p).add (zero.times n) = c.times n
      rw [times_zero, add_zero]; simp [at']
    · have other : ¬ Same (.integer (p : Int)) (.integer (q : Int)) := fun same => here (by
        have := integer_same.mp same; injection this with this; omega)
      rw [ite_eq_right other]
      simp [at', here, zero_add]

/-- The entries of a table add its content. -/
theorem entered_is {size : Nat} {es : List (Term × Term)} {content : Content}
    (holds : Holds size es content) (n : Int) :
    Like (entered n (Term.mapEntries es)) (content.times n) := by
  have perm := enumerate_raw holds.distinct
  have distinct := holds.distinct.perm perm
  have look : ∀ p : Nat, find (Term.mapEntries es) (.integer p) =
      if (content p).wrapped = zero then Option.none else some (term (content p).wrapped) := by
    intro p; rw [find_perm holds.distinct perm, ← lookup_raw, holds.look]
  have typed : ∀ e ∈ Term.mapEntries es, Fits size e := fun e mem =>
    holds.typed e (perm.mem_iff.mp mem)
  generalize Term.mapEntries es = fs at *
  have value := entered_find n size fs distinct typed
  refine Like.trans (.of_eq value) (Like.trans ?_ (Like.times (a := fun p => (content p).wrapped)
    (fun p => wrapped_wrapped _) n))
  refine .of_eq fun p => ?_
  rw [look]
  split
  · rename_i zero'; show _ = ((content p).wrapped).times n; rw [zero']; rfl
  · rfl

theorem both_returns {width : Nat} {es fs : List (Term × Term)} {a b : Content}
    (left : Good width es a) (right : Good width fs b) :
    (∃ gs, «merge/2» (table width es) (table width fs) = .ok (table width gs) ∧
      Good width gs (a.add b)) ∧
    ∃ gs, «subtract/2» (table width es) (table width fs) = .ok (table width gs) ∧
      Good width gs (a.add (b.times (-1))) := by
  have some : (1 : Int) ≤ width := by have := left.some; omega
  have most : (width : Int) ≤ 375016 := by have := left.most; omega
  have listed : Erlang.maps.«to_list/1» (.map fs) =
      .ok (Term.list ((Term.mapEntries fs).map fun e => .tuple #[e.1, e.2])) := rfl
  have typed : ∀ e ∈ Term.mapEntries fs, Fits (4 * width) e := fun e mem =>
    right.holds.typed e ((enumerate_raw right.holds.distinct).mem_iff.mp mem)
  constructor
  · obtain ⟨gs, blended, holds⟩ := blend_all_returns 1 (Term.mapEntries fs) left.holds typed
    refine ⟨gs, ?_, left.some, left.most, holds.like (.add (.refl _) ?_)⟩
    · unfold «merge/2»
      simp only [Term.getMapKeys]
      simp [some, most, listed, blended, Erlang.erlang.«and/2»]
    · exact (entered_is right.holds 1).trans (.of_eq fun p => times_one _)
  · obtain ⟨gs, blended, holds⟩ := blend_all_returns (-1) (Term.mapEntries fs) left.holds typed
    refine ⟨gs, ?_, left.some, left.most, holds.like (.add (.refl _) (entered_is right.holds (-1)))⟩
    unfold «subtract/2»
    simp only [Term.getMapKeys]
    simp [some, most, listed, blended, Erlang.erlang.«and/2»]

end IBLTProof
