module

public import KLLLemmas

@[expose] public section

namespace KLLProof
open Lynx Elixir.Probably.KLL

/-! Quantiles: walking over the items in order until enough of them are passed. -/

/-- Items with how often each counts. -/
abbrev Weighted := List (Term × Nat)

def pair (e : Term × Nat) : Term := .tuple #[e.1, .integer e.2]

/-- How many items have a property, with all that each counts for. -/
def counted (p : Term → Bool) : Weighted → Nat
  | [] => 0
  | e :: es => (if p e.1 then e.2 else 0) + counted p es

theorem counted_append (p : Term → Bool) (es fs : Weighted) :
    counted p (es ++ fs) = counted p es + counted p fs := by
  induction es with
  | nil => simp [counted]
  | cons e es ih => simp only [List.cons_append, counted, ih]; omega

theorem counted_perm (p : Term → Bool) {es fs : Weighted} (perm : es.Perm fs) :
    counted p es = counted p fs := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [counted, ih]
  | swap => simp only [counted]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem counted_none {p : Term → Bool} {es : Weighted} (none : ∀ e ∈ es, p e.1 = Bool.false) :
    counted p es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [counted, none e List.mem_cons_self, ih fun f mem => none f (List.mem_cons_of_mem _ mem)]

/-- All items with their weights. -/
def weighted (w : Nat) : Levels → Weighted
  | [] => []
  | l :: ls => l.map (fun x => (x, w)) ++ weighted (2 * w) ls

theorem weighted_count (p : Term → Bool) (ls : Levels) : ∀ w : Nat,
    counted p (weighted w ls) = count p w ls := by
  induction ls with
  | nil => intro w; rfl
  | cons l ls ih =>
    intro w
    have level : counted p (l.map fun x => (x, w)) = w * l.countP p := by
      induction l with
      | nil => rfl
      | cons x l ih =>
        simp only [List.map_cons, counted, ih, List.countP_cons]
        split <;> simp [Nat.mul_add]; omega
    rw [weighted, counted_append, level, ih, count]

theorem weighted_mem (ls : Levels) : ∀ (w : Nat) (e : Term × Nat), 1 ≤ w → e ∈ weighted w ls →
    1 ≤ e.2 ∧ ∃ l ∈ ls, e.1 ∈ l := by
  induction ls with
  | nil => intro w e _ mem; cases mem
  | cons l ls ih =>
    intro w e some mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
      exact ⟨some, l, List.mem_cons_self, inside⟩
    · obtain ⟨more, k, here, inside⟩ := ih (2 * w) e (by omega) mem
      exact ⟨more, k, List.mem_cons_of_mem _ here, inside⟩

theorem weigh_returns (l : List Term) (w : Nat) (rest : Weighted) :
    «weigh/3» (Term.list l) (.integer w) (Term.list (rest.map pair)) =
      .ok (Term.list ((l.map (fun x => (x, w)) ++ rest).map pair)) := by
  induction l with
  | nil => rw [«weigh/3».eq_def]; rfl
  | cons x l ih =>
    rw [show Term.list (x :: l) = .cons x (Term.list l) from rfl, «weigh/3».eq_def]
    simp only [ih, ok_bind]
    rfl

theorem weighted_returns (ls : Levels) : ∀ w : Nat,
    «weighted/2» (enc ls) (.integer w) = .ok (Term.list ((weighted w ls).map pair)) := by
  induction ls with
  | nil => intro w; rw [«weighted/2».eq_def]; rfl
  | cons l ls ih =>
    intro w
    have twice : (2 : Int) * w = ((2 * w : Nat) : Int) := by omega
    rw [enc_cons, «weighted/2».eq_def]
    simp only [Erlang.erlang.«*/2_integers», twice, ok_bind, ih]
    exact weigh_returns l w _

theorem pair_order {e f : Term × Nat} (le : Term.sortLE (pair e) (pair f) = true) : LE e.1 f.1 := by
  unfold LE Term.sortLE pair at *
  rw [Term.compare_tuple] at le
  simp only [List.size_toArray, List.length_cons, List.length_nil, List.compareLex_cons_cons] at le
  cases order : Term.compare (Term.fuel e.1 f.1) e.1 f.1 with
  | gt => simp [order] at le
  | _ => rfl

theorem in_order_returns {size total low high over under room : Term} {ls : Levels} :
    ∃ es : Weighted, es.Perm (weighted 1 ls) ∧ es.Pairwise (fun e f => LE e.1 f.1) ∧
      «in_order/1» (struct size total low high over under room (enc ls)) =
        .ok (Term.list (es.map pair)) := by
  let back : Term → Term × Nat := fun t =>
    match t with
    | .tuple ⟨[item, .integer n]⟩ => (item, n.toNat)
    | _ => (t, 0)
  have undo : ∀ e, back (pair e) = e := by intro e; simp [back, pair]
  have listed := weighted_returns ls 1
  simp only [Int.cast_ofNat_Int] at listed
  generalize weighted 1 ls = fs at *
  have sorted := Term.sort_perm (fs.map pair)
  have same : Term.sort (fs.map pair) = ((Term.sort (fs.map pair)).map back).map pair := by
    rw [List.map_map]
    refine ((List.map_id _).symm.trans (List.map_congr_left fun t mem => ?_))
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp (sorted.mem_iff.mp mem)
    simp [undo]
  have perm : ((Term.sort (fs.map pair)).map back).Perm fs := by
    have := sorted.map back
    rwa [List.map_map, show back ∘ pair = id from funext undo, List.map_id] at this
  have order := Term.ascending_sort (fs.map pair)
  rw [same] at order
  have sort : Erlang.lists.«sort/1» (Term.list (fs.map pair)) =
      .ok (Term.list (Term.sort (fs.map pair))) := by simp [Erlang.lists.«sort/1»]
  rw [same] at sort
  generalize (Term.sort (fs.map pair)).map back = es at *
  refine ⟨es, perm, ?_, ?_⟩
  · rw [Term.Ascending, List.pairwise_map] at order
    exact order.imp pair_order
  · unfold «in_order/1»
    simp only [Term.getMapKeys]
    simp [listed, sort]

/-- The item at a place: enough are at most as high, and not as many are lower. -/
theorem walk_returns (es : Weighted) : ∀ r : Nat, 1 ≤ r → r ≤ counted (fun _ => true) es →
    es.Pairwise (fun e f => LE e.1 f.1) → ∃ x w, (x, w) ∈ es ∧
      «walk/2» (Term.list (es.map pair)) (.integer r) = .ok x ∧
      r ≤ counted (upTo x) es ∧ counted (below x) es < r := by
  induction es with
  | nil => intro r some enough; simp [counted] at enough; omega
  | cons e es ih =>
    intro r some enough order
    obtain ⟨first, order⟩ := List.pairwise_cons.mp order
    have step : «walk/2» (Term.list ((e :: es).map pair)) (.integer r) =
        Except.guard (Erlang.erlang.«>/2» (.integer r) (.integer e.2)) (fun _ => do
          let left ← Erlang.erlang.«-/2» (.integer r) (.integer e.2)
          «walk/2» (Term.list (es.map pair)) left) (fun _ => pure e.1) := by
      rw [show Term.list ((e :: es).map pair) = .cons (pair e) (Term.list (es.map pair)) from rfl,
        «walk/2».eq_def]
      rfl
    rw [step]
    by_cases more : e.2 < r
    · simp only [counted, ite_true] at enough
      obtain ⟨x, w, mem, returned, high, low⟩ := ih (r - e.2) (by omega) (by omega) order
      have left : (r : Int) - e.2 = ((r - e.2 : Nat) : Int) := by omega
      refine ⟨x, w, List.mem_cons_of_mem _ mem, ?_, ?_, ?_⟩
      · simp [show (e.2 : Int) < r by omega, left, returned]
      · have : upTo x e.1 = true := by simp [upTo, first _ mem]
        simp only [counted, this, ite_true]; omega
      · simp only [counted]; split <;> omega
    · refine ⟨e.1, e.2, List.mem_cons_self, by simp [show ¬ (e.2 : Int) < r by omega], ?_, ?_⟩
      · have : upTo e.1 e.1 = true := by simp [upTo, le_refl]
        simp only [counted, this, ite_true]; omega
      · have here : below e.1 e.1 = Bool.false := by simp [below, le_refl]
        have rest : counted (below e.1) es = 0 := counted_none fun f mem => by
          simp [below, first f mem]
        simp only [counted, here, rest]
        simp; omega

theorem one_returns {share : Term} (number : Number share) :
    Erlang.erlang.«==/2» share (.integer 1) =
      .ok (if num share = 1 then Term.true else Term.false) := by
  have compared := compare_numbers number (.inl ⟨1, rfl⟩)
  simp only [Erlang.erlang.«==/2», Term.equal_eq_decide, compared, Term.Compare.ratCompare,
    compareOfLessAndEq]
  have one : num (.integer 1) = 1 := rfl
  rw [one]
  by_cases same : num share = 1
  · simp [same]
  · by_cases less : num share < 1 <;> simp [same, less]

theorem share_guard {share : Term} (is : Share share) :
    Erlang.erlang.«is_number/1» share = .ok Term.true ∧
      Erlang.erlang.«>=/2» share (.integer 0) = .ok Term.true ∧
      Erlang.erlang.«=</2» share (.integer 1) = .ok Term.true := by
  have zero : num (.integer 0) = 0 := rfl
  have one : num (.integer 1) = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rcases is.number with ⟨n, rfl⟩ | ⟨f, rfl⟩ <;> rfl
  · rw [ge_returns, ite_eq_left ((le_iff (.inl ⟨0, rfl⟩) is.number).mpr (by rw [zero]; exact is.low))]
  · rw [le_returns, ite_eq_left ((le_iff is.number (.inl ⟨1, rfl⟩)).mpr (by rw [one]; exact is.high))]

theorem share_of {share : Term} (number : Erlang.erlang.«is_number/1» share = .ok Term.true)
    (low : Erlang.erlang.«>=/2» share (.integer 0) = .ok Term.true)
    (high : Erlang.erlang.«=</2» share (.integer 1) = .ok Term.true) : Share share := by
  have is : Number share := by
    cases share <;> first
      | exact .inl ⟨_, rfl⟩
      | exact .inr ⟨_, rfl⟩
      | simp [Erlang.erlang.«is_number/1»] at number
  have zero : num (.integer 0) = 0 := rfl
  have one : num (.integer 1) = 1 := rfl
  refine ⟨is, ?_, ?_⟩
  · rw [ge_returns] at low
    have : LE (.integer 0) share := by
      apply Classical.byContradiction; intro no; simp [no] at low
    rw [le_iff (.inl ⟨0, rfl⟩) is, zero] at this; exact this
  · rw [le_returns] at high
    have : LE share (.integer 1) := by
      apply Classical.byContradiction; intro no; simp [no] at high
    rw [le_iff is (.inl ⟨1, rfl⟩), one] at this; exact this

/-- What the quantile at a share is, from its place `m` among all items. -/
inductive Quantile (ls : Levels) (low high : Term) (total : Nat) (share x : Term) : Prop
  | whole (one : num share = 1) (is : x = high)
  | first {m : Int} (part : num share ≠ 1) (up : Ceil share total m) (place : m ≤ 1) (is : x = low)
  | last {m : Int} (part : num share ≠ 1) (up : Ceil share total m) (more : 1 < m)
    (place : (total : Int) ≤ m) (is : x = high)
  | inside {m : Nat} (part : num share ≠ 1) (up : Ceil share total m) (more : 1 < m)
    (less : m < total) (found : ∃ l ∈ ls, x ∈ l) (enough : m ≤ count (upTo x) 1 ls)
    (few : count (below x) 1 ls < m)

theorem quantile_returns {size total over under : Nat} {low high share : Term} {ls : Levels}
    (full : Full size total low high over under ls) (is : Share share) :
    ∃ x, «quantile/2» (sketch size total low high over under ls) share = .ok x ∧
      Quantile ls low high total share x := by
  obtain ⟨number, above, below'⟩ := share_guard is
  have one := one_returns is.number
  have nonzero : ¬ (total : Int) = 0 := by have := full.positive; omega
  obtain ⟨es, perm, order, listed⟩ := in_order_returns (size := .integer size)
    (total := .integer total) (low := low) (high := high) (over := .integer over)
    (under := .integer under) (room := .integer (limit size ls - held ls)) (ls := ls)
  obtain ⟨m, v, times, up⟩ := share_ceil is full.positive full.small
  -- The last clause, which does the work.
  have step : «quantile/2» (sketch size total low high over under ls) share =
      if num share = 1 then .ok high else if m ≤ 1 then .ok low else
        if (total : Int) ≤ m then .ok high else «walk/2» (Term.list (es.map pair)) (.integer m) := by
    have looked : «quantile/2» (sketch size total low high over under ls) share =
        «at/3» (sketch size total low high over under ls) (Term.list (es.map pair)) share := by
      unfold «quantile/2»
      simp only [Term.getMapKeys]
      simp [listed]
    rw [looked]
    unfold «at/3»
    simp only [Term.getMapKeys]
    by_cases whole : num share = 1
    · simp [number, one, whole]
      split
      · rename_i zero; simp at zero; omega
      · rfl
    · by_cases few : m ≤ 1 <;> by_cases all : (total : Int) ≤ m <;>
        simp [number, one, whole, above, below', times, up, few, all] <;> split <;>
        first | rfl | (rename_i zero; simp at zero; omega)
  rw [step]
  by_cases whole : num share = 1
  · exact ⟨high, by simp [whole], .whole whole rfl⟩
  by_cases few : m ≤ 1
  · exact ⟨low, by simp [whole, few], .first whole ⟨v, times, up⟩ few rfl⟩
  by_cases all : (total : Int) ≤ m
  · exact ⟨high, by simp [whole, few, all], .last whole ⟨v, times, up⟩ (by omega) all rfl⟩
  obtain ⟨r, rfl⟩ : ∃ r : Nat, m = r := ⟨m.toNat, by omega⟩
  have every : counted (fun _ => true) es = total := by
    have same : ∀ (ls : Levels) (w : Nat), count (fun _ => true) w ls = weight w ls := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons l ls ih => intro w; simp [count, weight, ih]
    rw [counted_perm _ perm, weighted_count, same, full.weight]
  obtain ⟨x, w, mem, returned, enough, low'⟩ := walk_returns es r (by omega) (by omega) order
  obtain ⟨_, found⟩ := weighted_mem ls 1 (x, w) (by omega) (perm.mem_iff.mp mem)
  rw [counted_perm _ perm, weighted_count] at enough low'
  exact ⟨x, by simp [whole, few, all, returned],
    .inside whole ⟨v, times, up⟩ (by omega) (by omega) found enough low'⟩

/-- A quantile is the lowest, the highest or an item in between. -/
theorem Quantile.between {size total over under : Nat} {low high share x : Term} {ls : Levels}
    (full : Full size total low high over under ls) (is : Quantile ls low high total share x) :
    LE low x ∧ LE x high := by
  have ordered : LE low high := by
    have some : ∃ l ∈ ls, ∃ y, y ∈ l := by
      have : ∀ ls : Levels, Topped ls → ∃ l ∈ ls, ∃ y, y ∈ l := by
        intro ls
        induction ls with
        | nil => intro none; cases none
        | cons l ls ih =>
          intro topped
          cases ls with
          | nil =>
            cases l with
            | nil => exact absurd rfl topped
            | cons y l => exact ⟨_, List.mem_cons_self, y, List.mem_cons_self⟩
          | cons k ls =>
            obtain ⟨m, mem, inside⟩ := ih topped
            exact ⟨m, List.mem_cons_of_mem _ mem, inside⟩
      exact this ls full.topped
    obtain ⟨l, mem, y, inside⟩ := some
    have good := full.within l mem y inside
    exact le_trans good.2.1 good.2.2
  cases is with
  | whole _ is => rw [is]; exact ⟨ordered, le_refl _⟩
  | first _ _ _ is => rw [is]; exact ⟨le_refl _, ordered⟩
  | last _ _ _ _ is => rw [is]; exact ⟨ordered, le_refl _⟩
  | inside _ _ _ _ found =>
    obtain ⟨l, mem, inside⟩ := found
    exact (full.within l mem x inside).2

theorem quantile_mono {size total over under : Nat} {low high p q x y : Term} {ls : Levels}
    (full : Full size total low high over under ls) (isP : Share p) (isQ : Share q)
    (less : num p < num q) (first : Quantile ls low high total p x)
    (second : Quantile ls low high total q y) : LE x y := by
  have highQ := isQ.high
  have notWhole : num p ≠ 1 := by grind
  have lowY := (second.between full).1
  have highX := (first.between full).2
  have mono : ∀ {m n : Int}, num q ≠ 1 → Ceil p total m → Ceil q total n → 1 < m → m ≤ n := by
    intro m n part up up' more
    rcases share_mono isP isQ less part full.positive full.small up up' with le | none
    · exact le
    · omega
  cases first with
  | whole one => exact absurd one notWhole
  | first _ _ _ is => rw [is]; exact lowY
  | last _ up more place is =>
    cases second with
    | whole _ is' => rw [is, is']; exact le_refl _
    | first part up' place' => have := mono part up up' more; omega
    | last _ _ _ _ is' => rw [is, is']; exact le_refl _
    | inside part up' _ less' => have := mono part up up' more; omega
  | inside _ up more _ _ _ few =>
    cases second with
    | whole _ is' => rw [is']; exact highX
    | first part up' place' => have := mono part up up' (by omega); omega
    | last _ _ _ _ is' => rw [is']; exact highX
    | inside part up' _ _ _ enough' _ =>
      have := mono part up up' (by omega)
      apply Classical.byContradiction
      intro above
      -- Everything that is at most as high as `y` is then below `x`.
      have part := count_mono (p := upTo y) (q := KLLProof.below x) (fun z here => by
        simp only [upTo, KLLProof.below, decide_eq_true_eq] at *
        exact fun over => above (le_trans over here)) ls 1
      omega

end KLLProof
