module

public import IBLTLemmas

@[expose] public section

namespace IBLTProof
open Lynx EntriesProof Elixir.Probably.IBLT

/-! Finding items: every answer accounts for all that is in a table. -/

/-- Items that were found, with how many of each. -/
abbrev Found := List (Term × Int)

def pair (f : Term × Int) : Term := .tuple #[f.1, .integer f.2]

/-- What found items add to a table. -/
noncomputable def accounted (width : Nat) : Found → Content
  | [] => none
  | f :: fs => ((only width f.1).times f.2).add (accounted width fs)

theorem accounted_perm (width : Nat) {fs gs : Found} (perm : fs.Perm gs) (p : Nat) :
    accounted width fs p = accounted width gs p := by
  induction perm with
  | nil => rfl
  | cons f _ ih => show (((only width f.1).times f.2) p).add _ = Cell.add _ _; rw [ih]
  | swap f g fs =>
    show (((only width g.1).times g.2) p).add ((((only width f.1).times f.2) p).add _) =
      (((only width f.1).times f.2) p).add ((((only width g.1).times g.2) p).add _)
    rw [← add_assoc, ← add_assoc, add_comm (((only width g.1).times g.2) p)]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem member_returns (ps : List Nat) (p : Nat) :
    Erlang.lists.«member/2» (.integer p) (numbers ps) =
      .ok (if p ∈ ps then Term.true else Term.false) := by
  unfold numbers
  rw [Erlang.lists.«member/2_list»]
  have same : (∃ x ∈ ps.map (fun p => Term.integer (p : Nat)),
      Term.compareExact (Term.fuel x (.integer p)) x (.integer p) = .eq) ↔ p ∈ ps := by
    constructor
    · rintro ⟨x, mem, equal⟩
      obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
      have := integer_same.mp equal
      injection this with this
      obtain rfl : q = p := by omega
      exact inside
    · intro mem
      exact ⟨_, List.mem_map.mpr ⟨p, mem, rfl⟩, Term.compareExact_self _⟩
  by_cases here : p ∈ ps
  · rw [ite_eq_left here, ite_eq_left (same.mpr here)]
  · rw [ite_eq_right here, ite_eq_right fun found => here (same.mp found)]

/-- What is taken out of a cell that has an item, when it is the only one. -/
def Single (width : Nat) (result : Except Exception Term) : Prop :=
  result = .ok (.atom "error") ∨ ∃ (x : Term) (n : Int), Item x ∧
    result = .ok (.tuple #[x, .integer n, term ((unit x).times (-n)), numbers (placesOf width x)])

theorem fits_returns {width : Nat} (some : 1 ≤ width) {x : Term} (is : Item x) (n k : Int)
    (p : Nat) :
    «fits/5» x (.integer n) (.integer k) (.integer p) (.integer width) =
      if wrap half (n * (hashOf x % 2 ^ 32 : Nat)) = k ∧ p ∈ placesOf width x then
        .ok (.tuple #[x, .integer n, term ((unit x).times (-n)), numbers (placesOf width x)])
      else .ok (.atom "error") := by
  obtain ⟨placed, _⟩ := places_are some x
  have wrapped := wrap_returns (show 0 < half by decide) (n * (hashOf x % 2 ^ 32 : Nat))
  have minus : Erlang.erlang.«-/1» (.integer n) = .ok (.integer (-n)) := rfl
  have cell : term ((unit x).times (-n)) = .tuple #[.integer (-n),
      .integer (-n * (hashOf x % 2 ^ 32 : Nat)), .integer (-n * num x)] := by
    simp [term, Cell.times, unit]
  rw [cell]
  unfold «fits/5»
  simp only [hash_is, ok_bind, placed, check_is, Erlang.erlang.«*/2_integers»]
  simp only [half] at wrapped ⊢
  rw [wrapped]
  simp only [ok_bind, member_returns, minus, number_returns is, Erlang.erlang.«*/2_integers»]
  generalize wrap 36028797018963968 (n * (hashOf x % 2 ^ 32 : Nat)) = w
  by_cases same : w = k <;> by_cases here : p ∈ placesOf width x <;>
    simp [-Int.natCast_emod, same, here]

theorem single_returns {width : Nat} {es : List (Term × Term)} {content : Content}
    (good : Good width es content) (p : Nat) :
    Single width («single/3» (.map es) (.integer p) (.integer width)) := by
  have look := good.holds.look p
  have keys : Term.getMapKeys [.integer p] (.map es) =
      (Term.mapLookup es (.integer p)).toList := Term.getMapKeys_single _ _
  unfold «single/3»
  by_cases nothing : (content p).wrapped = zero
  · rw [ite_eq_left nothing] at look
    simp only [keys, look, Option.toList]
    exact .inl rfl
  rw [ite_eq_right nothing] at look
  simp only [keys, look, Option.toList]
  generalize (content p).wrapped = c
  by_cases some : c.count = 0
  · exact .inl (by simp [some])
  have rest : Erlang.erlang.«rem/2» (.integer c.sum) (.integer c.count) =
      .ok (.integer (c.sum.tmod c.count)) := by simp [Erlang.erlang.«rem/2», some]
  have quotient : Erlang.erlang.«div/2» (.integer c.sum) (.integer c.count) =
      .ok (.integer (c.sum.tdiv c.count)) := by simp [Erlang.erlang.«div/2», some]
  by_cases divides : c.sum.tmod c.count = 0
  case neg => exact .inl (by simp [some, rest, divides])
  rcases item_safe (c.sum.tdiv c.count) with failed | ⟨x, is, found⟩
  · exact .inl (by simp [some, rest, divides, quotient, failed])
  · have fits := fits_returns good.some is c.count c.check p
    by_cases fine : wrap half (c.count * (hashOf x % 2 ^ 32 : Nat)) = c.check ∧ p ∈ placesOf width x
    · rw [ite_eq_left fine] at fits
      exact .inr ⟨x, c.count, is, by simp [some, rest, divides, quotient, found, fits]⟩
    · rw [ite_eq_right fine] at fits
      exact .inl (by simp [some, rest, divides, quotient, found, fits])

/-- What looking for items may return: none, or ones that account for everything. -/
def Answer (width : Nat) (content : Content) (result : Except Exception Term) : Prop :=
  result = .ok (.tuple #[.atom "error", .atom "too_many"]) ∨ ∃ fs : Found,
    (∀ f ∈ fs, Item f.1) ∧ Like content (accounted width fs) ∧
      result = .ok (.tuple #[.atom "ok", Term.list (fs.map pair)])

/-- Sorting keeps all that was found. -/
theorem sorted_found (fs : Found) : ∃ gs : Found, gs.Perm fs ∧
    Erlang.lists.«sort/1» (Term.list (fs.map pair)) = .ok (Term.list (gs.map pair)) := by
  let back : Term → Term × Int := fun t =>
    match t with
    | .tuple ⟨[item, .integer n]⟩ => (item, n)
    | _ => (t, 0)
  have undo : ∀ f, back (pair f) = f := by intro f; simp [back, pair]
  have sorted := Term.sort_perm (fs.map pair)
  have same : Term.sort (fs.map pair) = ((Term.sort (fs.map pair)).map back).map pair := by
    rw [List.map_map]
    refine ((List.map_id _).symm.trans (List.map_congr_left fun t mem => ?_))
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp (sorted.mem_iff.mp mem)
    simp [undo]
  have perm : ((Term.sort (fs.map pair)).map back).Perm fs := by
    have := sorted.map back
    rwa [List.map_map, show back ∘ pair = id from funext undo, List.map_id] at this
  refine ⟨_, perm, ?_⟩
  rw [← same]; simp [Erlang.lists.«sort/1»]

theorem cancel (c d : Cell) (n : Int) : ((c.add (d.times (-n))).add (d.times n)) = c := by
  simp only [Cell.add, Cell.times, Int.neg_mul, Int.neg_add_cancel_right]

theorem numbers_append (ps qs : List Nat) :
    Erlang.erlang.«++/2» (numbers ps) (numbers qs) = .ok (numbers (ps ++ qs)) := by
  simp [numbers]

/-- When there are no more places to look at, everything must be found. -/
theorem peel_done {width : Nat} {whole content : Content} {es : List (Term × Term)} (left : Nat)
    (found : Found) (good : Good width es content) (all : ∀ f ∈ found, Item f.1)
    (account : Like whole (content.add (accounted width found))) :
    Answer width whole («peel/5» .nil (.map es) (.integer width) (.integer left)
      (Term.list (found.map pair))) := by
  have size := map_size_raw good.holds.distinct
  obtain ⟨gs, perm, sorted⟩ := sorted_found found
  rw [«peel/5».eq_def]
  by_cases empty : es = []
  · refine .inr ⟨gs, fun f mem => all f (perm.mem_iff.mp mem), ?_, ?_⟩
    · refine account.trans (Like.trans (.add (good.holds.something empty) (.refl _))
        (.of_eq fun p => ?_))
      show zero.add (accounted width found p) = _
      rw [zero_add, accounted_perm width perm]
    · subst empty
      simp [size, sorted]
  · exact .inl (by simp [size, empty])

theorem peel_returns {width : Nat} {whole : Content} (left : Nat) : ∀ (ps : List Nat)
    {es : List (Term × Term)} {content : Content} (found : Found), Good width es content →
    (∀ f ∈ found, Item f.1) → Like whole (content.add (accounted width found)) →
      Answer width whole («peel/5» (numbers ps) (.map es) (.integer width) (.integer left)
        (Term.list (found.map pair))) := by
  induction left with
  | zero =>
    intro ps
    induction ps with
    | nil => exact fun found good all account => peel_done 0 found good all account
    | cons p ps inner =>
      intro es content found good all account
      have rest := inner found good all account
      rw [show numbers (p :: ps) = .cons (.integer p) (numbers ps) from rfl, «peel/5».eq_def]
      rcases single_returns good p with failed | ⟨x, n, is, single⟩
      · simp only [failed, ok_bind]; exact rest
      · simp only [single, ok_bind]
        simpa using rest
  | succ left outer =>
    intro ps
    induction ps with
    | nil => exact fun found good all account => peel_done _ found good all account
    | cons p ps inner =>
      intro es content found good all account
      have rest := inner found good all account
      rw [show numbers (p :: ps) = .cons (.integer p) (numbers ps) from rfl, «peel/5».eq_def]
      rcases single_returns good p with failed | ⟨x, n, is, single⟩
      · simp only [failed, ok_bind]; exact rest
      · obtain ⟨_, _, _, inside⟩ := places_are good.some x
        obtain ⟨es', put, holds⟩ := put_returns ((unit x).times (-n)) (placesOf width x)
          good.holds inside
        have less : ((left + 1 : Nat) : Int) - 1 = left := by omega
        have more : (0 : Int) < (left + 1 : Nat) := by omega
        simp only [single, ok_bind, Erlang.erlang.«>/2_integers», more, ite_true, Except.guard_ok,
          Term.true, numbers_append, put, Erlang.erlang.«-/2_integers», less]
        refine outer (placesOf width x ++ ps) ((x, n) :: found) ⟨good.some, good.most, holds⟩ ?_ ?_
        · intro f mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact is
          · exact all f mem
        · refine account.trans (.of_eq fun q => ?_)
          show (content q).add (accounted width found q) =
            ((content q).add (spread (placesOf width x) ((unit x).times (-n)) q)).add
              ((((only width x).times n) q).add (accounted width found q))
          rw [spread_times, ← add_assoc]
          show _ = ((((content q).add ((only width x q).times (-n))).add
            ((only width x q).times n)).add _)
          rw [cancel]

theorem places_listed {size : Nat} {es : List (Term × Term)} {content : Content}
    (holds : Holds size es content) : ∃ ps : List Nat,
      Erlang.maps.«keys/1» (.map es) = .ok (numbers ps) ∧
        ∀ p : Nat, p ∈ ps ↔ (content p).wrapped ≠ zero := by
  have perm := enumerate_raw holds.distinct
  let back : Term × Term → Nat := fun e => match e.1 with | .integer n => n.toNat | _ => 0
  have typed : ∀ e ∈ Term.mapEntries es, e.1 = .integer (back e : Nat) := by
    intro e mem
    obtain ⟨p, c, rfl, _⟩ := holds.typed e (perm.mem_iff.mp mem)
    simp [back]
  refine ⟨(Term.mapEntries es).map back, ?_, fun p => ?_⟩
  · simp only [Erlang.maps.«keys/1», numbers, List.map_map]
    congr 2
    exact List.map_congr_left typed
  · have look := holds.look p
    rw [← Term.mapLookup_mapEntries, lookup_raw] at look
    constructor
    · intro mem nothing
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
      have found := mem_find (holds.distinct.perm perm) inside
      rw [typed e inside, look, ite_eq_left nothing] at found
      cases found
    · intro some
      rw [ite_eq_right some] at look
      obtain ⟨e, inside, same, _⟩ := find_mem look
      refine List.mem_map.mpr ⟨e, inside, ?_⟩
      obtain ⟨q, c, rfl, _⟩ := holds.typed e (perm.mem_iff.mp inside)
      have := integer_same.mp same
      injection this with this
      simp [back]; omega

theorem entries_step {width : Nat} {es : List (Term × Term)} {content : Content}
    (good : Good width es content) : ∃ ps : List Nat,
      (∀ p : Nat, p ∈ ps ↔ (content p).wrapped ≠ zero) ∧
        «entries/1» (table width es) =
          «peel/5» (numbers ps) (.map es) (.integer width) (.integer es.length) .nil := by
  obtain ⟨ps, listed, here⟩ := places_listed good.holds
  have size := map_size_raw good.holds.distinct
  have some : (1 : Int) ≤ width := by have := good.some; omega
  have most : (width : Int) ≤ 375016 := by have := good.most; omega
  refine ⟨ps, here, ?_⟩
  unfold «entries/1»
  simp only [Term.getMapKeys]
  simp [some, most, listed, size]

theorem entries_returns {width : Nat} {es : List (Term × Term)} {content : Content}
    (good : Good width es content) : Answer width content («entries/1» (table width es)) := by
  obtain ⟨ps, _, step⟩ := entries_step good
  rw [step]
  exact peel_returns es.length ps [] good (by simp) (.of_eq fun p => (add_zero _).symm)

/-! One item is always found. -/

theorem num_small {x : Term} (is : Item x) : 0 ≤ num x ∧ num x < halfSum := by
  have large : (2 : Nat) * 256 ^ 255 < 2 ^ 2111 := by decide +kernel
  have large' : ((2 * 256 ^ 255 : Nat) : Int) < halfSum := Int.ofNat_lt.mpr large
  rcases is with ⟨n, rfl, low, high⟩ | ⟨bytes, rfl, short⟩
  · have : (55340232221128654848 : Nat) ≤ 2 * 256 ^ 255 := by decide +kernel
    have := Int.ofNat_le.mpr this
    simp only [num]
    generalize ((2 * 256 ^ 255 : Nat) : Int) = big at *
    omega
  · have under := (marked_bounds bytes).2
    have := Nat.pow_le_pow_right (n := 256) (by decide) short
    have small : Term.Bitstring.decodeInteger (marked bytes) false < 2 * 256 ^ 255 := by omega
    have := Int.ofNat_lt.mpr small
    rw [num_bytes]
    generalize ((2 * 256 ^ 255 : Nat) : Int) = big at *
    omega

/-- With one item or one less than none, a cell holds exactly that. -/
theorem unit_small {x : Term} (is : Item x) {n : Int} (one : n = 1 ∨ n = -1) :
    ((unit x).times n).wrapped = (unit x).times n := by
  have ⟨low, high⟩ := num_small is
  have check : hashOf x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have positive := halfSum_pos
  apply small_wrapped
  rcases one with rfl | rfl <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Cell.times, unit, half] <;> omega

theorem single_found {width : Nat} {es : List (Term × Term)} {content : Content}
    (good : Good width es content) {x : Term} (is : Item x) {n : Int} (one : n = 1 ∨ n = -1)
    (like : Like content ((only width x).times n)) {p : Nat} (here : p ∈ placesOf width x) :
    «single/3» (.map es) (.integer p) (.integer width) =
      .ok (.tuple #[x, .integer n, term ((unit x).times (-n)), numbers (placesOf width x)]) := by
  obtain ⟨_, apart, _, _⟩ := places_are good.some x
  have value : (content p).wrapped = (unit x).times n := by
    rw [like p]
    show ((spread (placesOf width x) (unit x) p).times n).wrapped = _
    rw [spread_at _ apart, ite_eq_left here, unit_small is one]
  have some : (unit x).times n ≠ zero := by
    intro nothing
    have := congrArg Cell.count nothing
    simp [Cell.times, unit, zero] at this
    omega
  have look := good.holds.look p
  rw [value, ite_eq_right some] at look
  have keys : Term.getMapKeys [.integer p] (.map es) =
      (Term.mapLookup es (.integer p)).toList := Term.getMapKeys_single _ _
  have fits := fits_returns good.some is n (n * (hashOf x % 2 ^ 32 : Nat)) p
  have wrapped : wrap half (n * (hashOf x % 2 ^ 32 : Nat)) = n * (hashOf x % 2 ^ 32 : Nat) := by
    have := congrArg Cell.check (unit_small is one)
    simpa only [Cell.wrapped, Cell.times, unit] using this
  rw [ite_eq_left ⟨wrapped, here⟩] at fits
  have nonzero : n ≠ 0 := by omega
  have rest : Erlang.erlang.«rem/2» (.integer (n * num x)) (.integer n) = .ok (.integer 0) := by
    simp [Erlang.erlang.«rem/2», nonzero]
  have quotient : Erlang.erlang.«div/2» (.integer (n * num x)) (.integer n) =
      .ok (.integer (num x)) := by
    simp [Erlang.erlang.«div/2», nonzero]
  have cell : term ((unit x).times n) =
      .tuple #[.integer n, .integer (n * (hashOf x % 2 ^ 32 : Nat)), .integer (n * num x)] := by
    simp [term, Cell.times, unit]
  unfold «single/3»
  simp only [keys, look, cell, Option.toList]
  simp [-Int.natCast_emod, nonzero, rest, quotient, item_number is, fits]

/-- Nothing is found in a table without anything in it. -/
theorem peel_empty (width : Nat) (ps : List Nat) (left : Nat)
    (found : List Term) : «peel/5» (numbers ps) (.map []) (.integer width) (.integer left)
      (Term.list found) = «peel/5» .nil (.map []) (.integer width) (.integer left)
        (Term.list found) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have keys : Term.getMapKeys [.integer p] (.map []) = [] := by
      rw [Term.getMapKeys_single]; rfl
    have single : «single/3» (.map []) (.integer p) (.integer width) = .ok (.atom "error") := by
      unfold «single/3»; simp [keys]
    rw [show numbers (p :: ps) = .cons (.integer p) (numbers ps) from rfl, «peel/5».eq_def]
    simp only [single, ok_bind]
    exact ih

theorem one_found {width : Nat} {es : List (Term × Term)} {content : Content}
    (good : Good width es content) {x : Term} (is : Item x) {n : Int} (one : n = 1 ∨ n = -1)
    (like : Like content ((only width x).times n)) : «entries/1» (table width es) =
      .ok (.tuple #[.atom "ok", Term.list [pair (x, n)]]) := by
  obtain ⟨ps, here, step⟩ := entries_step good
  obtain ⟨_, apart, filled, inside⟩ := places_are good.some x
  have value : ∀ p, (content p).wrapped =
      if p ∈ placesOf width x then (unit x).times n else zero := by
    intro p
    rw [like p]
    show ((spread (placesOf width x) (unit x) p).times n).wrapped = _
    rw [spread_at _ apart]
    split
    · exact unit_small is one
    · rw [times_zero, wrapped_zero]
  have same : ∀ p, p ∈ ps → p ∈ placesOf width x := by
    intro p mem
    have some := (here p).mp mem
    rw [value] at some
    apply Classical.byContradiction
    intro no; simp [no] at some
  have some : (unit x).times n ≠ zero := by
    intro nothing
    have := congrArg Cell.count nothing
    simp [Cell.times, unit, zero] at this
    omega
  obtain ⟨q, rest, split⟩ := List.exists_cons_of_ne_nil filled
  have first : q ∈ ps := by
    rw [here, value, ite_eq_left (by rw [split]; exact List.mem_cons_self)]; exact some
  cases ps with
  | nil => cases first
  | cons p ps =>
    have single := single_found good is one like (same p List.mem_cons_self)
    obtain ⟨es', put, holds⟩ := put_returns ((unit x).times (-n)) (placesOf width x) good.holds inside
    have nothing : Like (content.add (spread (placesOf width x) ((unit x).times (-n)))) none := by
      refine Like.trans (.add like (.of_eq (spread_times _ _ _))) (.of_eq fun r => ?_)
      show ((only width x r).times n).add ((only width x r).times (-n)) = zero
      simp only [Cell.add, Cell.times, zero, Int.neg_mul, Int.add_right_neg]
    obtain rfl := holds.nothing nothing
    have filled : es ≠ [] := by
      rintro rfl
      have := good.holds.something rfl p
      rw [value, ite_eq_left (same p List.mem_cons_self), show none p = zero from rfl,
        wrapped_zero] at this
      exact some this
    have more : (0 : Int) < es.length := by have := List.length_pos_iff.mpr filled; omega
    have less : (es.length : Int) - 1 = ((es.length - 1 : Nat) : Int) := by
      have := List.length_pos_iff.mpr filled; omega
    rw [step, show numbers (p :: ps) = .cons (.integer p) (numbers ps) from rfl, «peel/5».eq_def]
    simp only [single, ok_bind, Erlang.erlang.«>/2_integers», more, ite_true, Except.guard_ok,
      Term.true, numbers_append, put, Erlang.erlang.«-/2_integers», less]
    have last := peel_empty width (placesOf width x ++ ps) (es.length - 1) [pair (x, n)]
    have last' : «peel/5» (numbers (placesOf width x ++ ps)) (.map []) (.integer width)
        (.integer (es.length - 1 : Nat)) (.cons (.tuple #[x, .integer n]) .nil) = _ := last
    rw [last', «peel/5».eq_def]
    have sorted : Erlang.lists.«sort/1» (Term.list [pair (x, n)]) =
        .ok (Term.list [pair (x, n)]) := by
      obtain ⟨gs, perm, sorted⟩ := sorted_found [(x, n)]
      rw [List.perm_singleton.mp perm] at sorted
      exact sorted
    simp [Erlang.erlang.«map_size/1», sorted]

/-! Differences. -/

/-- Items that the first table has more of, and those that the second has. -/
def moreOf (fs : Found) : List Term := (fs.filter fun f => decide (0 < f.2)).map Prod.fst
def lessOf (fs : Found) : List Term := (fs.filter fun f => decide (f.2 < 0)).map Prod.fst

theorem more_returns (fs : Found) :
    «more/1» (Term.list (fs.map pair)) = .ok (Term.list (moreOf fs)) := by
  induction fs with
  | nil => rw [«more/1».eq_def]; rfl
  | cons f fs ih =>
    rw [List.map_cons, show ∀ ts : List Term, Term.list (pair f :: ts) =
      .cons (.tuple #[f.1, .integer f.2]) (Term.list ts) from fun _ => rfl, «more/1».eq_def]
    by_cases some : 0 < f.2 <;> simp [some, ih, moreOf]

theorem less_returns (fs : Found) :
    «less/1» (Term.list (fs.map pair)) = .ok (Term.list (lessOf fs)) := by
  induction fs with
  | nil => rw [«less/1».eq_def]; rfl
  | cons f fs ih =>
    rw [List.map_cons, show ∀ ts : List Term, Term.list (pair f :: ts) =
      .cons (.tuple #[f.1, .integer f.2]) (Term.list ts) from fun _ => rfl, «less/1».eq_def]
    by_cases some : f.2 < 0 <;> simp [some, ih, lessOf]

theorem difference_returns {width : Nat} {es fs gs : List (Term × Term)} {found : Found}
    (subtracted : «subtract/2» (table width es) (table width fs) = .ok (table width gs))
    (entries : «entries/1» (table width gs) =
      .ok (.tuple #[.atom "ok", Term.list (found.map pair)])) :
    «difference/2» (table width es) (table width fs) = .ok (.tuple #[.atom "ok",
      .tuple #[Term.list (moreOf found), Term.list (lessOf found)]]) := by
  have more := more_returns found
  have less := less_returns found
  unfold «difference/2»
  simp only [Term.getMapKeys]
  simp [subtracted, entries, more, less]

/-- A table without anything in it has no items. -/
theorem none_found {width : Nat} {es : List (Term × Term)} {content : Content}
    (good : Good width es content) (like : Like content none) :
    «entries/1» (table width es) = .ok (.tuple #[.atom "ok", Term.list (([] : Found).map pair)]) := by
  obtain ⟨ps, _, step⟩ := entries_step good
  obtain rfl := good.holds.nothing like
  have last := peel_empty width ps 0 []
  have last' : «peel/5» (numbers ps) (.map []) (.integer width) (.integer (0 : Nat)) .nil = _ := last
  obtain ⟨gs, perm, sorted⟩ := sorted_found []
  rw [List.perm_nil.mp perm] at sorted
  have sorted' : Erlang.lists.«sort/1» (Term.list []) = .ok (Term.list []) := sorted
  rw [step, List.length_nil, last', «peel/5».eq_def]
  simp [Erlang.erlang.«map_size/1», sorted']

end IBLTProof
