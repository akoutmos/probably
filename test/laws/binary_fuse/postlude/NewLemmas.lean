module

public import BuildLemmas
public import SortLemmas

@[expose] public section

namespace FuseProof
open Lynx BytesProof Elixir.Probably.BinaryFuse

/-! What `new/2` returns. -/

/-- The hashes that did not end up in the table. -/
noncomputable def left (bits seed wide segments : Nat) (table : List UInt8) (hs : List Nat) :
    List Nat := hs.filter fun h => !found bits seed wide segments table h

/-- One seed: this is the filter if nothing is left or it was the last one. -/
theorem attempt_step {bits wide segments : Nat} (either : bits = 8 ∨ bits = 16)
    (size : Shape wide segments) {hs : List Nat} (up : Up hs) (small : ∀ h ∈ hs, h < 2 ^ 58)
    (count seed : Nat) (early : seed < 32) : ∃ table : List UInt8,
      Good bits seed wide segments table (left bits seed wide segments table hs) ∧
        «attempt/6» (numbers hs) (.integer count) (.integer bits) (.integer wide)
          (.integer segments) (.integer seed) =
            if left bits seed wide segments table hs = [] ∨ seed = 31 then
              .ok (filter bits seed wide segments table (left bits seed wide segments table hs))
            else «attempt/6» (numbers hs) (.integer count) (.integer bits) (.integer wide)
              (.integer segments) (.integer (seed + 1 : Nat)) := by
  obtain ⟨_, counting, ⟨entries, rfl, all⟩⟩ :=
    count_in_returns seed wide segments hs (Holds.empty Counted)
  obtain ⟨places, alone⟩ := alone_returns (pairs := Term.mapEntries entries)
    fun e mem => all e (Term.mem_of_mem_mapEntries mem)
  obtain ⟨_, peeled, ⟨order, rfl⟩⟩ := peel_returns (order := .nil) seed wide segments
    (4 * count + places.length) count places (Nat.le_refl _) ⟨entries, rfl, all⟩ ⟨[], rfl⟩
  obtain ⟨values, assigned, whole⟩ := assign_returns either seed wide segments order
    (Holds.empty Whole)
  obtain ⟨table, length, filled⟩ := fill_returns either whole (FuseProof.cells wide segments) 0 []
  have length' : 8 * table.length = bits * FuseProof.cells wide segments := by simpa using length
  have looked := missing_returns (seed := seed) either size length' hs
  refine ⟨table, ⟨either, early, size, length', up.filter _,
    fun h mem => small h (List.mem_filter.mp mem).1⟩, ?_⟩
  have listed : Erlang.maps.«to_list/1» (.map entries) =
    .ok (Term.list ((Term.mapEntries entries).map fun e => .tuple #[e.1, e.2])) := rfl
  have two := add_nat segments 2
  have next := add_nat seed 1
  have shift := bsl_returns (segments + 2) wide
  simp only [Int.cast_ofNat_Int] at two next
  have nothing : Erlang.erlang.«=:=/2» (numbers (left bits seed wide segments table hs)) .nil =
      .ok (if left bits seed wide segments table hs = [] then Term.true else Term.false) := by
    cases left bits seed wide segments table hs <;> simp [numbers, Erlang.erlang.«=:=/2»]
  rw [«attempt/6».eq_def]
  simp only [pure_bind, counting, listed, alone, peeled, assigned, two, shift, ok_bind]
  rw [show (segments + 2) * 2 ^ wide = FuseProof.cells wide segments from rfl]
  have filled' : «fill/5» values (.integer 0) (.integer (FuseProof.cells wide segments : Nat))
    (.integer bits) (.bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)) = .ok (bin table) := filled
  simp only [filled', ok_bind, looked, next]
  rw [show (hs.filter fun h => !found bits seed wide segments table h) =
    left bits seed wide segments table hs from rfl]
  simp only [nothing]
  by_cases none : left bits seed wide segments table hs = []
  · simp [none, pure, Except.pure]
  · by_cases last : seed = 31
    · subst last; simp [none, pure, Except.pure]
    · have last' : ¬ (seed : Int) = 31 := by omega
      simp [none, last, last']

/-- One seed after the other, up to the last one. -/
theorem attempt_returns {bits wide segments : Nat} (either : bits = 8 ∨ bits = 16)
    (size : Shape wide segments) {hs : List Nat} (up : Up hs) (small : ∀ h ∈ hs, h < 2 ^ 58)
    (count : Nat) : ∀ (more seed : Nat), seed + more = 31 →
      ∃ (final : Nat) (table : List UInt8),
        Good bits final wide segments table (left bits final wide segments table hs) ∧
          «attempt/6» (numbers hs) (.integer count) (.integer bits) (.integer wide)
            (.integer segments) (.integer seed) =
              .ok (filter bits final wide segments table (left bits final wide segments table hs)) := by
  intro more
  induction more with
  | zero =>
    intro seed sum
    obtain ⟨table, good, step⟩ := attempt_step either size up small count seed (by omega)
    exact ⟨seed, table, good, by rw [step, ite_eq_left (.inr (by omega))]⟩
  | succ more ih =>
    intro seed sum
    obtain ⟨table, good, step⟩ := attempt_step either size up small count seed (by omega)
    by_cases done : left bits seed wide segments table hs = [] ∨ seed = 31
    · exact ⟨seed, table, good, by rw [step, ite_eq_left done]⟩
    · obtain ⟨final, table, good, rest⟩ := ih (seed + 1) (by omega)
      exact ⟨final, table, good, by rw [step, ite_eq_right done, rest]⟩

/-! The sizes, from a table that ends with one for any number of items. -/

abbrev row (r : Nat × Nat × Nat) : Term := .tuple #[.integer r.1, .integer r.2.1, .integer r.2.2]

theorem sizes_returns (count : Nat) (rows : List (Nat × Nat × Nat))
    (all : ∀ r ∈ rows, 2 ≤ r.2.1 ∧ r.2.1 ≤ 16) (last : ∃ r ∈ rows, r.1 = 0) :
    ∃ wide per : Nat, «sizes/2» (Term.list (rows.map row)) (.integer count) =
      .ok (.tuple #[.integer wide, .integer per]) ∧ 2 ≤ wide ∧ wide ≤ 16 := by
  induction rows with
  | nil => obtain ⟨_, mem, _⟩ := last; cases mem
  | cons r rows ih =>
    obtain ⟨items, wide, per⟩ := r
    rw [List.map_cons, Term.list, «sizes/2».eq_def]
    by_cases enough : items ≤ count
    · have enough' : (items : Int) ≤ count := by omega
      exact ⟨wide, per, by simp [enough', pure, Except.pure], all _ List.mem_cons_self⟩
    · have enough' : ¬ (items : Int) ≤ count := by omega
      obtain ⟨wide', per', rest, range⟩ := ih (fun r mem => all r (List.mem_cons_of_mem _ mem)) (by
        obtain ⟨r, mem, zero⟩ := last
        rcases List.mem_cons.mp mem with rfl | mem
        · simp only at zero; omega
        · exact ⟨r, mem, zero⟩)
      exact ⟨wide', per', by simp [enough', rest], range⟩

theorem spare_returns (wide : Nat) :
    ∃ s : Nat, «spare/1» (.integer wide) = .ok (.integer s) := by
  by_cases large : 9 ≤ wide
  · refine ⟨2 ^ wide, ?_⟩
    have large' : (9 : Int) ≤ wide := by omega
    have shift : Erlang.erlang.«bsl/2» (.integer 1) (.integer wide) = .ok (.integer (2 ^ wide)) := by
      have := bsl_returns 1 wide
      simpa using this
    rw [«spare/1».eq_def]
    simp [large', shift]
  · refine ⟨1, ?_⟩
    have small' : ¬ (9 : Int) ≤ wide := by omega
    rw [«spare/1».eq_def]
    simp [small']

theorem build_returns {bits : Nat} (either : bits = 8 ∨ bits = 16) {hs : List Nat} (up : Up hs)
    (small : ∀ h ∈ hs, h < 2 ^ 58) : ∃ (seed wide segments : Nat) (table : List UInt8),
      Good bits seed wide segments table (left bits seed wide segments table hs) ∧
        «build/2» (numbers hs) (.integer bits) =
          .ok (filter bits seed wide segments table (left bits seed wide segments table hs)) := by
  have length : Erlang.erlang.«length/1» (numbers hs) = .ok (.integer hs.length) := by
    simp [numbers]
  obtain ⟨wide, per, sized, low, high⟩ := sizes_returns hs.length
    [(15261887, 16, 1125), (4583150, 15, 1125), (1376322, 14, 1125), (413310, 13, 1143),
      (124118, 12, 1170), (37273, 11, 1204), (11193, 10, 1246), (3362, 9, 1301), (1010, 8, 1375),
      (304, 7, 1479), (92, 6, 1636), (28, 5, 1891), (9, 4, 2316), (3, 3, 3022), (0, 2, 5858)]
    (by simp) (by simp)
  obtain ⟨s, spared⟩ := spare_returns wide
  generalize cut : min (max ((((hs.length * per / 1000 + s) / 2 ^ wide : Nat) : Int) - 1) 1) 65536 = g
  obtain ⟨segments, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ g by omega)
  obtain ⟨seed, table, good, returned⟩ := attempt_returns either
    (⟨low, high, by omega, by omega⟩ : Shape wide segments) up small hs.length 31 0 rfl
  refine ⟨seed, wide, segments, table, good, ?_⟩
  have product := mul_nat hs.length per
  have part : Erlang.erlang.«div/2» (.integer (hs.length * per : Nat)) (.integer 1000) =
      .ok (.integer (hs.length * per / 1000 : Nat)) := by
    rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by omega)]; simp
  have next := add_nat (hs.length * per / 1000) s
  unfold «build/2»
  simp only [length, ok_bind]
  refine Eq.trans (congrArg (fun size => size >>= _) sized) ?_
  simp only [ok_bind, product, part, spared, next, bsr_nat, Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«max/2_integers», Erlang.erlang.«min/2_integers», cut]
  exact returned

/-! The hashes of a list, from low to high and without the same one twice. -/

/-- The hash of an item, which exists. -/
noncomputable def hashOf (x : Term) : Nat := Classical.choose (ItemsProof.hash_returns x)

theorem hash_is (x : Term) : Elixir.Probably.Hash.«hash/1» x = .ok (.integer (hashOf x)) :=
  (Classical.choose_spec (ItemsProof.hash_returns x)).1
theorem hash_small (x : Term) : hashOf x < 2 ^ 58 :=
  (Classical.choose_spec (ItemsProof.hash_returns x)).2

theorem hashes_returns (items : List Term) :
    «hashes/1» (Term.list items) = .ok (numbers (items.map hashOf)) := by
  induction items with
  | nil => rw [«hashes/1».eq_def]; rfl
  | cons item items ih =>
    rw [Term.list, «hashes/1».eq_def]
    simp only [hash_is, ok_bind, ih]
    rfl

theorem before_iff (a b : Nat) : SortProof.Before (.integer a) (.integer b) ↔ a < b := by
  simp [SortProof.Before, Int.compare_eq_lt]

theorem up_ext {as bs : List Nat} (upA : Up as) (upB : Up bs) (same : ∀ h, h ∈ as ↔ h ∈ bs) :
    as = bs := by
  have perm : as.Perm bs := (List.perm_ext_iff_of_nodup (upA.imp fun less => by omega)
    (upB.imp fun less => by omega)).mpr same
  exact perm.eq_of_pairwise (fun _ _ _ _ less more => by omega) upA upB

theorem usort_returns (hs : List Nat) : ∃ us : List Nat,
    Erlang.lists.«usort/1» (numbers hs) = .ok (numbers us) ∧ Up us ∧ ∀ h, h ∈ us ↔ h ∈ hs := by
  let back : Term → Nat := fun t => match t with | .integer n => n.toNat | _ => 0
  let ent : Nat → Term := fun h => .integer (h : Nat)
  have undo : ∀ h, back (ent h) = h := by intro h; simp [back, ent]
  have member : ∀ t ∈ Term.usort (hs.map ent), ∃ h ∈ hs, ent h = t := fun t mem =>
    List.mem_map.mp (Term.mem_of_mem_usort mem)
  have same : Term.usort (hs.map ent) = ((Term.usort (hs.map ent)).map back).map ent := by
    rw [List.map_map]
    refine ((List.map_id _).symm.trans (List.map_congr_left fun t mem => ?_))
    obtain ⟨h, _, rfl⟩ := member t mem
    simp [undo]
  have strict := SortProof.usort_strict (hs.map ent)
  refine ⟨(Term.usort (hs.map ent)).map back, ?_, ?_, fun h => ⟨fun mem => ?_, fun mem => ?_⟩⟩
  · have listed : Erlang.lists.«usort/1» (numbers hs) =
        .ok (Term.list (Term.usort (hs.map ent))) := by
      simp [Erlang.lists.«usort/1», numbers, ent]
    rw [listed]
    exact congrArg (fun terms => Except.ok (Term.list terms)) same
  · rw [same, List.pairwise_map] at strict
    exact strict.imp fun less => (before_iff _ _).mp less
  · obtain ⟨t, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨h, here, rfl⟩ := member t inside
    rw [undo]; exact here
  · obtain ⟨t, inside, equal⟩ := Term.usort_covers (List.mem_map.mpr ⟨h, mem, rfl⟩)
    obtain ⟨k, here, rfl⟩ := member t inside
    have : k = h := by simpa [ent, Int.ofNat_inj] using equal
    subst this
    exact List.mem_map.mpr ⟨_, inside, undo k⟩

/-- The filter of a list: its hashes are in the table, or they are left over. -/
theorem new_returns {bits : Nat} (either : bits = 8 ∨ bits = 16) (items : List Term) :
    ∃ (seed wide segments : Nat) (table : List UInt8) (hs : List Nat),
      Good bits seed wide segments table (left bits seed wide segments table hs) ∧
        (∀ h, h ∈ hs ↔ h ∈ items.map hashOf) ∧ Up hs ∧
        «new/2» (Term.list items) (.integer bits) = «build/2» (numbers hs) (.integer bits) ∧
        «new/2» (Term.list items) (.integer bits) =
          .ok (filter bits seed wide segments table (left bits seed wide segments table hs)) := by
  obtain ⟨hs, sorted, up, same⟩ := usort_returns (items.map hashOf)
  obtain ⟨seed, wide, segments, table, good, built⟩ := build_returns either up fun h mem => by
    obtain ⟨item, _, rfl⟩ := List.mem_map.mp ((same h).mp mem)
    exact hash_small item
  have made : «new/2» (Term.list items) (.integer bits) = «build/2» (numbers hs) (.integer bits) := by
    have member : Term.isMember (.integer bits) [.integer 8, .integer 16] = .atom "true" := by
      rcases either with rfl | rfl <;> simp [Term.isMember]
    have listed : Erlang.erlang.«is_list/1» (Term.list items) = .ok Term.true := by
      cases items <;> rfl
    unfold «new/2»
    simp only [listed, member, hashes_returns, sorted, ok_bind]
    rfl
  exact ⟨seed, wide, segments, table, hs, good, same, up, made, made.trans built⟩

end FuseProof
