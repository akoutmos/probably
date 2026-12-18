module

public import ReservoirLemmas
public import SortLemmas
public import Elixir.Probably.ReservoirLawsTest

@[expose] public section

namespace Elixir.Probably.ReservoirLawsTest
open Lynx KeptProof ReservoirProof

/-! What the preconditions of the laws give. -/

theorem size_valid {size : Term} (valid : «size?/1» size = .ok Term.true) :
    ∃ n : Nat, size = .integer n ∧ 1 ≤ n ∧ n ≤ 10000 := by
  unfold «size?/1» at valid
  cases size <;> simp at valid
  rename_i n
  by_cases some : 1 ≤ n
  case neg => simp [some] at valid
  by_cases most : n ≤ 10000
  case neg => simp [some, most] at valid
  exact ⟨n.toNat, by rw [Int.toNat_of_nonneg (by omega)], by omega, by omega⟩

theorem random_valid {random : Term} (valid : «random?/1» random = .ok Term.true) :
    ∃ n : Nat, random = .integer n ∧ n < 2 ^ 58 := by
  unfold «random?/1» at valid
  cases random <;> simp at valid
  rename_i n
  by_cases low : 0 ≤ n
  case neg => simp [low] at valid
  by_cases high : n < 288230376151711744
  case neg => simp [low, high] at valid
  exact ⟨n.toNat, by rw [Int.toNat_of_nonneg low], by omega⟩

theorem item_valid {t : Term} (valid : «item?/1» t = .ok Term.true) : Item t := by
  unfold «item?/1» at valid
  split at valid
  · rename_i n
    by_cases low : -9223372036854775808 ≤ n
    case neg => simp [low] at valid
    by_cases high : n < 9223372036854775808
    case neg => simp [low, high] at valid
    exact .inl ⟨n, rfl, low, high⟩
  · rename_i bytes aligned
    obtain ⟨⟨bytes⟩⟩ := bytes
    have size : Erlang.erlang.«byte_size/1» (bin bytes) = .ok (.integer bytes.length) := rfl
    by_cases short : bytes.length ≤ 65535
    · exact .inr ⟨bytes, rfl, short⟩
    · simp [size, show ¬ (bytes.length : Int) ≤ 65535 by omega] at valid
  · simp at valid

/-- Draws as the laws write them, with the item first. -/
def draws (ds : Draws) : Term := Term.list (ds.map fun d => .tuple #[d.2, .integer d.1])

theorem draws_valid {xs : Term} (valid : «draws?/1» xs = .ok Term.true) :
    ∃ ds : Draws, xs = draws ds ∧ All ds := by
  induction xs using «draws?/1».induct with
  | case1 item random rest ih =>
    rw [«draws?/1».eq_def] at valid
    obtain ⟨first, others⟩ := (Except.andAlso_eq_true _ _ _).mp valid
    obtain ⟨validItem, validRandom⟩ := (Except.andAlso_eq_true _ _ _).mp first
    obtain ⟨n, rfl, small⟩ := random_valid validRandom
    obtain ⟨ds, rfl, all⟩ := ih others
    refine ⟨(n, item) :: ds, rfl, fun d mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨small, item_valid validItem⟩
    · exact all d mem
  | case2 => exact ⟨[], rfl, fun _ mem => (by cases mem)⟩
  | case3 xs notCons notNil =>
    rw [«draws?/1».eq_def] at valid
    split at valid <;> simp_all

theorem draws_length (ds : Draws) : Erlang.erlang.«length/1» (draws ds) =
    .ok (.integer ds.length) := by
  rw [draws, Erlang.erlang.«length/1_list», List.length_map]

theorem draws_append (ds es : Draws) : Erlang.erlang.«++/2» (draws ds) (draws es) =
    .ok (draws (ds ++ es)) := by
  simp [draws]

theorem inputs {size xs ys : Term}
    (valid : Except.andAlso (Except.andAlso («size?/1» size) («draws?/1» xs) true)
      («draws?/1» ys) true = .ok Term.true) :
    ∃ (n : Nat) (ds es : Draws), size = .integer n ∧ xs = draws ds ∧ ys = draws es ∧
      1 ≤ n ∧ n ≤ 10000 ∧ All ds ∧ All es := by
  obtain ⟨front, validY⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨validSize, validX⟩ := (Except.andAlso_eq_true _ _ _).mp front
  obtain ⟨n, rfl, some, most⟩ := size_valid validSize
  obtain ⟨ds, rfl, allD⟩ := draws_valid validX
  obtain ⟨es, rfl, allE⟩ := draws_valid validY
  exact ⟨n, ds, es, rfl, rfl, rfl, some, most, allD, allE⟩

/-! A reservoir has the lowest of all draws, whatever their order. -/

theorem cap_cap (a b : Nat) : cap (cap a + b) = cap (a + b) := by unfold cap; omega
theorem cap_cap' (a b : Nat) : cap (a + cap b) = cap (a + b) := by unfold cap; omega

theorem add_draws_returns {size : Nat} (ds : Draws) : ∀ {t : Nat} {es : Draws}, All ds →
    Ranked es → Good size (cap t) (lowest size es) →
      «add_draws/2» (sketch size (cap t) (lowest size es)) (draws ds) =
        .ok (sketch size (cap (t + ds.length)) (lowest size (join es (gather ds)))) ∧
      Good size (cap (t + ds.length)) (lowest size (join es (gather ds))) := by
  induction ds with
  | nil =>
    intro t es _ _ good
    rw [«add_draws/2».eq_def]
    simp only [gather, List.foldr_nil, join_nil, List.length_nil, Nat.add_zero]
    exact ⟨rfl, good⟩
  | cons d ds ih =>
    intro t es all ranked good
    have drawn := all d List.mem_cons_self
    obtain ⟨added, good'⟩ := add_returns good drawn
    rw [cap_cap, lowest_join_left size ranked (Ranked.one drawn)] at added good'
    obtain ⟨rest, good''⟩ := ih all.tail (ranked.join (Ranked.one drawn)) good'
    rw [join_assoc ranked (Ranked.one drawn) (Ranked.gather all.tail),
      show t + 1 + ds.length = t + (d :: ds).length by simp only [List.length_cons]; omega]
      at rest good''
    refine ⟨?_, good''⟩
    rw [«add_draws/2».eq_def]
    have added' : Elixir.Probably.Reservoir.«add_random/3»
        (sketch size (cap t) (lowest size es)) d.2 (.integer d.1) = _ := added
    simp only [draws, List.map_cons, Term.list] at rest ⊢
    simp only [added', ok_bind]
    exact rest

theorem from_draws_returns {size : Nat} (some : 1 ≤ size) (most : size ≤ 10000) {ds : Draws}
    (all : All ds) : «from_draws/2» (.integer size) (draws ds) =
      .ok (sketch size (cap ds.length) (lowest size (gather ds))) ∧
    Good size (cap ds.length) (lowest size (gather ds)) := by
  obtain ⟨made, good⟩ := new_returns some most
  have empty : cap 0 = 0 ∧ lowest size [] = [] := by simp [cap, lowest]
  rw [← empty.1, ← empty.2] at good
  have added := add_draws_returns (size := size) (t := 0) (es := []) ds all Ranked.nil good
  simp only [empty, Nat.zero_add, show ∀ fs, join [] fs = fs from fun fs => by simp [join]] at added
  refine ⟨?_, added.2⟩
  unfold «from_draws/2»
  rw [made, ok_bind]
  exact added.1

/-! The simple version. -/

theorem by_number_returns (ds : Draws) : «by_number/1» (draws ds) = .ok (enc ds) := by
  induction ds with
  | nil => rw [«by_number/1».eq_def]; rfl
  | cons d ds ih =>
    rw [«by_number/1».eq_def]
    simp only [draws, List.map_cons, Term.list] at ih ⊢
    simp only [ih, ok_bind]
    rfl

theorem first_returns (es : Draws) : ∀ n : Nat,
    «first/2» (enc es) (.integer n) = .ok (Term.list ((es.take n).map Prod.snd)) := by
  induction es with
  | nil => intro n; rw [«first/2».eq_def]; simp [enc]
  | cons e es ih =>
    intro n
    rw [enc_cons, «first/2».eq_def]
    cases n with
    | zero => simp
    | succ n =>
      have less : ((n + 1 : Nat) : Int) - 1 = n := by omega
      simp [-Int.natCast_add, less, ih]

theorem usort_returns {ds : Draws} (all : All ds) :
    Erlang.lists.«usort/1» (enc ds) = .ok (enc (gather ds).reverse) := by
  let back : Term → Nat × Term := fun t =>
    match t with
    | .tuple ⟨[.integer n, item]⟩ => (n.toNat, item)
    | _ => (0, t)
  have undo : ∀ e, back (ent e) = e := by intro e; simp [back, ent]
  have member : ∀ t ∈ Term.usort (ds.map ent), ∃ d ∈ ds, ent d = t := fun t mem =>
    List.mem_map.mp (Term.mem_of_mem_usort mem)
  have same : Term.usort (ds.map ent) = ((Term.usort (ds.map ent)).map back).map ent := by
    rw [List.map_map]
    refine ((List.map_id _).symm.trans (List.map_congr_left fun t mem => ?_))
    obtain ⟨d, _, rfl⟩ := member t mem
    simp [undo]
  have strict := SortProof.usort_strict (ds.map ent)
  have kept : ∀ d, d ∈ (Term.usort (ds.map ent)).map back ↔ d ∈ ds := by
    intro d
    constructor
    · intro mem
      obtain ⟨t, inside, rfl⟩ := List.mem_map.mp mem
      obtain ⟨e, here, rfl⟩ := member t inside
      rw [undo]; exact here
    · intro mem
      obtain ⟨t, inside, equal⟩ := Term.usort_covers (List.mem_map.mpr ⟨d, mem, rfl⟩)
      obtain ⟨e, here, rfl⟩ := member t inside
      have := (ord_eq (all e here) (all d mem)).mp equal
      subst this
      exact List.mem_map.mpr ⟨_, inside, undo e⟩
  rw [same] at strict
  generalize (Term.usort (ds.map ent)).map back = es at *
  have desc : Desc es.reverse := by
    rw [Desc, List.pairwise_reverse]
    rw [List.pairwise_map] at strict
    exact strict.imp fun less => below_iff.mp less
  have : es.reverse = gather ds := desc_ext desc (Ranked.gather all).desc fun x => by
    rw [List.mem_reverse, kept, mem_gather all]
  have listed : Erlang.lists.«usort/1» (enc ds) = .ok (Term.list (Term.usort (ds.map ent))) := by
    simp [Erlang.lists.«usort/1», enc]
  rw [listed, same, ← this, List.reverse_reverse]
  rfl

theorem lowest_items {ds : Draws} (all : All ds) (size : Nat) :
    «lowest/2» (draws ds) (.integer size) =
      .ok (Term.list ((lowest size (gather ds)).reverse.map Prod.snd)) := by
  unfold «lowest/2»
  rw [by_number_returns, ok_bind, usort_returns all, ok_bind, first_returns, List.take_reverse]
  rfl

/-! Whole sketches. -/

theorem sketch_eq (size total count entries : Term) : «sketch/4» size total count entries =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Probably.Reservoir"), (.atom "size", size),
      (.atom "total", total), (.atom "count", count), (.atom "entries", entries)]) := rfl

theorem sketch_valid {size total count entries : Term}
    (valid : «sketch?/4» size total count entries = .ok Term.true) :
    ∃ (n t : Nat) (es : Draws), size = .integer n ∧ total = .integer t ∧
      count = .integer es.length ∧ entries = enc es ∧ Good n t es := good_of_valid valid

theorem two_sketches {size t c es u d fs : Term}
    (valid : Except.andAlso («sketch?/4» size t c es) («sketch?/4» size u d fs) true =
      .ok Term.true) :
    ∃ (n a b : Nat) (es' fs' : Draws), size = .integer n ∧ t = .integer a ∧
      c = .integer es'.length ∧ es = enc es' ∧ u = .integer b ∧ d = .integer fs'.length ∧
      fs = enc fs' ∧ Good n a es' ∧ Good n b fs' := by
  obtain ⟨validA, validB⟩ := (Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨n, a, es', rfl, rfl, rfl, rfl, goodA⟩ := sketch_valid validA
  obtain ⟨m, b, fs', same, rfl, rfl, rfl, goodB⟩ := sketch_valid validB
  injection same with same
  obtain rfl : n = m := by omega
  exact ⟨n, a, b, es', fs', rfl, rfl, rfl, rfl, rfl, rfl, rfl, goodA, goodB⟩

end Elixir.Probably.ReservoirLawsTest
