module

public import EstimateLemmas
public import PairLemmas
public import Elixir.Probably.CountMinLawsTest

@[expose] public section

namespace Elixir.Probably.CountMinLawsTest
open Lynx BlocksProof ItemsProof PairsProof CountMinProof

/-! The simple sketch that the laws compare with. -/

theorem places_from_returns (a step r : Nat) : ∀ seed : Nat,
    «places_from/4» (.integer ((a * 16 : Nat) : Int)) (.integer r) (.integer seed)
        (.integer step) =
      .ok (Term.list ((places a r seed step).map place)) := by
  induction r with
  | zero => intro seed; rw [«places_from/4».eq_def]; simp [places]
  | succ r ih =>
    intro seed
    have rest := ih (next seed step)
    have fewer : ((r + 1 : Nat) : Int) - 1 = (r : Int) := by omega
    have total : (seed : Int) * 331804573 + step = ((seed * 331804573 + step : Nat) : Int) := by
      omega
    have divided := Erlang.erlang.«div/2_nonneg» ((seed * (a * 16) : Nat) : Int) 536870912
      (by omega) (by decide)
    have modulo := Erlang.erlang.«rem/2_nonneg» ((seed * 331804573 + step : Nat) : Int) 536870912
      (by omega) (by decide)
    rw [show ((seed * (a * 16) : Nat) : Int) / 536870912 = ((column a seed : Nat) : Int) from rfl]
      at divided
    rw [show ((seed * 331804573 + step : Nat) : Int) % 536870912 =
      ((next seed step : Nat) : Int) from rfl] at modulo
    rw [«places_from/4».eq_def]
    split
    · rename_i zero; injection zero; omega
    · simp only [Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»,
        Erlang.erlang.«-/2_integers», ok_bind, ← Int.natCast_mul, divided]
      simp only [Int.natCast_mul, Int.cast_ofNat_Int, total, modulo, ok_bind, fewer] at rest ⊢
      simp only [rest, ok_bind, places]
      rfl

theorem places_returns (a d : Nat) (item : Term) :
    «places/3» (.integer ((a * 16 : Nat) : Int)) (.integer d) item =
      .ok (Term.list ((itemPlaces a d item).map place)) := by
  obtain ⟨hashed, _⟩ := (hash_returns item).choose_spec
  unfold «places/3» itemPlaces hashPlaces
  generalize (hash_returns item).choose = h at *
  have divided := Erlang.erlang.«div/2_nonneg» h 536870912 (by omega) (by decide)
  have modulo := Erlang.erlang.«rem/2_nonneg» h 536870912 (by omega) (by decide)
  rw [show (h : Int) / 536870912 = ((h / 536870912 : Nat) : Int) by omega] at divided
  rw [show (h : Int) % 536870912 = ((h % 536870912 : Nat) : Int) by omega] at modulo
  simp only [hashed, ok_bind, divided, modulo, places_from_returns]

/-- The places of every item, as a list of lists. -/
noncomputable def allPlaces (a d : Nat) (items : List Term) : Term :=
  Term.list (items.map fun item => Term.list ((itemPlaces a d item).map place))

theorem all_places_returns (a d : Nat) (items : List Term) :
    «all_places/3» (.integer ((a * 16 : Nat) : Int)) (.integer d) (Term.list items) =
      .ok (allPlaces a d items) := by
  induction items with
  | nil => rw [«all_places/3».eq_def]; rfl
  | cons item items ih =>
    rw [«all_places/3».eq_def]
    simp only [places_returns, ok_bind, ih]
    rfl

theorem times_returns (a d : Nat) (items : List Term) (p : Nat × Nat) :
    «times/2» (allPlaces a d items) (place p) = .ok (.integer ((times a d items p : Nat) : Int)) := by
  induction items with
  | nil => rw [«times/2».eq_def]; simp [allPlaces, times]
  | cons item items ih =>
    have more : allPlaces a d (item :: items) =
        .cons (Term.list ((itemPlaces a d item).map place)) (allPlaces a d items) := rfl
    rw [more, «times/2».eq_def]
    by_cases here : p ∈ itemPlaces a d item
    · simp [has_returns, here, ih, times]; omega
    · simp [has_returns, here, ih, times]

theorem lowest_returns (a d : Nat) (items : List Term) (ps : List (Nat × Nat)) : ∀ low : Nat,
    «lowest/3» (Term.list (ps.map place)) (allPlaces a d items) (.integer low) =
      .ok (.integer ((ps.foldl (fun low p => min (times a d items p) low) low : Nat) : Int)) := by
  induction ps with
  | nil => intro low; rw [«lowest/3».eq_def]; simp
  | cons p ps ih =>
    intro low
    have lower : min ((times a d items p : Nat) : Int) (low : Int) =
        ((min (times a d items p) low : Nat) : Int) := by omega
    rw [«lowest/3».eq_def]
    simp only [List.map_cons, Term.list, times_returns, ok_bind, Erlang.erlang.«min/2_integers»,
      lower, ih, List.foldl_cons]

/-- `estimate/2` and the simple sketch give the same answer. -/
theorem simple_returns {a d width : Nat} (size : Size a d) (across : (width + 15) / 16 = a)
    (items : List Term) (item : Term) :
    «simple_estimate/4» (.integer width) (.integer d) (Term.list items) item =
      .ok (.integer ((itemLeast a d (listCounts a d items) item : Nat) : Int)) := by
  have quotient : ((width : Int) + 15).tdiv 16 = a := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have rounded : (a : Int) * 16 = ((a * 16 : Nat) : Int) := by omega
  have found := lowest_returns a d items (itemPlaces a d item) full
  simp only [Int.cast_ofNat_Int] at found
  rw [itemLeast, least_lowest size items _ (fun p mem => (itemPlaces_within size item p mem).2) _
    (Nat.le_refl _)]
  unfold «simple_estimate/4»
  simp [-Int.natCast_mul, quotient, rounded, places_returns, all_places_returns, found]

/-- Every time an item is in a list, its places are used. -/
theorem occurrences_returns (a d : Nat) {item : Term} (canonical : item.Canonical)
    (items : List Term) : (Term.list items).Canonical →
    ∃ n : Nat, «occurrences/2» (Term.list items) item = .ok (.integer n) ∧
      ∀ p ∈ itemPlaces a d item, n ≤ times a d items p := by
  induction items with
  | nil => intro _; exact ⟨0, by rw [«occurrences/2».eq_def]; simp, fun _ _ => Nat.zero_le _⟩
  | cons other items ih =>
    intro all
    cases all with
    | cons _ _ first rest =>
      obtain ⟨n, returned, below⟩ := ih rest
      by_cases same : other = item
      · subst same
        refine ⟨n + 1, ?_, fun p mem => ?_⟩
        · rw [«occurrences/2».eq_def]
          simp [returned]; omega
        · have := below p mem
          simp [times, mem] at this ⊢; omega
      · refine ⟨n, ?_, fun p mem => ?_⟩
        · have differ : ¬ Term.compareExact (Term.fuel other item) other item = .eq :=
            fun equal => same (Term.eq_of_canonical first canonical equal)
          rw [«occurrences/2».eq_def]
          simp [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide, differ, returned]
        · have := below p mem
          simp only [times, List.countP_cons] at this ⊢; omega

theorem least_occurrences {a d : Nat} (size : Size a d) {items : List Term} {item : Term} {n : Nat}
    (below : ∀ p ∈ itemPlaces a d item, n ≤ times a d items p) :
    min n full ≤ itemLeast a d (listCounts a d items) item := by
  refine (le_itemLeast a d _ item _).mpr ⟨by omega, fun p mem => ?_⟩
  rw [list_at size (itemPlaces_within size item p mem).2]
  have := below p mem
  omega

end Elixir.Probably.CountMinLawsTest
