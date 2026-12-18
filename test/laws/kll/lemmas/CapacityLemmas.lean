module

public import KLLValid

@[expose] public section

namespace KLLProof
open Lynx Elixir.Probably.KLL

/-! How large sketches get. -/

/-! Capacities: as many as there are levels, and none below the least. -/

theorem shrink_length (ls : Levels) : ∀ (capacity least : Nat) (cs : List Nat),
    (shrink ls capacity least cs).length = ls.length + cs.length := by
  induction ls with
  | nil => intro _ _ _; simp [shrink]
  | cons l ls ih => intro _ _ _; simp [shrink, ih]; omega

theorem shrink_least (ls : Levels) : ∀ (capacity least : Nat) (cs : List Nat),
    least ≤ capacity → (∀ c ∈ cs, least ≤ c) → ∀ c ∈ shrink ls capacity least cs, least ≤ c := by
  induction ls with
  | nil => intro _ _ _ _ all; exact all
  | cons l ls ih =>
    intro capacity least cs enough all
    refine ih _ _ _ (by omega) fun c mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact enough
    · exact all c mem

theorem shrink_most {size : Nat} (ls : Levels) : ∀ (capacity least : Nat) (cs : List Nat),
    capacity ≤ size → least ≤ size → (∀ c ∈ cs, c ≤ size) →
      ∀ c ∈ shrink ls capacity least cs, c ≤ size := by
  induction ls with
  | nil => intro _ _ _ _ _ all; exact all
  | cons l ls ih =>
    intro capacity least cs under under' all
    refine ih _ _ _ (by omega) under' fun c mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact under
    · exact all c mem

theorem least_bounds {size : Nat} (some : 64 ≤ size) : 2 ≤ least size ∧ least size ≤ size := by
  unfold least; omega

theorem capacities_length (size : Nat) (ls : Levels) :
    (capacities size ls).length = ls.length := by simp [capacities, shrink_length]

theorem capacities_least {size : Nat} (some : 64 ≤ size) (ls : Levels) :
    ∀ c ∈ capacities size ls, least size ≤ c :=
  shrink_least ls size (least size) [] (least_bounds some).2 (by simp)

/-- No level is meant for more items than the size. -/
theorem limit_most {size : Nat} (some : 64 ≤ size) (ls : Levels) :
    limit size ls ≤ size * ls.length := by
  have most := shrink_most (size := size) ls size (least size) [] (Nat.le_refl _)
    (least_bounds some).2 (by simp)
  have length := capacities_length size ls
  unfold limit
  have bound : ∀ cs : List Nat, (∀ c ∈ cs, c ≤ size) → cs.sum ≤ size * cs.length := by
    intro cs
    induction cs with
    | nil => intro _; simp
    | cons c cs ih =>
      intro all
      have := ih fun d mem => all d (List.mem_cons_of_mem _ mem)
      have := all c List.mem_cons_self
      rw [List.sum_cons, List.length_cons, Nat.mul_add]; omega
  have := bound (capacities size ls) most
  rwa [length] at this

theorem moved_weight (ls : Levels) : ∀ w t : Nat,
    moved w t ls ≤ (t + ls.length - 1) * weight w ls := by
  induction ls with
  | nil => intro w t; simp [moved]
  | cons l ls ih =>
    intro w t
    have rest := ih (2 * w) (t + 1)
    simp only [moved, weight, List.length_cons]
    rw [show t + (ls.length + 1) - 1 = t + ls.length by omega, Nat.mul_add, Nat.mul_assoc]
    have first := Nat.mul_le_mul_right (w * l.length) (show t ≤ t + ls.length by omega)
    rw [show t + 1 + ls.length - 1 = t + ls.length by omega] at rest
    omega

theorem topped_weight (ls : Levels) : ∀ w : Nat, Topped ls →
    w * 2 ^ (ls.length - 1) ≤ weight w ls := by
  induction ls with
  | nil => intro _ none; cases none
  | cons l ls ih =>
    intro w topped
    cases ls with
    | nil =>
      have : 1 ≤ l.length := by
        cases l with
        | nil => exact absurd rfl topped
        | cons => simp
      have := Nat.mul_le_mul_left w this
      simp [weight]; omega
    | cons k ls =>
      have rest := ih (2 * w) topped
      simp only [List.length_cons, Nat.add_sub_cancel] at rest ⊢
      rw [weight, Nat.pow_succ]
      have : w * (2 ^ ls.length * 2) = 2 * w * 2 ^ ls.length := by
        rw [Nat.mul_comm (2 ^ ls.length), ← Nat.mul_assoc, Nat.mul_comm w]
      omega

/-- Every level takes twice as many items as the one before it, so there are few. -/
theorem Full.levels {size total over under : Nat} {low high : Term} {ls : Levels}
    (full : Full size total low high over under ls) : ls.length ≤ 56 := by
  have heavy := topped_weight ls 1 full.topped
  rw [full.weight, Nat.one_mul] at heavy
  apply Classical.byContradiction
  intro many
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show 56 ≤ ls.length - 1 by omega)
  have := full.small
  omega

theorem Full.held {size total over under : Nat} {low high : Term} {ls : Levels}
    (full : Full size total low high over under ls) : held ls < 2 ^ 32 := by
  have := full.room
  have := limit_most full.some ls
  have := Nat.mul_le_mul full.most full.levels
  omega

theorem Full.off {size total over under : Nat} {low high : Term} {ls : Levels}
    (full : Full size total low high over under ls) : over + under < 2 ^ 64 := by
  have share := full.share
  have moves := moved_weight ls 1 0
  rw [full.weight, Nat.zero_add] at moves
  have := Nat.mul_le_mul (show ls.length - 1 ≤ 55 by have := full.levels; omega) full.small
  have := Nat.mul_le_mul_left (over + under) (least_bounds full.some).1
  omega

/-! What holds for empty sketches too. -/

theorem Good.some {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) : 64 ≤ size ∧ size ≤ 65535 := by
  cases good with
  | empty some most => exact ⟨some, most⟩
  | full full => exact ⟨full.some, full.most⟩

theorem Good.room {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) : held ls < limit size ls := by
  cases good with
  | empty some most => simp [limit, capacities, shrink, held]; omega
  | full full => exact full.room

theorem Good.small {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) : total ≤ 72057594037927935 := by
  cases good with
  | empty => omega
  | full full => exact full.small

theorem Good.filled {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) : ls ≠ [] := by
  cases good with
  | empty => simp
  | full full => rintro rfl; exact full.topped

end KLLProof
