module

public import Lynx

@[expose] public section

namespace KLLProof
open Lynx

/-! Levels of items, and what compacting one of them does. Nothing here is about Elixir's code. -/

/-- Items, from the first level, of which each counts once, up. -/
abbrev Levels := List (List Term)

/-- Whether one term is at most another. -/
def LE (a b : Term) : Prop := Term.sortLE a b = true

instance (a b : Term) : Decidable (LE a b) := inferInstanceAs (Decidable (_ = _))

/-- Properties that hold for everything below an item that has it, such as being at most some
value. Those are what ranks are about. -/
def Down (p : Term → Bool) : Prop := ∀ a b, LE a b → p b = true → p a = true

/-- How many items have a property, when one in the first level counts `w` times. -/
def count (p : Term → Bool) (w : Nat) : Levels → Nat
  | [] => 0
  | l :: ls => w * l.countP p + count p (2 * w) ls

/-- What all items count for together. -/
def weight (w : Nat) : Levels → Nat
  | [] => 0
  | l :: ls => w * l.length + weight (2 * w) ls

/-- The same, times how often the items moved up. -/
def moved (w t : Nat) : Levels → Nat
  | [] => 0
  | l :: ls => t * w * l.length + moved (2 * w) (t + 1) ls

def held : Levels → Nat
  | [] => 0
  | l :: ls => l.length + held ls

/-- There are items in the last level. -/
def Topped : Levels → Prop
  | [] => False
  | [l] => l ≠ []
  | _ :: ls => Topped ls

def Within (p : Term → Prop) (ls : Levels) : Prop := ∀ l ∈ ls, ∀ x ∈ l, p x

theorem count_le_weight (p : Term → Bool) : ∀ (ls : Levels) (w : Nat),
    count p w ls ≤ weight w ls := by
  intro ls
  induction ls with
  | nil => intro w; exact Nat.le_refl _
  | cons l ls ih =>
    intro w
    have := ih (2 * w)
    have := Nat.mul_le_mul_left w (List.countP_le_length (p := p) (l := l))
    simp only [count, weight]; omega

theorem count_mono {p q : Term → Bool} (more : ∀ x, p x = true → q x = true) :
    ∀ (ls : Levels) (w : Nat), count p w ls ≤ count q w ls := by
  intro ls
  induction ls with
  | nil => intro w; exact Nat.le_refl _
  | cons l ls ih =>
    intro w
    have := ih (2 * w)
    have := Nat.mul_le_mul_left w (List.countP_mono_left (l := l) fun x _ => more x)
    simp only [count]; omega

/-! Taking one of every two items. -/

def halve : List Term → Nat → List Term
  | a :: b :: items, side => (if side = 0 then a else b) :: halve items side
  | _, _ => []

theorem none_left {items : List Term} (none : items.length = 2 * 0) : items = [] :=
  List.length_eq_zero_iff.mp (by omega)

theorem halve_length (side : Nat) : ∀ (n : Nat) (items : List Term), items.length = 2 * n →
    (halve items side).length = n := by
  intro n
  induction n with
  | zero => intro items none; rw [none_left none]; rfl
  | succ n ih =>
    intro items even
    match items, even with
    | a :: b :: items, even =>
      simp only [List.length_cons] at even
      simp only [halve, List.length_cons, ih items (by omega)]

theorem halve_mem (side : Nat) : ∀ (n : Nat) (items : List Term), items.length = 2 * n →
    ∀ x ∈ halve items side, x ∈ items := by
  intro n
  induction n with
  | zero => intro items none; rw [none_left none]; exact fun _ h => h
  | succ n ih =>
    intro items even x mem
    match items, even, mem with
    | a :: b :: items, even, mem =>
      simp only [List.length_cons] at even
      simp only [halve, List.mem_cons] at mem
      rcases mem with rfl | mem
      · split <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih items (by omega) x mem))

theorem none_after {p : Term → Bool} (down : Down p) {a : Term} {items : List Term}
    (order : ∀ x ∈ items, LE a x) (no : p a = Bool.false) : items.countP p = 0 := by
  rw [List.countP_eq_zero]
  intro x mem yes
  rw [down a x (order x mem) yes] at no
  cases no

/-- Two of every item that is kept are as many as there were, or one more when it is the first of
two that is kept, or one less when it is the second. Only the pair where the property stops to
hold can be wrong. -/
theorem halve_count {p : Term → Bool} (down : Down p) (side : Nat) : ∀ (n : Nat)
    (items : List Term), items.length = 2 * n → Term.Ascending items →
      items.countP p ≤ 2 * (halve items side).countP p + (if side = 0 then 0 else 1) ∧
      2 * (halve items side).countP p ≤ items.countP p + (if side = 0 then 1 else 0) := by
  intro n
  induction n with
  | zero => intro items none _; rw [none_left none]; simp [halve]
  | succ n ih =>
    intro items even order
    match items, even, order with
    | a :: b :: items, even, order =>
      simp only [List.length_cons] at even
      obtain ⟨first, order⟩ := List.pairwise_cons.mp order
      obtain ⟨second, order⟩ := List.pairwise_cons.mp order
      have rest := ih items (by omega) order
      have none : p b = Bool.false → items.countP p = 0 := none_after down second
      have empty : items.countP p = 0 → (halve items side).countP p = 0 := by
        intro zero
        rw [List.countP_eq_zero] at zero ⊢
        exact fun x mem => zero x (halve_mem side n items (by omega) x mem)
      have both : p b = true → p a = true := down a b (first b List.mem_cons_self)
      cases yesB : p b with
      | true =>
        have yesA := both yesB
        by_cases zero : side = 0 <;>
          simp only [halve, zero, ite_true, ite_false, List.countP_cons, yesA, yesB] at * <;> omega
      | false =>
        have zero' := none yesB
        have zero'' := empty zero'
        cases yesA : p a <;> by_cases zero : side = 0 <;>
          simp only [halve, zero, ite_true, ite_false, List.countP_cons, yesA, yesB, zero', zero'',
            Bool.false_eq_true] at * <;> omega

/-- Items added to the next level up. -/
def above (items : List Term) : Levels → Levels
  | [] => [items]
  | l :: ls => (items ++ l) :: ls

theorem above_count (p : Term → Bool) (w : Nat) (items : List Term) (ls : Levels) :
    count p w (above items ls) = w * items.countP p + count p w ls := by
  cases ls <;> simp [above, count, List.countP_append, Nat.mul_add, Nat.add_assoc]

theorem above_weight (w : Nat) (items : List Term) (ls : Levels) :
    weight w (above items ls) = w * items.length + weight w ls := by
  cases ls <;> simp [above, weight, Nat.mul_add, Nat.add_assoc]

theorem above_moved (w t : Nat) (items : List Term) (ls : Levels) :
    moved w t (above items ls) = t * w * items.length + moved w t ls := by
  cases ls <;> simp [above, moved, Nat.mul_add, Nat.add_assoc]

theorem above_held (items : List Term) (ls : Levels) :
    held (above items ls) = items.length + held ls := by
  cases ls <;> simp [above, held, Nat.add_assoc]

/-- What compacting the first level that is full does: ranks get too high by at most `off`
when the first of every two items is kept, and too low when it is the second. -/
structure Step (w t least : Nat) (ls ls' : Levels) (side off : Nat) : Prop where
  rise : ∀ p, Down p → count p w ls' ≤ count p w ls + (if side = 0 then off else 0)
  fall : ∀ p, Down p → count p w ls ≤ count p w ls' + (if side = 0 then 0 else off)
  same : weight w ls' = weight w ls
  within : ∀ p, Within p ls → Within p ls'
  fewer : held ls' < held ls
  more : moved w t ls + off * least ≤ moved w t ls'
  topped : Topped ls'

theorem topped_cons {l : List Term} {ls : Levels} (topped : Topped ls) : Topped (l :: ls) := by
  cases ls with
  | nil => cases topped
  | cons k ls => exact topped

theorem above_topped {items : List Term} (some : items ≠ []) {ls : Levels}
    (topped : ls = [] ∨ Topped ls) : Topped (above items ls) := by
  match ls, topped with
  | [], _ => exact some
  | [l], .inr _ => simp [above, Topped, some]
  | l :: k :: ls, .inr topped => exact topped

/-- Compacting the first level. -/
theorem step_here {w t least side : Nat} {l left pairs : List Term} {ls : Levels} {n : Nat}
    (perm : (left ++ pairs).Perm l) (order : Term.Ascending pairs) (even : pairs.length = 2 * n)
    (some : 1 ≤ n) (enough : least ≤ 2 * n) (topped : Topped (l :: ls)) :
    Step w t least (l :: ls) (left :: above (halve pairs side) ls) side w where
  rise p down := by
    have split := perm.countP_eq p
    have half := (halve_count down side n pairs even order).2
    rw [List.countP_append] at split
    simp only [count, above_count, ← split, Nat.mul_add]
    have scaled := Nat.mul_le_mul_left w half
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm w 2] at scaled
    by_cases zero : side = 0
    · subst zero; simp only [ite_true, Nat.mul_one] at scaled ⊢; omega
    · simp only [zero, ite_false, Nat.mul_zero] at scaled ⊢; omega
  fall p down := by
    have split := perm.countP_eq p
    have half := (halve_count down side n pairs even order).1
    rw [List.countP_append] at split
    simp only [count, above_count, ← split, Nat.mul_add]
    have scaled := Nat.mul_le_mul_left w half
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm w 2] at scaled
    by_cases zero : side = 0
    · subst zero; simp only [ite_true, Nat.mul_zero] at scaled ⊢; omega
    · simp only [zero, ite_false, Nat.mul_one] at scaled ⊢; omega
  same := by
    have length := perm.length_eq
    rw [List.length_append, even] at length
    simp only [weight, above_weight, halve_length side n pairs even, ← length, Nat.mul_add]
    rw [Nat.mul_comm 2 w, Nat.mul_assoc]; omega
  within p all := by
    have first := all l List.mem_cons_self
    intro k mem x inside
    have here : ∀ y ∈ left ++ pairs, p y := fun y mem => first y (perm.mem_iff.mp mem)
    have halved : ∀ y ∈ halve pairs side, p y := fun y mem =>
      here y (List.mem_append_right _ (halve_mem side n pairs even y mem))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact here x (List.mem_append_left _ inside)
    · cases ls with
      | nil =>
        rw [above, List.mem_singleton] at mem
        subst mem; exact halved x inside
      | cons m ls =>
        rw [above] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · rcases List.mem_append.mp inside with inside | inside
          · exact halved x inside
          · exact all m (by simp) x inside
        · exact all k (by simp [mem]) x inside
  fewer := by
    have length := perm.length_eq
    rw [List.length_append, even] at length
    simp only [held, above_held, halve_length side n pairs even]; omega
  more := by
    have length := perm.length_eq
    rw [List.length_append, even] at length
    simp only [moved, above_moved, halve_length side n pairs even, ← length]
    have grow : t * w * (left.length + 2 * n) + w * (2 * n) =
        t * w * left.length + (t + 1) * (2 * w) * n := by
      rw [Nat.mul_add, Nat.add_assoc, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      congr 1
      rw [Nat.mul_left_comm, Nat.mul_left_comm t 2, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,
        Nat.mul_left_comm w 2, Nat.mul_assoc 2]
    have := Nat.mul_le_mul_left w enough
    omega
  topped := by
    refine topped_cons (above_topped ?_ ?_)
    · intro none
      have := halve_length side n pairs even
      rw [none] at this
      simp at this; omega
    · cases ls with
      | nil => exact .inl rfl
      | cons k ls => exact .inr topped

/-- Compacting a level further up. -/
theorem step_up {w t least side off : Nat} {l : List Term} {ls ls' : Levels}
    (step : Step (2 * w) (t + 1) least ls ls' side off) :
    Step w t least (l :: ls) (l :: ls') side off where
  rise p down := by have := step.rise p down; simp only [count]; omega
  fall p down := by have := step.fall p down; simp only [count]; omega
  same := by have := step.same; simp only [weight]; omega
  within p all := by
    intro k mem x inside
    rcases List.mem_cons.mp mem with rfl | mem
    · exact all k List.mem_cons_self x inside
    · exact step.within p (fun k mem => all k (List.mem_cons_of_mem _ mem)) k mem x inside
  fewer := by have := step.fewer; simp only [held]; omega
  more := by have := step.more; simp only [moved]; omega
  topped := topped_cons step.topped

/-! Merging levels. -/

def join : Levels → Levels → Levels
  | l :: ls, k :: ks => (l ++ k) :: join ls ks
  | ls, [] => ls
  | [], ks => ks

theorem join_count (p : Term → Bool) : ∀ (ls ks : Levels) (w : Nat),
    count p w (join ls ks) = count p w ls + count p w ks := by
  intro ls
  induction ls with
  | nil => intro ks w; cases ks <;> simp [join, count]
  | cons l ls ih =>
    intro ks w
    cases ks with
    | nil => simp [join, count]
    | cons k ks => simp only [join, count, ih, List.countP_append, Nat.mul_add]; omega

theorem join_weight : ∀ (ls ks : Levels) (w : Nat),
    weight w (join ls ks) = weight w ls + weight w ks := by
  intro ls
  induction ls with
  | nil => intro ks w; cases ks <;> simp [join, weight]
  | cons l ls ih =>
    intro ks w
    cases ks with
    | nil => simp [join, weight]
    | cons k ks => simp only [join, weight, ih, List.length_append, Nat.mul_add]; omega

theorem join_moved : ∀ (ls ks : Levels) (w t : Nat),
    moved w t (join ls ks) = moved w t ls + moved w t ks := by
  intro ls
  induction ls with
  | nil => intro ks w t; cases ks <;> simp [join, moved]
  | cons l ls ih =>
    intro ks w t
    cases ks with
    | nil => simp [join, moved]
    | cons k ks => simp only [join, moved, ih, List.length_append, Nat.mul_add]; omega

theorem join_within {p : Term → Prop} : ∀ {ls ks : Levels}, Within p ls → Within p ks →
    Within p (join ls ks) := by
  intro ls
  induction ls with
  | nil => intro ks _ all; cases ks <;> exact all
  | cons l ls ih =>
    intro ks allL allK
    cases ks with
    | nil => exact allL
    | cons k ks =>
      intro m mem x inside
      rcases List.mem_cons.mp mem with rfl | mem
      · rcases List.mem_append.mp inside with inside | inside
        · exact allL l List.mem_cons_self x inside
        · exact allK k List.mem_cons_self x inside
      · exact ih (fun m mem => allL m (List.mem_cons_of_mem _ mem))
          (fun m mem => allK m (List.mem_cons_of_mem _ mem)) m mem x inside

theorem join_topped : ∀ {ls ks : Levels}, Topped ls → Topped ks → Topped (join ls ks) := by
  intro ls
  induction ls with
  | nil => intro ks none _; cases none
  | cons l ls ih =>
    intro ks toppedL toppedK
    cases ks with
    | nil => cases toppedK
    | cons k ks =>
      cases ls with
      | nil =>
        cases ks with
        | nil => simp [join, Topped] at *; simp [toppedL]
        | cons m ks =>
          have rest : Topped (m :: ks) := toppedK
          exact topped_cons (by simpa [join] using rest)
      | cons m ls =>
        cases ks with
        | nil =>
          have rest : Topped (m :: ls) := toppedL
          exact topped_cons (by simpa [join] using rest)
        | cons n ks => exact topped_cons (ih toppedL toppedK)

theorem join_empty (ls : Levels) (some : ls ≠ []) : join ls [[]] = ls ∧ join [[]] ls = ls := by
  cases ls with
  | nil => exact absurd rfl some
  | cons l ls => cases ls <;> simp [join]

end KLLProof
