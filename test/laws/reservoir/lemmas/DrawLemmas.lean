module

public import KeptLemmas

@[expose] public section

namespace ReservoirProof
open Lynx KeptProof

/-! Draws, which are items with the number they drew. Nothing here is about Elixir's code: it
is what joining lists of draws and keeping the lowest do. -/

abbrev Draws := List (Nat × Term)

/-- A draw as Elixir has it. -/
abbrev ent (e : Nat × Term) : Term := .tuple #[.integer e.1, e.2]

structure Drawn (e : Nat × Term) : Prop where
  small : e.1 < 2 ^ 58
  item : Item e.2

/-- How two draws compare: by number, and then by item. -/
def ord (e f : Nat × Term) : Ordering := Term.compare (Term.fuel (ent e) (ent f)) (ent e) (ent f)

theorem ord_self (e : Nat × Term) : ord e e = .eq := Term.compare_self _

theorem ord_swap (e f : Nat × Term) : ord e f = (ord f e).swap := Term.compare_swap _ _

theorem above_trans {e f g : Nat × Term} (first : ord e f = .gt) (second : ord f g = .gt) :
    ord e g = .gt := Term.compare_gt_trans first second

theorem below_iff {e f : Nat × Term} : ord e f = .lt ↔ ord f e = .gt := by
  rw [ord_swap e f]; cases ord f e <;> simp [Ordering.swap]

theorem item_eq {s t : Term} (is : Item s) (it : Item t)
    (same : Term.compare (Term.fuel s t) s t = .eq) : s = t := by
  rcases is with ⟨n, rfl, _⟩ | ⟨bytes, rfl, _⟩ <;> rcases it with ⟨m, rfl, _⟩ | ⟨other, rfl, _⟩
  · simpa using same
  · rw [Term.compare_step] at same; simp [Term.Compare.compareStep] at same
  · rw [Term.compare_step] at same; simp [Term.Compare.compareStep] at same
  · have := (Term.binary_compare_eq _ _).mp same
    simpa using this

/-- Only the same draw compares equal. With floats that would not be so. -/
theorem ord_eq {e f : Nat × Term} (is : Drawn e) (it : Drawn f) : ord e f = .eq ↔ e = f := by
  constructor
  · intro same
    unfold ord at same
    rw [Term.compare_tuple] at same
    simp [List.compareLex_cons_cons] at same
    obtain ⟨number, item⟩ := same
    exact Prod.ext (by omega) (item_eq is.item it.item item.1)
  · rintro rfl; exact ord_self _

def Desc (es : Draws) : Prop := es.Pairwise fun e f => ord e f = .gt

def All (es : Draws) : Prop := ∀ e ∈ es, Drawn e

theorem All.tail {e : Nat × Term} {es : Draws} (all : All (e :: es)) : All es :=
  fun f mem => all f (List.mem_cons_of_mem _ mem)

/-- All draws of both, without the same one twice. -/
def join : Draws → Draws → Draws
  | [], fs => fs
  | e :: es, [] => e :: es
  | e :: es, f :: fs =>
    match ord e f with
    | .gt => e :: join es (f :: fs)
    | .eq => e :: join es fs
    | .lt => f :: join (e :: es) fs
termination_by es fs => es.length + fs.length

theorem join_nil (es : Draws) : join es [] = es := by cases es <;> simp [join]

theorem mem_join {x : Nat × Term} : ∀ {es fs : Draws}, All es → All fs →
    (x ∈ join es fs ↔ x ∈ es ∨ x ∈ fs) := by
  intro es fs
  induction es, fs using join.induct with
  | case1 fs => intro _ _; simp [join]
  | case2 e es => intro _ _; simp [join]
  | case3 e es f fs above ih =>
    intro allE allF; rw [join, above]; simp only [List.mem_cons, ih allE.tail allF, or_assoc]
  | case4 e es f fs same ih =>
    intro allE allF
    have := (ord_eq (allE e List.mem_cons_self) (allF f List.mem_cons_self)).mp same
    subst this
    rw [join, same]; simp only [List.mem_cons, ih allE.tail allF.tail]
    constructor
    · rintro (h | h | h) <;> simp [h]
    · rintro ((h | h) | (h | h)) <;> simp [h]
  | case5 e es f fs below ih =>
    intro allE allF; rw [join, below]; simp only [List.mem_cons, ih allE allF.tail]
    constructor
    · rintro (h | (h | h) | h) <;> simp [h]
    · rintro ((h | h) | (h | h)) <;> simp [h]

theorem All.join {es fs : Draws} (allE : All es) (allF : All fs) : All (join es fs) :=
  fun x mem => ((mem_join allE allF).mp mem).elim (allE x) (allF x)

theorem Desc.join : ∀ {es fs : Draws}, All es → All fs → Desc es → Desc fs → Desc (join es fs) := by
  intro es fs
  induction es, fs using ReservoirProof.join.induct with
  | case1 fs => intro _ _ _ desc; simpa [ReservoirProof.join] using desc
  | case2 e es => intro _ _ desc _; simpa [ReservoirProof.join] using desc
  | case3 e es f fs above ih =>
    intro allE allF descE descF
    obtain ⟨aboveE, descE⟩ := List.pairwise_cons.mp descE
    rw [ReservoirProof.join, above]
    refine List.pairwise_cons.mpr ⟨fun x mem => ?_, ih allE.tail allF descE descF⟩
    rcases (mem_join allE.tail allF).mp mem with mem | mem
    · exact aboveE x mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact above
      · exact above_trans above ((List.pairwise_cons.mp descF).1 x mem)
  | case4 e es f fs same ih =>
    intro allE allF descE descF
    have := (ord_eq (allE e List.mem_cons_self) (allF f List.mem_cons_self)).mp same
    subst this
    obtain ⟨aboveE, descE⟩ := List.pairwise_cons.mp descE
    obtain ⟨aboveF, descF⟩ := List.pairwise_cons.mp descF
    rw [ReservoirProof.join, same]
    refine List.pairwise_cons.mpr ⟨fun x mem => ?_, ih allE.tail allF.tail descE descF⟩
    exact ((mem_join allE.tail allF.tail).mp mem).elim (aboveE x) (aboveF x)
  | case5 e es f fs below ih =>
    intro allE allF descE descF
    have above := below_iff.mp below
    obtain ⟨aboveF, descF⟩ := List.pairwise_cons.mp descF
    rw [ReservoirProof.join, below]
    refine List.pairwise_cons.mpr ⟨fun x mem => ?_, ih allE allF.tail descE descF⟩
    rcases (mem_join allE allF.tail).mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact above
      · exact above_trans above ((List.pairwise_cons.mp descE).1 x mem)
    · exact aboveF x mem

theorem not_above_self (e : Nat × Term) : ord e e ≠ .gt := by rw [ord_self]; simp

/-- Draws from high to low are the same when they have the same members. -/
theorem desc_ext : ∀ {es fs : Draws}, Desc es → Desc fs → (∀ x, x ∈ es ↔ x ∈ fs) → es = fs := by
  intro es
  induction es with
  | nil =>
    intro fs _ _ same
    cases fs with
    | nil => rfl
    | cons f fs => exact absurd ((same f).mpr List.mem_cons_self) (by simp)
  | cons e es ih =>
    intro fs descE descF same
    cases fs with
    | nil => exact absurd ((same e).mp List.mem_cons_self) (by simp)
    | cons f fs =>
      obtain ⟨aboveE, restE⟩ := List.pairwise_cons.mp descE
      obtain ⟨aboveF, restF⟩ := List.pairwise_cons.mp descF
      have first : e = f := by
        rcases List.mem_cons.mp ((same e).mp List.mem_cons_self) with h | h
        · exact h
        · rcases List.mem_cons.mp ((same f).mpr List.mem_cons_self) with h' | h'
          · exact h'.symm
          · exact absurd (above_trans (aboveE f h') (aboveF e h)) (not_above_self e)
      subst first
      refine congrArg _ (ih restE restF fun x => ⟨fun mem => ?_, fun mem => ?_⟩)
      · rcases List.mem_cons.mp ((same x).mp (List.mem_cons_of_mem _ mem)) with rfl | h
        · exact absurd (aboveE x mem) (not_above_self x)
        · exact h
      · rcases List.mem_cons.mp ((same x).mpr (List.mem_cons_of_mem _ mem)) with rfl | h
        · exact absurd (aboveF x mem) (not_above_self x)
        · exact h

/-- Lists of draws from high to low, as a reservoir has them. -/
structure Ranked (es : Draws) : Prop where
  all : All es
  desc : Desc es

theorem Ranked.nil : Ranked [] := ⟨fun _ mem => (by cases mem), List.Pairwise.nil⟩

theorem Ranked.one {e : Nat × Term} (is : Drawn e) : Ranked [e] :=
  ⟨fun f mem => by rw [List.mem_singleton.mp mem]; exact is, List.pairwise_singleton _ _⟩

theorem Ranked.tail {e : Nat × Term} {es : Draws} (good : Ranked (e :: es)) : Ranked es :=
  ⟨good.all.tail, (List.pairwise_cons.mp good.desc).2⟩

theorem Ranked.join {es fs : Draws} (goodE : Ranked es) (goodF : Ranked fs) :
    Ranked (join es fs) :=
  ⟨goodE.all.join goodF.all, Desc.join goodE.all goodF.all goodE.desc goodF.desc⟩

theorem Ranked.drop {es : Draws} (good : Ranked es) (n : Nat) : Ranked (es.drop n) :=
  ⟨fun e mem => good.all e (List.mem_of_mem_drop mem), good.desc.sublist (List.drop_sublist _ _)⟩

theorem Ranked.mem {es fs : Draws} (goodE : Ranked es) (goodF : Ranked fs) (x : Nat × Term) :
    x ∈ ReservoirProof.join es fs ↔ x ∈ es ∨ x ∈ fs := mem_join goodE.all goodF.all

theorem join_comm {es fs : Draws} (goodE : Ranked es) (goodF : Ranked fs) :
    join es fs = join fs es :=
  desc_ext (goodE.join goodF).desc (goodF.join goodE).desc fun x => by
    rw [goodE.mem goodF, goodF.mem goodE, or_comm]

theorem join_assoc {es fs gs : Draws} (goodE : Ranked es) (goodF : Ranked fs)
    (goodG : Ranked gs) : join (join es fs) gs = join es (join fs gs) :=
  desc_ext ((goodE.join goodF).join goodG).desc (goodE.join (goodF.join goodG)).desc fun x => by
    rw [(goodE.join goodF).mem goodG, goodE.mem goodF, goodE.mem (goodF.join goodG),
      goodF.mem goodG, or_assoc]

theorem join_self {es : Draws} (good : Ranked es) : join es es = es :=
  desc_ext (good.join good).desc good.desc fun x => by rw [good.mem good, or_self]

/-! Keeping the lowest. -/

def lowest (size : Nat) (es : Draws) : Draws := es.drop (es.length - size)

theorem lowest_length (size : Nat) (es : Draws) : (lowest size es).length = min size es.length := by
  simp [lowest]; omega

theorem Ranked.lowest {es : Draws} (good : Ranked es) (size : Nat) : Ranked (lowest size es) :=
  good.drop _

theorem lowest_few {size : Nat} {es : Draws} (few : es.length ≤ size) : lowest size es = es := by
  simp [lowest, show es.length - size = 0 by omega]

/-- The first one does not count when there are enough others. -/
theorem lowest_cons {size : Nat} {e : Nat × Term} {es : Draws} (enough : size ≤ es.length) :
    lowest size (e :: es) = lowest size es := by
  unfold lowest
  rw [List.length_cons, show es.length + 1 - size = (es.length - size) + 1 by omega, List.drop_succ_cons]

theorem lowest_lowest (size : Nat) (es : Draws) : lowest size (lowest size es) = lowest size es :=
  lowest_few (by rw [lowest_length]; omega)

theorem join_length {es fs : Draws} (goodE : Ranked es) (goodF : Ranked fs) :
    es.length ≤ (join es fs).length ∧ (join es fs).length ≤ es.length + fs.length := by
  induction es, fs using join.induct with
  | case1 fs => simp [join]
  | case2 e es => simp [join]
  | case3 e es f fs above ih =>
    have := ih goodE.tail goodF
    rw [join, above]; simp only [List.length_cons] at *; omega
  | case4 e es f fs same ih =>
    have := ih goodE.tail goodF.tail
    rw [join, same]; simp only [List.length_cons] at *; omega
  | case5 e es f fs below ih =>
    have := ih goodE goodF.tail
    rw [join, below]; simp only [List.length_cons] at *; omega

/-- A draw with enough others below it has no part in the lowest, whatever joins them. -/
theorem lowest_join_cons {size : Nat} {e : Nat × Term} {es : Draws}
    (good : Ranked (e :: es)) (enough : size ≤ es.length) : ∀ {fs : Draws}, Ranked fs →
    lowest size (join (e :: es) fs) = lowest size (join es fs) := by
  have enough' : ∀ {gs : Draws}, Ranked gs → size ≤ (join es gs).length := fun goodG =>
    Nat.le_trans enough (join_length good.tail goodG).1
  intro fs
  induction fs with
  | nil => intro _; rw [join_nil, join_nil, lowest_cons enough]
  | cons f fs ih =>
    intro goodF
    cases order : ord e f with
    | gt => rw [join, order]; exact lowest_cons (enough' goodF)
    | eq =>
      have := (ord_eq (good.all e List.mem_cons_self) (goodF.all f List.mem_cons_self)).mp order
      subst this
      rw [join, order]
      simp only
      rw [lowest_cons (enough' goodF.tail)]
      -- It is above all others, so joining puts it in front.
      have front : join es (e :: fs) = e :: join es fs := by
        have ranked : Ranked (e :: join es fs) := ⟨fun x mem => by
            rcases List.mem_cons.mp mem with rfl | mem
            · exact good.all _ List.mem_cons_self
            · exact (good.tail.join goodF.tail).all x mem,
          List.pairwise_cons.mpr ⟨fun x mem => by
            rcases (good.tail.mem goodF.tail x).mp mem with mem | mem
            · exact (List.pairwise_cons.mp good.desc).1 x mem
            · exact (List.pairwise_cons.mp goodF.desc).1 x mem,
            (good.tail.join goodF.tail).desc⟩⟩
        refine desc_ext (good.tail.join goodF).desc ranked.desc fun x => ?_
        rw [good.tail.mem goodF, List.mem_cons, List.mem_cons, good.tail.mem goodF.tail]
        constructor <;> rintro (h | h | h) <;> simp [h]
      rw [front, lowest_cons (enough' goodF.tail)]
    | lt =>
      have above := below_iff.mp order
      have front : join es (f :: fs) = f :: join es fs := by
        cases es with
        | nil => simp [join]
        | cons g es =>
          have : ord g f = .lt := below_iff.mpr
            (above_trans above ((List.pairwise_cons.mp good.desc).1 g List.mem_cons_self))
          rw [join, this]
      rw [join, order, front]
      simp only
      rw [lowest_cons (enough' goodF.tail), lowest_cons]
      · exact ih goodF.tail
      · have := (join_length good goodF.tail).1
        simp only [List.length_cons] at this; omega

/-- Keeping the lowest early changes nothing about which are the lowest in the end. -/
theorem lowest_join_left (size : Nat) : ∀ {es fs : Draws}, Ranked es → Ranked fs →
    lowest size (join (lowest size es) fs) = lowest size (join es fs) := by
  intro es
  induction es with
  | nil => intro fs _ _; simp [lowest]
  | cons e es ih =>
    intro fs goodE goodF
    by_cases enough : size ≤ es.length
    · rw [lowest_cons enough, lowest_join_cons goodE enough goodF]
      exact ih goodE.tail goodF
    · rw [lowest_few (es := e :: es) (by simp only [List.length_cons]; omega)]

theorem lowest_join_right (size : Nat) {es fs : Draws} (goodE : Ranked es) (goodF : Ranked fs) :
    lowest size (join es (lowest size fs)) = lowest size (join es fs) := by
  rw [join_comm goodE (goodF.lowest size), lowest_join_left size goodF goodE, join_comm goodF goodE]

/-! All draws of a list. -/

def gather (ds : Draws) : Draws := ds.foldr (fun d es => join [d] es) []

theorem Ranked.gather {ds : Draws} (all : All ds) : Ranked (gather ds) := by
  induction ds with
  | nil => exact Ranked.nil
  | cons d ds ih => exact (Ranked.one (all d List.mem_cons_self)).join (ih all.tail)

theorem mem_gather {ds : Draws} (all : All ds) (x : Nat × Term) : x ∈ gather ds ↔ x ∈ ds := by
  induction ds with
  | nil => simp [ReservoirProof.gather]
  | cons d ds ih =>
    show x ∈ join [d] (ReservoirProof.gather ds) ↔ _
    rw [(Ranked.one (all d List.mem_cons_self)).mem (Ranked.gather all.tail), ih all.tail]
    simp

theorem All.append {ds es : Draws} (allD : All ds) (allE : All es) : All (ds ++ es) :=
  fun x mem => (List.mem_append.mp mem).elim (allD x) (allE x)

theorem gather_append {ds es : Draws} (allD : All ds) (allE : All es) :
    gather (ds ++ es) = join (gather ds) (gather es) :=
  desc_ext (Ranked.gather (allD.append allE)).desc
    ((Ranked.gather allD).join (Ranked.gather allE)).desc fun x => by
      rw [mem_gather (allD.append allE), (Ranked.gather allD).mem (Ranked.gather allE),
        mem_gather allD, mem_gather allE, List.mem_append]

end ReservoirProof
