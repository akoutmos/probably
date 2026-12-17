module

public import BlocksChanges
public import ItemLemmas
public import CountMinShape

@[expose] public section

namespace CountMinProof
open Lynx BlocksProof ItemsProof Elixir.Probably.CountMin

/-! Counters add up and stop when they are full. -/

/-- The highest value of a counter. -/
scoped notation "full" => (72057594037927935 : Nat)

def plus (x y : Nat) : Nat := min (x + y) full

theorem plus_comm (x y : Nat) : plus x y = plus y x := by unfold plus; omega
theorem plus_assoc (x y z : Nat) : plus (plus x y) z = plus x (plus y z) := by
  unfold plus; omega

/-- Merging adds up the counters of two sketches. -/
abbrev sum (w v : Bits) : Bits := joinBits plus w v

theorem sum_comm (w v : Bits) : sum w v = sum v w := by
  funext i j; exact plus_comm _ _
theorem sum_assoc (w v u : Bits) : sum (sum w v) u = sum w (sum v u) := by
  funext i j; exact plus_assoc _ _ _

theorem small_full {w : Bits} (good : Good w) (i j : Nat) : w i j ≤ full := by
  have := good i j; omega

theorem sum_none {w : Bits} (good : Good w) : sum w noBits = w := by
  funext i j
  have := small_full good i j
  simp only [joinBits, plus, noBits, noBlock]; omega

theorem sum_good (w v : Bits) : Good (sum w v) := by
  intro i j; simp only [joinBits, plus]; omega

/-! The counters of an item: one in each row. -/

def column (a seed : Nat) : Nat := seed * (a * 16) / 536870912
def next (seed step : Nat) : Nat := (seed * 331804573 + step) % 536870912

/-- A row and a column in it, for each of the first `r` rows. -/
def places (a : Nat) : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | r + 1, seed, step => (r, column a seed) :: places a r (next seed step) step

/-- The block and the word that hold a counter. -/
def cell (a : Nat) (p : Nat × Nat) : Nat × Nat := (p.1 * a + p.2 / 16, p.2 % 16)

/-- Counters that are zero except those at some places. -/
def counts (a : Nat) (ps : List (Nat × Nat)) (m : Nat) : Bits :=
  fun i j => if (i, j) ∈ ps.map (cell a) then min m full else 0

theorem next_small (seed step : Nat) : next seed step < 536870912 := Nat.mod_lt _ (by decide)

theorem column_small {a seed : Nat} (wide : 1 ≤ a) (small : seed < 536870912) :
    column a seed < a * 16 := by
  unfold column
  rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm (a * 16)]
  exact Nat.mul_lt_mul_of_pos_right small (by omega)

theorem places_within {a : Nat} (wide : 1 ≤ a) (r : Nat) : ∀ {seed step : Nat}, seed < 536870912 →
    ∀ p ∈ places a r seed step, p.1 < r ∧ p.2 < a * 16 := by
  induction r with
  | zero => intro seed step _ p mem; simp [places] at mem
  | succ r ih =>
    intro seed step small p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨Nat.lt_succ_self r, column_small wide small⟩
    · have := ih (next_small seed step) p mem
      exact ⟨by omega, this.2⟩

/-- A counter lies within its row. -/
theorem cell_row {a : Nat} {p : Nat × Nat} (within : p.2 < a * 16) :
    p.1 * a ≤ (cell a p).1 ∧ (cell a p).1 < (p.1 + 1) * a := by
  unfold cell
  rw [Nat.succ_mul]
  constructor <;> simp only <;> omega

theorem row_fits {a d r x : Nat} (below : r < d) (within : x < (r + 1) * a) : x < a * d := by
  have := Nat.mul_le_mul_right a (show r + 1 ≤ d from below)
  rw [Nat.mul_comm a d]; omega

/-- Different places have different counters. -/
theorem cell_inj {a : Nat} {p q : Nat × Nat} (hp : p.2 < a * 16) (hq : q.2 < a * 16)
    (same : cell a p = cell a q) : p = q := by
  have rp := cell_row hp
  have rq := cell_row hq
  rw [same] at rp
  have rows : p.1 = q.1 := by
    rcases Nat.lt_trichotomy p.1 q.1 with lt | eq | gt
    · have := Nat.mul_le_mul_right a (show p.1 + 1 ≤ q.1 from lt); omega
    · exact eq
    · have := Nat.mul_le_mul_right a (show q.1 + 1 ≤ p.1 from gt); omega
  have blocks := congrArg Prod.fst same
  have words := congrArg Prod.snd same
  simp only [cell, rows] at blocks words
  exact Prod.ext rows (by omega)

/-! What the translated functions return. -/

theorem add_word_returns (x m : Nat) :
    Elixir.Probably.Blocks.«add/2» (.integer x) (.integer m) =
      .ok (.integer ((plus x m : Nat) : Int)) := by
  unfold Elixir.Probably.Blocks.«add/2» plus
  simp only [Erlang.erlang.«+/2_integers», ok_bind, Erlang.erlang.«min/2_integers»]
  congr 2; omega

theorem column_returns (a seed : Nat) :
    «column/2» (.integer seed) (.integer ((a * 16 : Nat) : Int)) =
      .ok (.integer ((column a seed : Nat) : Int)) := by
  have shifted := bsr_returns (seed * (a * 16)) 29
  rw [show (2 : Nat) ^ 29 = 536870912 by decide] at shifted
  simp only [Int.cast_ofNat_Int] at shifted
  simp only [«column/2», ok_bind, Erlang.erlang.«*/2_integers», ← Int.natCast_mul, shifted, column]

theorem next_returns (seed step : Nat) :
    «next/2» (.integer seed) (.integer step) = .ok (.integer ((next seed step : Nat) : Int)) := by
  have total : (seed : Int) * 331804573 + step = ((seed * 331804573 + step : Nat) : Int) := by omega
  have masked := Erlang.erlang.«band/2_mask» ((seed * 331804573 + step : Nat) : Int) 29 (by omega)
  rw [show (2 ^ 29 - 1 : Int) = 536870911 by decide, show (2 ^ 29 : Int) = 536870912 by decide,
    show ((seed * 331804573 + step : Nat) : Int) % 536870912 =
      (((seed * 331804573 + step) % 536870912 : Nat) : Int) by omega] at masked
  simp only [«next/2», ok_bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», total, masked, next]

/-- Where a row's counter is, as both loops compute it. -/
theorem cell_returns {a d r seed : Nat} (size : Size a d) (below : r < d)
    (small : seed < 536870912) :
    let p := (r, column a seed)
    Erlang.erlang.«div/2» (.integer ((a * 16 : Nat) : Int)) (.integer 16) = .ok (.integer a) ∧
    Erlang.erlang.«div/2» (.integer ((column a seed : Nat) : Int)) (.integer 16) =
      .ok (.integer ((column a seed / 16 : Nat) : Int)) ∧
    Erlang.erlang.«rem/2» (.integer ((column a seed : Nat) : Int)) (.integer 16) =
      .ok (.integer (((cell a p).2 : Nat) : Int)) ∧
    (((r + 1 : Nat) : Int) - 1) * a + ((column a seed / 16 : Nat) : Int) =
      (((cell a p).1 : Nat) : Int) ∧
    (cell a p).1 < a * d ∧ (cell a p).2 < 16 := by
  intro p
  have within := column_small size.wide small
  have row := cell_row (p := p) within
  refine ⟨?_, ?_, ?_, ?_, row_fits below row.2, Nat.mod_lt _ (by decide)⟩
  · rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide),
      show ((a * 16 : Nat) : Int) / 16 = a by omega]
  · rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide)]; rfl
  · rw [Erlang.erlang.«rem/2_nonneg» _ _ (by omega) (by decide)]; rfl
  · rw [show ((r + 1 : Nat) : Int) - 1 = r by omega, ← Int.natCast_mul]
    simp only [cell, p]; omega

theorem counts_none (a m : Nat) : counts a [] m = noBits := by
  funext i j; simp [counts, noBits, noBlock]

/-- Raising the counter of one row and then those of the rows before it. -/
theorem counts_cons {a r m : Nat} {w : Bits} {p : Nat × Nat} {ps : List (Nat × Nat)}
    (row : p.1 = r) (within : p.2 < a * 16)
    (before : ∀ q ∈ ps, q.1 < r ∧ q.2 < a * 16) :
    sum (update w (cell a p).1 (update (w (cell a p).1) (cell a p).2
        (plus (w (cell a p).1 (cell a p).2) m))) (counts a ps m) =
      sum w (counts a (p :: ps) m) := by
  have other : cell a p ∉ ps.map (cell a) := by
    intro mem
    obtain ⟨q, inside, same⟩ := List.mem_map.mp mem
    have := before q inside
    have := cell_inj this.2 within same
    subst this; omega
  funext i j
  by_cases here : (i, j) = cell a p
  · obtain rfl : i = (cell a p).1 := congrArg Prod.fst here
    obtain rfl : j = (cell a p).2 := congrArg Prod.snd here
    simp only [joinBits, counts, Prod.eta, other, List.map_cons, List.mem_cons, update,
      ite_true, true_or, ite_false, plus]
    omega
  · have same : update w (cell a p).1 (update (w (cell a p).1) (cell a p).2
        (plus (w (cell a p).1 (cell a p).2) m)) i j = w i j := by
      unfold update
      by_cases block : i = (cell a p).1
      · have word : j ≠ (cell a p).2 := fun word => here (Prod.ext block word)
        simp [block, word]
      · simp [block]
    simp only [joinBits, same, counts, List.map_cons, List.mem_cons, here, false_or]

theorem update_good {w : Bits} (good : Good w) (i j x : Nat) (small : x ≤ full) :
    Good (update w i (update (w i) j x)) := by
  intro k l
  unfold update
  by_cases block : k = i
  · by_cases word : l = j
    · simp only [block, word, ite_true]; omega
    · simp only [block, word, ite_true, ite_false]; exact good _ _
  · simp only [block, ite_false]; exact good _ _

theorem raise_rows_returns {a d : Nat} (size : Size a d) (step m : Nat) (r : Nat) :
    ∀ (w : Bits) (seed : Nat), Good w → r ≤ d → seed < 536870912 →
    «raise_rows/7» (tree w (level (a * d)) 0 (a * d)) (.integer ((a * d : Nat) : Int))
        (.integer ((a * 16 : Nat) : Int)) (.integer r) (.integer seed) (.integer step)
        (.integer m) =
      .ok (tree (sum w (counts a (places a r seed step) m)) (level (a * d)) 0 (a * d)) := by
  induction r with
  | zero =>
    intro w seed good _ _
    rw [«raise_rows/7».eq_def]
    simp only [places, counts_none, sum_none good]
    rfl
  | succ r ih =>
    intro w seed good below small
    obtain ⟨across, part, word, index, inside, short⟩ := cell_returns size (r := r) below small
    have within := column_small size.wide small
    have before := places_within size.wide r (next_small seed step) (step := step)
    have raised := counts_cons (r := r) (p := (r, column a seed)) (w := w) (m := m) rfl within before
    generalize cell a (r, column a seed) = c at *
    have read := fetch_returns size.blocks inside w
    have old := element_tuple (f := fun j => .integer (w c.1 j : Nat)) short
    have new := setelement_tuple (f := fun j => .integer (w c.1 j : Nat))
      (v := .integer ((plus (w c.1 c.2) m : Nat) : Int)) short
    have same : tuple 16 (update (fun j => .integer (w c.1 j : Nat)) c.2
        (.integer ((plus (w c.1 c.2) m : Nat) : Int))) =
        block (update (w c.1) c.2 (plus (w c.1 c.2) m)) := by
      refine tuple_congr fun j _ => ?_
      by_cases here : j = c.2 <;> simp [update, here]
    rw [same] at new
    have write := store_returns size.blocks inside w (update (w c.1) c.2 (plus (w c.1 c.2) m))
    have rest := ih _ (next seed step)
      (update_good good c.1 c.2 (plus (w c.1 c.2) m) (by unfold plus; omega)) (by omega)
      (next_small seed step)
    rw [raised] at rest
    have fewer : ((r + 1 : Nat) : Int) - 1 = (r : Int) := by omega
    rw [«raise_rows/7».eq_def]
    split
    · rename_i zero; injection zero; omega
    · simp only [column_returns, next_returns, ok_bind, Erlang.erlang.«-/2_integers»,
        Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers», across, part, word, index,
        read, block, old, add_word_returns]
      simp only [block] at new write rest
      simp only [new, ok_bind, write, fewer, rest, places]

/-! Estimates. -/

/-- The lowest of some counters, or `low` when that is lower. -/
def least (w : Bits) (cells : List (Nat × Nat)) (low : Nat) : Nat :=
  cells.foldl (fun low c => min (w c.1 c.2) low) low

/-- This is all that the laws use about the lowest of some counters. -/
theorem le_least (w : Bits) (n : Nat) (cells : List (Nat × Nat)) : ∀ low : Nat,
    n ≤ least w cells low ↔ n ≤ low ∧ ∀ c ∈ cells, n ≤ w c.1 c.2 := by
  induction cells with
  | nil => intro low; simp [least]
  | cons c cells ih =>
    intro low
    have := ih (min (w c.1 c.2) low)
    simp only [least, List.foldl_cons, List.forall_mem_cons] at this ⊢
    rw [this]
    constructor
    · rintro ⟨both, rest⟩; exact ⟨by omega, by omega, rest⟩
    · rintro ⟨one, other, rest⟩; exact ⟨by omega, rest⟩

theorem lowest_returns {a d : Nat} (size : Size a d) (w : Bits) (step : Nat) (r : Nat) :
    ∀ (seed low : Nat), r ≤ d → seed < 536870912 →
    «lowest/7» (tree w (level (a * d)) 0 (a * d)) (.integer ((a * d : Nat) : Int))
        (.integer ((a * 16 : Nat) : Int)) (.integer r) (.integer seed) (.integer step)
        (.integer low) =
      .ok (.integer ((least w ((places a r seed step).map (cell a)) low : Nat) : Int)) := by
  induction r with
  | zero =>
    intro seed low _ _
    rw [«lowest/7».eq_def]
    simp [places, least, pure, Except.pure]
  | succ r ih =>
    intro seed low below small
    obtain ⟨across, part, word, index, inside, short⟩ := cell_returns size (r := r) below small
    have rest := ih (next seed step) (min (w (cell a (r, column a seed)).1 (cell a (r, column a seed)).2) low)
      (by omega) (next_small seed step)
    simp only [places, List.map_cons, least, List.foldl_cons] at rest ⊢
    generalize cell a (r, column a seed) = c at *
    have read := fetch_returns size.blocks inside w
    have old := element_tuple (f := fun j => .integer (w c.1 j : Nat)) short
    have fewer : ((r + 1 : Nat) : Int) - 1 = (r : Int) := by omega
    have lower : min ((w c.1 c.2 : Nat) : Int) (low : Int) = ((min (w c.1 c.2) low : Nat) : Int) := by
      omega
    rw [«lowest/7».eq_def]
    split
    · rename_i zero; injection zero; omega
    · simp only [column_returns, next_returns, ok_bind, Erlang.erlang.«-/2_integers»,
        Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers», across, part, word, index,
        read, block, old, Erlang.erlang.«min/2_integers», lower]
      simp only [fewer, rest]

/-! Whole sketches. -/

theorem sized_returns {a d : Nat} {width : Nat} (size : Size a d) (some : 1 ≤ width)
    (across : (width + 15) / 16 = a) :
    «sized/2» (.integer width) (.integer d) = .ok (sketch a d noBits) := by
  have made := new_returns size.blocks
  obtain ⟨_, _, product, _, _, h1, h2, h3, h4⟩ := size_of size
  have quotient : ((width : Int) + 16 - 1).tdiv 16 = a := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have rounded : (a : Int) * 16 = ((a * 16 : Nat) : Int) := by omega
  unfold «sized/2»
  simp [-Int.natCast_mul, show (1 : Int) ≤ width by omega, quotient, product, rounded,
    h1, h2, h3, h4, made]

/-- The two halves of a hash. -/
theorem halves (h : Nat) :
    Erlang.erlang.«band/2» (.integer h) (.integer 536870911) =
      .ok (.integer ((h % 536870912 : Nat) : Int)) ∧
    Erlang.erlang.«bsr/2» (.integer h) (.integer 29) =
      .ok (.integer ((h / 536870912 : Nat) : Int)) := by
  constructor
  · have masked := Erlang.erlang.«band/2_mask» (h : Int) 29 (by omega)
    rw [show (2 ^ 29 - 1 : Int) = 536870911 by decide, show (2 ^ 29 : Int) = 536870912 by decide]
      at masked
    rw [masked]; rfl
  · have shifted := bsr_returns h 29
    rw [show (2 : Nat) ^ 29 = 536870912 by decide] at shifted
    exact shifted

/-- The places of a hash. -/
def hashPlaces (a d h : Nat) : List (Nat × Nat) :=
  places a d (h % 536870912) (h / 536870912)

theorem add_hash_returns {a d h m : Nat} (size : Size a d) (small : h < 2 ^ 58) {w : Bits}
    (good : Good w) :
    «add_hash/3» (sketch a d w) (.integer h) (.integer m) =
      .ok (sketch a d (sum w (counts a (hashPlaces a d h) m))) := by
  obtain ⟨seed, step⟩ := halves h
  have raised := raise_rows_returns size (h / 536870912) m d w (h % 536870912) good
    (Nat.le_refl _) (Nat.mod_lt _ (by decide))
  have small' : (h : Int) < 288230376151711744 := by omega
  unfold «add_hash/3»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, -Int.natCast_emod, -Int.natCast_ediv, size_of size, small', seed, step,
    raised, hashPlaces]

theorem estimate_hash_returns {a d h : Nat} (size : Size a d) (small : h < 2 ^ 58) (w : Bits) :
    «estimate_hash/2» (sketch a d w) (.integer h) =
      .ok (.integer ((least w ((hashPlaces a d h).map (cell a)) full : Nat) : Int)) := by
  obtain ⟨seed, step⟩ := halves h
  have found := lowest_returns size w (h / 536870912) d (h % 536870912) full
    (Nat.le_refl _) (Nat.mod_lt _ (by decide))
  have small' : (h : Int) < 288230376151711744 := by omega
  simp only [Int.cast_ofNat_Int] at found
  unfold «estimate_hash/2»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, -Int.natCast_emod, -Int.natCast_ediv, size_of size, small', seed, step,
    found, hashPlaces, Elixir.Probably.Blocks.«max_word/0»]

/-- The places of an item. -/
noncomputable def itemPlaces (a d : Nat) (item : Term) : List (Nat × Nat) :=
  hashPlaces a d (hash_returns item).choose

/-- The estimate of an item. -/
noncomputable def itemLeast (a d : Nat) (w : Bits) (item : Term) : Nat :=
  least w ((itemPlaces a d item).map (cell a)) full

theorem add_returns {a d m : Nat} (size : Size a d) {w : Bits} (good : Good w) (item : Term) :
    «add/3» (sketch a d w) item (.integer m) =
      .ok (sketch a d (sum w (counts a (itemPlaces a d item) m))) := by
  obtain ⟨hashed, small⟩ := (hash_returns item).choose_spec
  have added := add_hash_returns size small (m := m) good
  unfold itemPlaces «add/3»
  generalize (hash_returns item).choose = h at *
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, hashed, added]

theorem estimate_returns {a d : Nat} (size : Size a d) (w : Bits) (item : Term) :
    «estimate/2» (sketch a d w) item = .ok (.integer ((itemLeast a d w item : Nat) : Int)) := by
  obtain ⟨hashed, small⟩ := (hash_returns item).choose_spec
  have found := estimate_hash_returns size small w
  unfold itemLeast itemPlaces «estimate/2»
  generalize (hash_returns item).choose = h at *
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, hashed, found]

/-- The counters of a list of items. -/
noncomputable def listCounts (a d : Nat) : List Term → Bits
  | [] => noBits
  | item :: items => sum (counts a (itemPlaces a d item) 1) (listCounts a d items)

theorem listCounts_good (a d : Nat) (items : List Term) : Good (listCounts a d items) := by
  cases items with
  | nil => exact noBits_good
  | cons => exact sum_good _ _

theorem listCounts_append (a d : Nat) (left right : List Term) :
    listCounts a d (left ++ right) = sum (listCounts a d left) (listCounts a d right) := by
  induction left with
  | nil => rw [listCounts, sum_comm, sum_none (listCounts_good a d right)]; rfl
  | cons item left ih => simp only [List.cons_append, listCounts, ih, sum_assoc]

theorem add_all_returns {a d : Nat} (size : Size a d) (items : List Term) : ∀ {w : Bits}, Good w →
    «add_all/2» (sketch a d w) (Term.list items) =
      .ok (sketch a d (sum w (listCounts a d items))) := by
  induction items with
  | nil =>
    intro w good
    rw [«add_all/2».eq_def]
    simp only [Term.getMapKeys]
    simp [listCounts, sum_none good]
  | cons item items ih =>
    intro w good
    have one := add_returns size (m := 1) good item
    have rest := ih (sum_good w (counts a (itemPlaces a d item) 1))
    simp only [Int.cast_ofNat_Int] at one
    rw [«add_all/2».eq_def]
    simp only [Term.getMapKeys]
    simp [-Int.natCast_mul, one, rest, listCounts, sum_assoc]

/-! Merging. -/

theorem add_words_returns (n : Nat) : ∀ w v : Block,
    Elixir.Probably.Blocks.«add_words/2» (Term.list (entries n fun j => .integer (w j : Nat)))
        (Term.list (entries n fun j => .integer (v j : Nat))) =
      .ok (Term.list (entries n fun j => .integer (plus (w j) (v j) : Nat))) := by
  induction n with
  | zero => intro w v; rw [Elixir.Probably.Blocks.«add_words/2».eq_def]; simp [entries]
  | succ n ih =>
    intro w v
    have rest := ih (fun j => w (j + 1)) fun j => v (j + 1)
    rw [Elixir.Probably.Blocks.«add_words/2».eq_def]
    simp only [entries, add_word_returns, ok_bind, rest]
    rfl

theorem add_merges : Merges (.atom "add") plus := by
  intro w v
  unfold Elixir.Probably.Blocks.«merge_block/3» block
  simp only [to_list_returns, ok_bind, add_words_returns]
  exact to_tuple_returns _ (by decide)

theorem merge_returns {a d : Nat} (size : Size a d) (w v : Bits) :
    «merge/2» (sketch a d w) (sketch a d v) = .ok (sketch a d (sum w v)) := by
  have merged := BlocksProof.merge_returns add_merges size.blocks w v
  unfold «merge/2»
  simp only [Term.getMapKeys]
  simp [-Int.natCast_mul, size_of size, merged, Erlang.erlang.«and/2»]

end CountMinProof
