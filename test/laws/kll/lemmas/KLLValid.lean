module

public import KLLShape

@[expose] public section

namespace KLLProof
open Lynx Elixir.Probably.KLL

/-! Whole sketches: valid exactly when they are good. -/

/-- The struct `%Probably.KLL{}`, from any terms. -/
abbrev struct (size total low high over under room levels : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Probably.KLL"), (.atom "size", size),
    (.atom "total", total), (.atom "lowest", low), (.atom "highest", high), (.atom "over", over),
    (.atom "under", under), (.atom "room", room), (.atom "levels", levels)]

/-- What `valid?/1` checks when there are items. The error is at most what the items moved,
because compacting a level moves at least `least size` times its weight. -/
structure Full (size total : Nat) (low high : Term) (over under : Nat) (ls : Levels) : Prop where
  some : 64 ≤ size
  most : size ≤ 65535
  positive : 1 ≤ total
  small : total ≤ 72057594037927935
  lowest : IsItem low
  highest : IsItem high
  topped : Topped ls
  within : Within (Between low high) ls
  weight : weight 1 ls = total
  share : (over + under) * least size ≤ moved 1 0 ls
  room : held ls < limit size ls

/-- A sketch that is empty, or has items. -/
inductive Good : (size total : Nat) → (low high : Term) → (over under : Nat) → Levels → Prop
  | empty {size : Nat} (some : 64 ≤ size) (most : size ≤ 65535) :
    Good size 0 (.atom "nil") (.atom "nil") 0 0 [[]]
  | full {size total over under : Nat} {low high : Term} {ls : Levels}
    (full : Full size total low high over under ls) : Good size total low high over under ls

/-- The struct, with the room that its levels leave. -/
abbrev sketch (size total : Nat) (low high : Term) (over under : Nat) (ls : Levels) : Term :=
  struct (.integer size) (.integer total) low high (.integer over) (.integer under)
    (.integer (limit size ls - held ls)) (enc ls)

/-- What the guards of the second clause check. -/
def fullGuard (size total low high over under room : Term) : Except Exception Term :=
  Except.andAlso (Erlang.erlang.«is_integer/1» size)
    (Except.andAlso (Erlang.erlang.«>=/2» size (.integer 64))
      (Except.andAlso (Erlang.erlang.«=</2» size (.integer 65535))
        (Except.andAlso (Erlang.erlang.«is_integer/1» total)
          (Except.andAlso (Erlang.erlang.«>/2» total (.integer 0))
            (Except.andAlso (Erlang.erlang.«=</2» total (.integer 72057594037927935))
              (Except.andAlso (itemGuard low)
                (Except.andAlso (itemGuard high)
                  (Except.andAlso (Erlang.erlang.«is_integer/1» over)
                    (Except.andAlso (Erlang.erlang.«>=/2» over (.integer 0))
                      (Except.andAlso (Erlang.erlang.«is_integer/1» under)
                        (Except.andAlso (Erlang.erlang.«>=/2» under (.integer 0))
                          (Except.andAlso (Erlang.erlang.«is_integer/1» room)
                            (Erlang.erlang.«>/2» room (.integer 0))))))))))))))

/-- And what is checked after them. -/
def fullBody (size total low high over under room levels : Term) : Except Exception Term :=
  Except.andAlso
    (Except.andAlso
      (Except.andAlso («levels?/3» levels low high) (do
        let all ← «weight/2» levels (.integer 1)
        Erlang.erlang.«==/2» all total) Bool.true) (do
      let off ← Erlang.erlang.«+/2» over under
      let least ← «least/1» size
      let off ← Erlang.erlang.«*/2» off least
      let moved ← «moved/3» levels (.integer 1) (.integer 0)
      Erlang.erlang.«=</2» off moved) Bool.true) (do
    let capacities ← «capacities/2» size levels
    let limit ← «sum/1» capacities
    let held ← «held/1» levels
    let left ← Erlang.erlang.«-/2» limit held
    Erlang.erlang.«==/2» room left) Bool.true

/-- With any total but zero, only the second clause can match. -/
theorem valid_second {size total low high over under room levels : Term}
    (some : total ≠ .integer 0) :
    «valid?/1» (struct size total low high over under room levels) =
      Except.guard (fullGuard size total low high over under room)
        (fun _ => fullBody size total low high over under room levels)
        (fun _ => pure (.atom "false")) := by
  unfold «valid?/1» fullGuard fullBody itemGuard
  simp only [Term.getMapKeys]
  simp
  split
  · exact absurd rfl some
  · rfl

theorem zero_guard (size low high over under room : Term) :
    fullGuard size (.integer 0) low high over under room = .ok Term.false := by
  unfold fullGuard
  cases size with
  | integer n => by_cases some : 64 ≤ n <;> by_cases most : n ≤ 65535 <;> simp [some, most]
  | _ => simp

/-- Whether a term is a size: some number, or not. -/
theorem size_cases (t : Term) :
    (∃ n : Nat, 64 ≤ n ∧ n ≤ 65535 ∧ t = .integer n) ∧
        Except.andAlso (Erlang.erlang.«is_integer/1» t)
          (Except.andAlso (Erlang.erlang.«>=/2» t (.integer 64))
            (Erlang.erlang.«=</2» t (.integer 65535))) = .ok (.atom "true") ∨
      Except.andAlso (Erlang.erlang.«is_integer/1» t)
        (Except.andAlso (Erlang.erlang.«>=/2» t (.integer 64))
          (Erlang.erlang.«=</2» t (.integer 65535))) = .ok (.atom "false") := by
  cases t with
  | integer n =>
    by_cases some : 64 ≤ n
    · by_cases most : n ≤ 65535
      · refine .inl ⟨⟨n.toNat, by omega, by omega, ?_⟩, by simp [some, most]⟩
        rw [Int.toNat_of_nonneg (by omega)]
      · exact .inr (by simp [some, most])
    · exact .inr (by simp [some])
  | _ => exact .inr rfl

/-- An empty sketch must be like a new one. -/
theorem valid_zero (size low high over under room levels : Term) :
    ((∃ n : Nat, 64 ≤ n ∧ n ≤ 65535 ∧ size = .integer n ∧ room = .integer n) ∧
      low = .atom "nil" ∧ high = .atom "nil" ∧ over = .integer 0 ∧ under = .integer 0 ∧
      levels = enc [[]] ∧
      «valid?/1» (struct size (.integer 0) low high over under room levels) = .ok Term.true) ∨
    «valid?/1» (struct size (.integer 0) low high over under room levels) = .ok Term.false := by
  have zero := zero_guard size low high over under room
  unfold fullGuard itemGuard at zero
  unfold «valid?/1»
  simp only [Term.getMapKeys]
  simp at zero ⊢
  split
  · rename_i room size _ _ _ _ _ _ _ _ _ _ _
    have no : Erlang.erlang.«=:=/2» (.atom "false") (.atom "true") = .ok (.atom "false") := by
      simp [Erlang.erlang.«=:=/2»]
    have equal : Erlang.erlang.«=:=/2» size room = .ok (.atom "true") ∨
        Erlang.erlang.«=:=/2» size room = .ok (.atom "false") := by
      simp only [Erlang.erlang.«=:=/2»]; split <;> simp
    rcases size_cases room with ⟨⟨n, some, most, rfl⟩, _⟩ | failed
    · have low : (64 : Int) ≤ n := by omega
      have high : (n : Int) ≤ 65535 := by omega
      rcases equal with same | other
      · have : size = .integer n := by
          simp only [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide] at same
          simpa using same
        subst this
        exact .inl ⟨⟨n, some, most, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
          by simp [low, high, Erlang.erlang.«and/2»]⟩
      · exact .inr (by simp [low, high, other, zero, Erlang.erlang.«and/2»])
    · rcases equal with same | other
      · exact .inr (by simp [failed, same, no, zero, Erlang.erlang.«and/2»])
      · exact .inr (by simp [failed, other, no, zero, Erlang.erlang.«and/2»])
  · exact .inr (by simp [zero])

theorem full_body {size total over under : Nat} {low high : Term} {room : Int} {ls : Levels}
    (roomed : room = (limit size ls : Int) - held ls) :
    ((Topped ls ∧ Within (Between low high) ls) ∧ weight 1 ls = total ∧
      (over + under) * least size ≤ moved 1 0 ls) ∧
        fullBody (.integer size) (.integer total) low high (.integer over) (.integer under)
          (.integer room) (enc ls) = .ok Term.true ∨
    ¬ ((Topped ls ∧ Within (Between low high) ls) ∧ weight 1 ls = total ∧
      (over + under) * least size ≤ moved 1 0 ls) ∧
        fullBody (.integer size) (.integer total) low high (.integer over) (.integer under)
          (.integer room) (enc ls) = .ok Term.false := by
  have all := weight_returns ls 1
  have moves := moved_returns ls 1 0
  simp only [Int.cast_ofNat_Int] at all moves
  have product : ((over : Int) + under) * least size = (((over + under) * least size : Nat) : Int) := by
    rw [Int.natCast_mul]; rfl
  unfold fullBody
  simp only [all, moves, least_returns, capacities_returns, sum_returns, held_returns, ok_bind,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«*/2_integers», Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«=</2_integers», product]
  rcases levels_returns low high ls with ⟨fine, returned⟩ | ⟨bad, returned⟩
  · by_cases same : weight 1 ls = total
    · by_cases share : (over + under) * least size ≤ moved 1 0 ls
      · refine .inl ⟨⟨fine, same, share⟩, ?_⟩
        have share' : (((over + under) * least size : Nat) : Int) ≤ (moved 1 0 ls : Nat) := by omega
        have roomed' : room = (((capacities size ls).sum : Nat) : Int) - held ls := roomed
        simp [-Int.natCast_mul, -Int.natCast_add, returned, same, share', ← roomed']
      · refine .inr ⟨fun good => share good.2.2, ?_⟩
        have share' : ¬ (((over + under) * least size : Nat) : Int) ≤ (moved 1 0 ls : Nat) := by omega
        simp [-Int.natCast_mul, -Int.natCast_add, returned, same, share']
    · refine .inr ⟨fun good => same good.2.1, ?_⟩
      have same' : ¬ ((weight 1 ls : Nat) : Int) = total := by omega
      simp [returned, same']
  · exact .inr ⟨fun good => bad good.1, by simp [returned]⟩

theorem full_guard {size total over under : Nat} {low high : Term} {room : Int}
    (some : 64 ≤ size) (most : size ≤ 65535) (positive : 1 ≤ total)
    (small : total ≤ 72057594037927935) (lowest : IsItem low) (highest : IsItem high)
    (more : 0 < room) :
    fullGuard (.integer size) (.integer total) low high (.integer over) (.integer under)
      (.integer room) = .ok Term.true := by
  unfold fullGuard
  simp [show (64 : Int) ≤ size by omega, show (size : Int) ≤ 65535 by omega,
    show total ≠ 0 by omega, show (total : Int) ≤ 72057594037927935 by omega,
    guard_of_item lowest, guard_of_item highest, more]

theorem valid_of_good {size total over under : Nat} {low high : Term} {ls : Levels}
    (good : Good size total low high over under ls) :
    «valid?/1» (sketch size total low high over under ls) = .ok Term.true := by
  cases good with
  | empty some most =>
    have room : (limit size [[]] : Int) - held [[]] = size := by
      simp [limit, capacities, shrink, held]
    have low' : (64 : Int) ≤ size := by omega
    have high' : (size : Int) ≤ 65535 := by omega
    rw [sketch, room]
    rcases valid_zero (.integer size) (.atom "nil") (.atom "nil") (.integer 0) (.integer 0)
      (.integer size) (enc [[]]) with ⟨_, _, _, _, _, _, valid⟩ | no
    · exact valid
    · unfold «valid?/1»
      simp only [Term.getMapKeys]
      simp [enc, Term.list, low', high', Erlang.erlang.«and/2»]
  | full full =>
    have nonzero : (Term.integer total) ≠ .integer 0 := by
      intro same; injection same with same; have := full.positive; omega
    have room := full.room
    rw [valid_second nonzero, full_guard full.some full.most full.positive full.small full.lowest
      full.highest (by omega)]
    rcases full_body (size := size) (total := total) (over := over) (under := under) (low := low)
      (high := high) (ls := ls) rfl with ⟨_, body⟩ | ⟨bad, _⟩
    · exact body
    · exact absurd ⟨⟨full.topped, full.within⟩, full.weight, full.share⟩ bad

/-! The other way around: whatever terms are valid, they are those of a good sketch. -/

theorem guard_true {check : Except Exception Term} {body other : Unit → Except Exception Term}
    (no : other () ≠ .ok Term.true) (returned : Except.guard check body other = .ok Term.true) :
    check = .ok Term.true ∧ body () = .ok Term.true := by
  cases check with
  | error e => cases e <;> first | exact absurd returned no | simp at returned
  | ok value =>
    rw [Except.guard_ok] at returned
    split at returned
    · exact ⟨rfl, returned⟩
    · exact absurd returned no

theorem items_shape (low high items : Term) : «items?/3» items low high = .ok Term.true →
    ∃ l, items = Term.list l := by
  induction items with
  | cons head tail _ ih =>
    intro valid
    rw [«items?/3».eq_def] at valid
    simp only at valid
    obtain ⟨_, rest⟩ := guard_true (by simp [pure, Except.pure]) valid
    obtain ⟨l, rfl⟩ := ih rest
    exact ⟨head :: l, rfl⟩
  | nil => exact fun _ => ⟨[], rfl⟩
  | _ => intro valid; rw [«items?/3».eq_def] at valid; simp [pure, Except.pure] at valid

theorem levels_shape (low high levels : Term) : «levels?/3» levels low high = .ok Term.true →
    ∃ ls, levels = enc ls := by
  induction levels with
  | cons head tail _ ih =>
    intro valid
    rw [«levels?/3».eq_def] at valid
    split at valid
    · rename_i same
      injection same with first rest
      subst first rest
      obtain ⟨l, same⟩ := items_shape _ _ _ valid
      exact ⟨[l], by rw [same]; rfl⟩
    · rename_i same
      injection same with first rest
      subst first rest
      obtain ⟨first, rest⟩ := (Except.andAlso_eq_true _ _ _).mp valid
      obtain ⟨l, rfl⟩ := items_shape _ _ _ first
      obtain ⟨ls, rfl⟩ := ih rest
      exact ⟨l :: ls, rfl⟩
    · simp [pure, Except.pure] at valid
  | _ => intro valid; rw [«levels?/3».eq_def] at valid; simp [pure, Except.pure] at valid

theorem natural_of {t : Term} (whole : Erlang.erlang.«is_integer/1» t = .ok Term.true)
    (low : Erlang.erlang.«>=/2» t (.integer 0) = .ok Term.true) : ∃ n : Nat, t = .integer n := by
  cases t <;> simp [Erlang.erlang.«is_integer/1»] at whole
  rename_i n
  have : 0 ≤ n := by apply Classical.byContradiction; intro no; simp [no] at low
  exact ⟨n.toNat, by rw [Int.toNat_of_nonneg this]⟩

theorem good_of_valid {size total low high over under room levels : Term}
    (valid : «valid?/1» (struct size total low high over under room levels) = .ok Term.true) :
    ∃ (n t o u : Nat) (ls : Levels), size = .integer n ∧ total = .integer t ∧
      over = .integer o ∧ under = .integer u ∧ room = .integer (limit n ls - held ls) ∧
      levels = enc ls ∧ Good n t low high o u ls := by
  by_cases zero : total = .integer 0
  · subst zero
    rcases valid_zero size low high over under room levels with
      ⟨⟨n, some, most, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, _⟩ | no
    · refine ⟨n, 0, 0, 0, [[]], rfl, rfl, rfl, rfl, ?_, rfl, .empty some most⟩
      simp [limit, capacities, shrink, held]
    · rw [no] at valid; simp at valid
  · rw [valid_second zero] at valid
    obtain ⟨passed, body⟩ := guard_true (by simp [pure, Except.pure]) valid
    unfold fullGuard at passed
    simp only [Term.true, Except.andAlso_eq_true] at passed
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := passed
    obtain ⟨n, some, most, rfl⟩ : ∃ n : Nat, 64 ≤ n ∧ n ≤ 65535 ∧ size = .integer n := by
      rcases size_cases size with ⟨found, _⟩ | no
      · exact found
      · rw [p1, p2, p3] at no; simp at no
    obtain ⟨t, positive, small, rfl⟩ : ∃ t : Nat, 1 ≤ t ∧ t ≤ 72057594037927935 ∧
        total = .integer t := by
      cases total <;> simp [Erlang.erlang.«is_integer/1»] at p4
      rename_i t
      have above : 0 < t := by apply Classical.byContradiction; intro no; simp [no] at p5
      have under : t ≤ 72057594037927935 := by
        apply Classical.byContradiction; intro no; simp [no] at p6
      exact ⟨t.toNat, by omega, by omega, by rw [Int.toNat_of_nonneg (by omega)]⟩
    obtain ⟨o, rfl⟩ := natural_of p9 p10
    obtain ⟨u, rfl⟩ := natural_of p11 p12
    obtain ⟨r, more, rfl⟩ : ∃ r : Int, 0 < r ∧ room = .integer r := by
      cases room <;> simp [Erlang.erlang.«is_integer/1»] at p13
      rename_i r
      exact ⟨r, by apply Classical.byContradiction; intro no; simp [no] at p14, rfl⟩
    have checked := body
    unfold fullBody at checked
    simp only [Term.true, Except.andAlso_eq_true] at checked
    obtain ⟨⟨⟨fine, _⟩, _⟩, roomed⟩ := checked
    obtain ⟨ls, rfl⟩ := levels_shape _ _ _ fine
    have left : r = (limit n ls : Int) - held ls := by
      simp only [capacities_returns, sum_returns, held_returns, ok_bind,
        Erlang.erlang.«-/2_integers»] at roomed
      apply Classical.byContradiction
      intro no
      have no' : ¬ r = (((capacities n ls).sum : Nat) : Int) - held ls := no
      simp [no'] at roomed
    refine ⟨n, t, o, u, ls, rfl, rfl, rfl, rfl, by rw [left], rfl, .full ?_⟩
    rcases full_body (size := n) (total := t) (over := o) (under := u) (low := low)
      (high := high) (ls := ls) left with ⟨⟨⟨topped, within⟩, weight, share⟩, _⟩ | ⟨_, no⟩
    · exact ⟨some, most, positive, small, item_of_guard p7, item_of_guard p8, topped, within,
        weight, share, by omega⟩
    · rw [no] at body; simp at body

theorem list_inj {l k : List Term} (same : Term.list l = Term.list k) : l = k := by
  induction l generalizing k with
  | nil => cases k <;> first | rfl | cases same
  | cons x l ih =>
    cases k with
    | nil => cases same
    | cons y k => injection same with first rest; rw [first, ih rest]

theorem enc_inj {ls ks : Levels} (same : enc ls = enc ks) : ls = ks := by
  have same := list_inj same
  exact List.map_inj_right (fun _ _ equal => list_inj equal) |>.mp same

theorem guard_either (size total : Nat) (low high : Term) (over under : Nat) (room : Int) :
    fullGuard (.integer size) (.integer total) low high (.integer over) (.integer under)
        (.integer room) = .ok Term.true ∨
      fullGuard (.integer size) (.integer total) low high (.integer over) (.integer under)
        (.integer room) = .ok Term.false := by
  unfold fullGuard
  by_cases some : (64 : Int) ≤ size
  case neg => exact .inr (by simp [some])
  by_cases most : (size : Int) ≤ 65535
  case neg => exact .inr (by simp [some, most])
  by_cases positive : total = 0
  case pos => exact .inr (by simp [some, most, positive])
  by_cases small : (total : Int) ≤ 72057594037927935
  case neg => exact .inr (by simp [some, most, small])
  rcases item_cases low with ⟨_, isLow⟩ | ⟨_, notLow⟩
  case inr => exact .inr (by simp [some, most, small, notLow])
  rcases item_cases high with ⟨_, isHigh⟩ | ⟨_, notHigh⟩
  case inr => exact .inr (by simp [some, most, small, isLow, notHigh])
  by_cases more : 0 < room
  · exact .inl (by simp [some, most, positive, small, isLow, isHigh, more])
  · exact .inr (by simp [some, most, small, isLow, isHigh, more])

/-- With numbers where numbers belong, checking a sketch gives an answer. -/
theorem valid_either (size total : Nat) (low high : Term) (over under : Nat) (ls : Levels) :
    (Good size total low high over under ls ∧
      «valid?/1» (sketch size total low high over under ls) = .ok Term.true) ∨
    (¬ Good size total low high over under ls ∧
      «valid?/1» (sketch size total low high over under ls) = .ok Term.false) := by
  by_cases good : Good size total low high over under ls
  · exact .inl ⟨good, valid_of_good good⟩
  refine .inr ⟨good, ?_⟩
  have never : «valid?/1» (sketch size total low high over under ls) ≠ .ok Term.true := by
    intro valid
    obtain ⟨n, t, o, u, ks, s1, s2, s3, s4, _, s6, found⟩ := good_of_valid valid
    injection s1 with s1; injection s2 with s2; injection s3 with s3; injection s4 with s4
    have levels : ls = ks := enc_inj s6
    obtain rfl : size = n := by omega
    obtain rfl : total = t := by omega
    obtain rfl : over = o := by omega
    obtain rfl : under = u := by omega
    subst levels
    exact good found
  by_cases zero : total = 0
  · subst zero
    rcases valid_zero (.integer size) low high (.integer over) (.integer under)
      (.integer (limit size ls - held ls)) (enc ls) with ⟨_, _, _, _, _, _, yes⟩ | no
    · exact absurd yes never
    · exact no
  · have nonzero : (Term.integer total) ≠ .integer 0 := by
      intro same; injection same with same; omega
    rw [sketch, valid_second nonzero] at never ⊢
    rcases guard_either size total low high over under (limit size ls - held ls) with yes | no
    · rw [yes] at never ⊢
      rcases full_body (size := size) (total := total) (over := over) (under := under)
        (low := low) (high := high) (ls := ls) rfl with ⟨_, body⟩ | ⟨_, body⟩
      · exact absurd body never
      · exact body
    · rw [no]; rfl

end KLLProof
