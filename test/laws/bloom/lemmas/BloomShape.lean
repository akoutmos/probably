module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Elixir.Probably.Bloom

@[expose] public section

namespace BloomProof
open Lynx Elixir.Probably.Bloom

/-! Plain mathematics: a block is a word for each position, a filter is a block
for each number, and adding or merging is a bitwise "or". -/

abbrev Block := Nat → Nat
abbrev Bits := Nat → Block

def orBlock (a b : Block) : Block := fun j => a j ||| b j
def orBits (a b : Bits) : Bits := fun i => orBlock (a i) (b i)

def noBlock : Block := fun _ => 0
def noBits : Bits := fun _ => noBlock

theorem orBlock_comm (a b : Block) : orBlock a b = orBlock b a := by
  funext j; exact Nat.or_comm _ _
theorem orBlock_assoc (a b c : Block) : orBlock (orBlock a b) c = orBlock a (orBlock b c) := by
  funext j; exact Nat.or_assoc _ _ _
theorem orBlock_self (a : Block) : orBlock a a = a := by funext j; exact Nat.or_self _
theorem orBlock_none (a : Block) : orBlock a noBlock = a := by funext j; exact Nat.or_zero _

theorem orBits_comm (a b : Bits) : orBits a b = orBits b a := by
  funext i; exact orBlock_comm _ _
theorem orBits_assoc (a b c : Bits) : orBits (orBits a b) c = orBits a (orBits b c) := by
  funext i; exact orBlock_assoc _ _ _
theorem orBits_self (a : Bits) : orBits a a = a := by funext i; exact orBlock_self _
theorem orBits_none (a : Bits) : orBits a noBits = a := by funext i; exact orBlock_none _

/-- Bits that are in already change nothing. -/
theorem absorb (a b c : Bits) : orBits (orBits a (orBits b c)) b = orBits a (orBits b c) := by
  rw [orBits_assoc, orBits_comm (orBits b c) b, ← orBits_assoc b b c, orBits_self]

theorem keep {a b : Bits} (has : orBits a b = a) (more : Bits) :
    orBits (orBits a more) b = orBits a more := by
  rw [orBits_assoc, orBits_comm more b, ← orBits_assoc, has]

/-- Replace what a function returns at one place. -/
def update (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else f j

/-! How they are laid out in terms. -/

def tuple (n : Nat) (f : Nat → Term) : Term := .tuple (Array.ofFn (n := n) fun i => f i)

def block (w : Block) : Term := tuple 16 fun j => .integer (w j : Nat)

/-- The `n` blocks from `first` on, below a node with `l` levels under it. -/
def tree (w : Bits) : Nat → Nat → Nat → Term
  | 0, first, n => tuple n fun i => block (w (first + i))
  | l + 1, first, n => tuple ((n - 1) / 2 ^ (5 * (l + 1)) + 1) fun i =>
      tree w l (first + i * 2 ^ (5 * (l + 1)))
        (min (2 ^ (5 * (l + 1))) (n - i * 2 ^ (5 * (l + 1))))

theorem tuple_congr {n : Nat} {f g : Nat → Term} (same : ∀ i < n, f i = g i) :
    tuple n f = tuple n g := by
  simp only [tuple, Term.tuple.injEq]
  apply Array.ext (by simp)
  intro i h _
  simpa using same i (by simpa using h)

theorem element_tuple {n i : Nat} {f : Nat → Term} (within : i < n) :
    Erlang.erlang.«element/2» (.integer (i + 1)) (tuple n f) = .ok (f i) := by
  have positive : (1 : Int) ≤ i + 1 := by omega
  simp [tuple, Erlang.erlang.«element/2», positive, within]

theorem setelement_tuple {n i : Nat} {f : Nat → Term} {v : Term} (within : i < n) :
    Erlang.erlang.«setelement/3» (.integer (i + 1)) (tuple n f) v = .ok (tuple n (update f i v)) := by
  have valid : (1 : Int) ≤ i + 1 ∧ (i : Int) + 1 ≤ n := by omega
  have index : ((i : Int) + 1).toNat - 1 = i := by omega
  simp only [Erlang.erlang.«setelement/3», tuple, Array.size_ofFn, valid, and_self, dite_true, index]
  congr 2
  apply Array.ext (by simp)
  intro j h _
  simp only [Array.getElem_set, Array.getElem_ofFn, update]
  by_cases same : i = j <;> simp [same]
  intro other; exact absurd other.symm same

theorem make_tuple_returns {n : Nat} {v : Term} (small : n ≤ 16777215) :
    Erlang.erlang.«make_tuple/2» (.integer n) v = .ok (tuple n fun _ => v) := by
  simp [tuple, Erlang.erlang.«make_tuple/2», show (n : Int) ≤ 16777215 by omega]
  apply Array.ext <;> simp

/-! Steps of translated functions. -/

/-- One step of a translated function. Rewriting with this leaves the kernel less to
unfold than expanding `bind` does. -/
theorem ok_bind (value : Term) (next : Term → Except Lynx.Exception Term) :
    (Except.ok value >>= next) = next value := by
  simp only [bind, Except.bind]

theorem mask_returns (x : Nat) :
    Erlang.erlang.«band/2» (.integer x) (.integer 31) = .ok (.integer ((x % 32 : Nat) : Int)) := by
  simpa using Erlang.erlang.«band/2_mask» x 5 (by omega)

theorem bsr_returns (x s : Nat) :
    Erlang.erlang.«bsr/2» (.integer x) (.integer s) =
      .ok (.integer ((x / 2 ^ s : Nat) : Int)) := by
  rw [← Nat.shiftRight_eq_div_pow]; rfl

theorem bsl_returns (x s : Nat) :
    Erlang.erlang.«bsl/2» (.integer x) (.integer s) =
      .ok (.integer ((x * 2 ^ s : Nat) : Int)) := by
  rw [← Nat.shiftLeft_eq]; rfl

/-- The number of levels below the root. -/
def level (n : Nat) : Nat :=
  if n ≤ 32 then 0 else if n ≤ 1024 then 1 else if n ≤ 32768 then 2
  else if n ≤ 1048576 then 3 else 4

theorem shift_returns (n : Nat) :
    «shift/1» (.integer n) = .ok (.integer (5 * level n : Nat)) := by
  have a : ((n : Int) ≤ 32) = (n ≤ 32) := by apply propext; omega
  have b : ((n : Int) ≤ 1024) = (n ≤ 1024) := by apply propext; omega
  have c : ((n : Int) ≤ 32768) = (n ≤ 32768) := by apply propext; omega
  have d : ((n : Int) ≤ 1048576) = (n ≤ 1048576) := by apply propext; omega
  unfold «shift/1» level
  simp only [Erlang.erlang.«=</2_integers», a, b, c, d]
  by_cases ha : n ≤ 32
  · simp [ha]
  by_cases hb : n ≤ 1024
  · simp [ha, hb]
  by_cases hc : n ≤ 32768
  · simp [ha, hb, hc]
  by_cases hd : n ≤ 1048576 <;> simp [ha, hb, hc, hd]

theorem level_fits {n : Nat} (most : n ≤ 33554432) : n ≤ 2 ^ (5 * (level n + 1)) := by
  unfold level
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

/-! Whole filters. -/

/-- The struct `%Probably.Bloom{}` of `n` blocks and `k` bits per item. -/
abbrev filter (n k : Nat) (w : Bits) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Probably.Bloom"), (.atom "blocks", .integer n),
    (.atom "hashes", .integer k), (.atom "tree", tree w (level n) 0 n)]

structure Size (n k : Nat) : Prop where
  some : 1 ≤ n
  most : n ≤ 33554432
  one : 1 ≤ k
  many : k ≤ 32

/-! Tuples as lists, which is how merging and checking go through them. -/

/-- The entries of `tuple n f`. -/
def entries : Nat → (Nat → Term) → List Term
  | 0, _ => []
  | n + 1, f => f 0 :: entries n fun i => f (i + 1)

theorem toList_tuple (n : Nat) : ∀ f : Nat → Term,
    (Array.ofFn (n := n) fun i => f i).toList = entries n f := by
  induction n with
  | zero => intro f; simp [entries]
  | succ n ih =>
    intro f
    have rest := ih fun i => f (i + 1)
    simp only [Array.toList_ofFn] at rest ⊢
    rw [List.ofFn_succ, entries, ← rest]
    rfl

theorem to_list_returns (n : Nat) (f : Nat → Term) :
    Erlang.erlang.«tuple_to_list/1» (tuple n f) = .ok (Term.list (entries n f)) := by
  simp only [Erlang.erlang.«tuple_to_list/1», tuple, toList_tuple]

theorem to_tuple_returns {n : Nat} (f : Nat → Term) (small : n < 16777216) :
    Erlang.erlang.«list_to_tuple/1» (Term.list (entries n f)) = .ok (tuple n f) := by
  rw [← toList_tuple]
  simp [Erlang.erlang.«list_to_tuple/1», tuple, small]

theorem children_small {l n : Nat} (most : n ≤ 2 ^ (5 * (l + 2))) :
    (n - 1) / 2 ^ (5 * (l + 1)) + 1 < 16777216 := by
  have wide : 2 ^ (5 * (l + 2)) = 2 ^ (5 * (l + 1)) * 32 := by
    rw [show 5 * (l + 2) = 5 * (l + 1) + 5 by omega, Nat.pow_add]
  have positive := Nat.two_pow_pos (5 * (l + 1))
  have : (n - 1) / 2 ^ (5 * (l + 1)) ≤ 32 := Nat.div_le_of_le_mul (by omega)
  omega

/-- A tree depends only on the blocks in it. -/
theorem tree_same {w v : Bits} (l : Nat) : ∀ first first' n : Nat,
    (∀ b < n, w (first + b) = v (first' + b)) → tree w l first n = tree v l first' n := by
  induction l with
  | zero =>
    intro first first' n same
    simp only [tree]
    exact tuple_congr fun i lt => by rw [same i lt]
  | succ l ih =>
    intro first first' n same
    simp only [tree]
    refine tuple_congr fun i _ => ih _ _ _ fun b lt => ?_
    rw [Nat.add_assoc, Nat.add_assoc]
    exact same _ (by omega)

end BloomProof
