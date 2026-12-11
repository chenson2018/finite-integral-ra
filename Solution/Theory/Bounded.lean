/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.CycleCode

/-!
# Refutations of boards by replayed propositional proofs

Some algebras have only finite representations, and in each of them a point has a neighbourhood
of bounded size and of known shape. Such a neighbourhood is described by a *board*: `n` names
`0, …, n - 1` that cover the whole representation (two names may denote the same point), for
each ordered pair of names a set of atoms that may label it, and, for some names `x` and atoms
`a`, a *star*: a set of names that contains a name of every `a`-neighbour of `x`. A *model* of a
board (`Board.Model`) is a representation of a coded atom structure `C` together with such a
naming. This file proves that a board has no model when a propositional proof says so.

The propositional variables say that the pair of names `x ≤ y` has the atom `c`
(`Board.var`). Every clause of the proof is stored as a list of literals packed into one
number (`clauseOf`), and the clauses form a binary tree (`Bank`) that is read by the bits of the
index. A clause is either an *input*, justified by a rule (`Rule`) that the representation
satisfies: every pair has an atom (`cover`), at most one (`distinct`), triangles are cycles
(`triangle`), cycles have witnesses among the names (`witness`) or among the names of a star
(`named`); or it is *learned*, justified by reverse unit propagation along a list of earlier
clauses (`rup`): assuming that all its literals are false, each listed clause in turn has all
literals but one false, which is then true, and the last one has all literals false. The proof
ends with the empty clause. Unit propagation is done on the sets of true and false variables as
two numbers, so the kernel needs a handful of operations on numbers per listed clause.

The clauses are checked in consecutive ranges, by separate theorems (`partOk`,
`Board.Good.extend`), so that long proofs can be checked in parallel; `Board.false_of_parts`
assembles them. The decoding of the packed numbers needs no proof of correctness: whatever
clause or list of indices a number decodes to is what is checked.

The method and the boards of $2963_{3013}$ and $2997_{3013}$ are due to another agent, whose
proofs replayed the solver's unit propagations as proof terms.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

/-- A network of one code is a network of a code with the same number of atoms and the same
cycles. -/
def CycleCode.Rep.recode {C D : CycleCode} {X : Type*} (hk : C.k = D.k) (hm : C.mask = D.mask)
    (R : C.Rep X) : D.Rep X where
  L := R.L
  lt x y := hk ▸ R.lt x y
  eq_zero_iff := R.eq_zero_iff
  cyc x y z := by
    have h := R.cyc x y z
    unfold CycleCode.cyc at h ⊢
    rwa [← hk, ← hm]
  wit x y a b ha hb h := by
    unfold CycleCode.cyc at h
    exact R.wit x y a b (hk ▸ ha) (hk ▸ hb) (by unfold CycleCode.cyc; rwa [hk, hm])

namespace Bounded

/-! ### Clauses as pairs of sets of variables -/

/-- A clause: the variables of its positive literals and those of its negative literals. -/
structure Clause where
  /-- The variables that occur positively, as the bits of a number. -/
  pos : ℕ
  /-- The variables that occur negatively, as the bits of a number. -/
  neg : ℕ
  deriving DecidableEq

/-- A clause is true for a valuation `V` of the variables. -/
def Valid (V : ℕ → Prop) (c : Clause) : Prop :=
  (∃ i, c.pos.testBit i = true ∧ V i) ∨ (∃ i, c.neg.testBit i = true ∧ ¬V i)

/-- The empty clause is false. -/
theorem not_valid_empty {V : ℕ → Prop} : ¬Valid V ⟨0, 0⟩ := by
  simp [Valid]

/-- Add the literal `l` to a clause: the variable `l / 2`, positive when `l` is even. The
literal `0` stands for no literal, so that the empty clause is packed as `0`. -/
def addLit (c : Clause) (l : ℕ) : Clause :=
  cond (Nat.beq l 0) c <|
  cond (Nat.beq (Nat.land l 1) 0) ⟨Nat.lor c.pos (Nat.shiftLeft 1 (Nat.shiftRight l 1)), c.neg⟩
    ⟨c.pos, Nat.lor c.neg (Nat.shiftLeft 1 (Nat.shiftRight l 1))⟩

/-- Pass the value of `v` to `k`. The kernel evaluates arguments lazily, so a number that is
passed on through many steps would grow into a large term; matching on it makes the kernel
evaluate it first. -/
def force {α : Sort*} (v : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) v

theorem force_eq {α : Sort*} (v : ℕ) (k : ℕ → α) : force v k = k v := by
  cases v <;> rfl

/-- Pass a clause to `k` after evaluating both its numbers. -/
def forceClause {α : Sort*} (c : Clause) (k : Clause → α) : α :=
  force c.pos fun p => force c.neg fun q => k ⟨p, q⟩

/-- The clause of the literals packed in fields of `w` bits of the number `e`, from the lowest
field up. The recursion runs on `e` itself, which bounds the number of fields, and stops when no
field is left (`Nat.log2` is not computed quickly by the kernel). -/
def clauseOf (w e : ℕ) : Clause :=
  Nat.rec (motive := fun _ => ℕ → Clause → Clause) (fun _ c => c)
    (fun _ k e c => cond (Nat.beq e 0) c <| force (Nat.shiftRight e w) fun e' =>
      forceClause (addLit c (Nat.land e (Nat.sub (Nat.shiftLeft 1 w) 1))) (k e'))
    e e ⟨0, 0⟩

/-- A binary tree of values, read by the bits of the index from the lowest. -/
inductive Bank (α : Type) where
  /-- A single value. -/
  | leaf (val : α)
  /-- The values of even indices on the left, of odd indices on the right. -/
  | fork (left right : Bank α)

/-- The number with the base `2 ^ 64` digits `l`, least significant first; numbers too long for a
line of the source are written so. -/
def words (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ acc => Nat.lor x (Nat.shiftLeft acc 64)) l

/-- Reading a tree, by structural recursion. -/
def Bank.execRead {α : Type} : Bank α → ℕ → α
  | .leaf v, _ => v
  | .fork l r, i => if i % 2 = 0 then l.execRead (i / 2) else r.execRead (i / 2)

/-- Reading a tree, by its recursor, which the kernel reduces quickly. -/
@[implemented_by Bank.execRead]
def Bank.read {α : Type} (t : Bank α) : ℕ → α :=
  Bank.rec (motive := fun _ => ℕ → α) (fun v _ => v)
    (fun _ _ left right i => cond (Nat.beq (Nat.land i 1) 0) (left (Nat.shiftRight i 1))
      (right (Nat.shiftRight i 1))) t

/-! ### Unit propagation -/

/-- The bits of `x` that are not bits of `y`. -/
def minus (x y : ℕ) : ℕ := Nat.xor x (Nat.land x y)

theorem testBit_minus (x y i : ℕ) :
    (minus x y).testBit i = (x.testBit i && !y.testBit i) := by
  unfold minus
  change (x ^^^ (x &&& y)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

theorem eq_zero_of_beq {x : ℕ} (h : Nat.beq x 0 = true) (i : ℕ) : x.testBit i = false := by
  rw [Nat.eq_of_beq_eq_true h, Nat.zero_testBit]

/-- The highest bit of a number below `2 ^ 65536`, by binary search with shifts (the kernel
does not compute `Nat.log2` quickly). Only its use in `single` matters, and there any value is
sound. -/
def msb (x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun p => p)
    (fun k ih p => ih (cond (Nat.beq (Nat.shiftRight x (Nat.add p (Nat.shiftLeft 1 k))) 0) p
      (Nat.add p (Nat.shiftLeft 1 k)))) 16 0

/-- `x` is the single bit `msb x`. -/
def single (x : ℕ) : Bool := Nat.beq x (Nat.shiftLeft 1 (msb x))

theorem eq_of_single {x : ℕ} (h : single x = true) {i j : ℕ} (hi : x.testBit i = true)
    (hj : x.testBit j = true) : i = j := by
  have e : x = 1 <<< msb x := Nat.eq_of_beq_eq_true h
  rw [e, Nat.one_shiftLeft, Nat.testBit_two_pow] at hi hj
  exact (of_decide_eq_true hi).symm.trans (of_decide_eq_true hj)

/-- A valuation agrees with the sets `tp` of true and `tn` of false variables. -/
def Agrees (V : ℕ → Prop) (tp tn : ℕ) : Prop :=
  (∀ i, tp.testBit i = true → V i) ∧ ∀ i, tn.testBit i = true → ¬V i

/-- One step of unit propagation with the clause `d`: if all its literals are false, the
check succeeds; if all but one are, the remaining literal becomes true and `k` goes on. -/
def step (d : Clause) (k : ℕ → ℕ → Bool) (tp tn : ℕ) : Bool :=
  let fp := minus d.pos tn
  let fn := minus d.neg tp
  cond (Nat.beq fp 0)
    (cond (Nat.beq fn 0) true (cond (single fn) (force (Nat.lor tn fn) (k tp)) false))
    (cond (Nat.beq fn 0) (cond (single fp) (force (Nat.lor tp fp) fun v => k v tn) false)
      false)

theorem step_sound {V : ℕ → Prop} {d : Clause} {k : ℕ → ℕ → Bool} {tp tn : ℕ}
    (hd : Valid V d) (ha : Agrees V tp tn) (h : step d k tp tn = true)
    (hk : ∀ tp' tn', Agrees V tp' tn' → k tp' tn' = true → False) : False := by
  -- the literals of `d` outside `fp` and `fn` are false
  have outP (i : ℕ) (hi : d.pos.testBit i = true) (hv : V i) :
      (minus d.pos tn).testBit i = true := by
    rw [testBit_minus, hi]
    cases e : tn.testBit i
    · rfl
    · exact absurd hv (ha.2 i e)
  have outN (i : ℕ) (hi : d.neg.testBit i = true) (hv : ¬V i) :
      (minus d.neg tp).testBit i = true := by
    rw [testBit_minus, hi]
    cases e : tp.testBit i
    · rfl
    · exact absurd (ha.1 i e) hv
  unfold step at h
  dsimp only at h
  cases p0 : Nat.beq (minus d.pos tn) 0 <;> cases n0 : Nat.beq (minus d.neg tp) 0 <;>
    simp only [p0, n0, Bool.cond_true, Bool.cond_false] at h
  case false.false => exact Bool.false_ne_true h
  case false.true =>
    -- `fp` is a single bit, which is the only literal that can be true
    revert h
    cases s : single (minus d.pos tn)
    · simp
    intro h
    rw [force_eq] at h
    refine hk _ _ ⟨fun i hi => ?_, ha.2⟩ h
    change ((_ : ℕ) ||| _).testBit i = true at hi
    rw [Nat.testBit_or] at hi
    rcases Bool.or_eq_true_iff.mp hi with hi | hi
    · exact ha.1 i hi
    · rcases hd with ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩
      · rw [eq_of_single s hi (outP j hj hv)]
        exact hv
      · exact absurd (outN j hj hv) (by rw [eq_zero_of_beq n0]; simp)
  case true.false =>
    -- `fn` is a single bit, which is the only literal that can be true
    revert h
    cases s : single (minus d.neg tp)
    · simp
    intro h
    rw [force_eq] at h
    refine hk _ _ ⟨ha.1, fun i hi hv => ?_⟩ h
    change ((_ : ℕ) ||| _).testBit i = true at hi
    rw [Nat.testBit_or] at hi
    rcases Bool.or_eq_true_iff.mp hi with hi | hi
    · exact ha.2 i hi hv
    · rcases hd with ⟨j, hj, hw⟩ | ⟨j, hj, hw⟩
      · exact absurd (outP j hj hw) (by rw [eq_zero_of_beq p0]; simp)
      · rw [eq_of_single s hi (outN j hj hw)] at hv
        exact hw hv
  case true.true =>
    -- all literals are false
    rcases hd with ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩
    · exact absurd (outP j hj hv) (by rw [eq_zero_of_beq p0]; simp)
    · exact absurd (outN j hj hv) (by rw [eq_zero_of_beq n0]; simp)

/-- Unit propagation along the clauses `i - d` for the distances `d` packed in fields of `w`
bits of `e`, from the lowest field; a distance must be positive. The recursion runs on a bound
`n` of the number of fields. -/
def rup (get : ℕ → Clause) (i w : ℕ) (n : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false)
    (fun _ k e tp tn => cond (Nat.beq e 0) false <|
      let h := Nat.sub i (Nat.land e (Nat.sub (Nat.shiftLeft 1 w) 1))
      cond (Nat.blt h i)
        (step (get h) (fun a b => force (Nat.shiftRight e w) fun e' => k e' a b) tp tn) false) n

theorem rup_sound {V : ℕ → Prop} {get : ℕ → Clause} {i w : ℕ}
    (before : ∀ j, j < i → Valid V (get j)) (n : ℕ) :
    ∀ e tp tn, Agrees V tp tn → rup get i w n e tp tn = true → False := by
  induction n with
  | zero => intro e tp tn _ h; exact Bool.false_ne_true h
  | succ n ih =>
    intro e tp tn ha h
    change cond _ _ _ = true at h
    cases e0 : Nat.beq e 0 <;> simp only [e0, Bool.cond_false, Bool.cond_true] at h
    case true => exact Bool.false_ne_true h
    change cond _ _ _ = true at h
    cases lt : Nat.blt (Nat.sub i (Nat.land e (Nat.sub (Nat.shiftLeft 1 w) 1))) i <;>
      simp only [lt, Bool.cond_false, Bool.cond_true] at h
    · exact Bool.false_ne_true h
    · exact step_sound (before _ (by simpa using lt)) ha h
        (fun _ _ a k => ih _ _ _ a (by rwa [force_eq] at k))

/-- The learned clause `i` follows by unit propagation along the clauses packed in `e`. -/
def learnedOk (get : ℕ → Clause) (i w e : ℕ) : Bool :=
  rup get i w e e (get i).neg (get i).pos

theorem valid_of_learnedOk {V : ℕ → Prop} {get : ℕ → Clause} {i w e : ℕ}
    (before : ∀ j, j < i → Valid V (get j)) (h : learnedOk get i w e = true) :
    Valid V (get i) := by
  by_contra hv
  refine rup_sound before _ _ _ _ ⟨fun j hj => ?_, fun j hj hj' => ?_⟩ h
  · by_contra hn; exact hv (.inr ⟨j, hj, hn⟩)
  · exact hv (.inl ⟨j, hj, hj'⟩)

/-! ### Boards and their models -/

/-- A board: `n` names, the atoms allowed on each ordered pair of names, and stars. -/
structure Board where
  /-- The number of names. -/
  n : ℕ
  /-- Bit `k * (x * n + y) + c` is set when the atom `c` may label the pair `(x, y)`. -/
  cells : ℕ
  /-- Bit `(k * x + a) * n + z` is set when `z` names an `a`-neighbour of `x`; when one is
  set for `x` and `a`, these names name all of them. -/
  stars : ℕ

namespace Board

variable (C : CycleCode) (B : Board)

/-- The atom `c` may label the pair `(x, y)`. -/
def allowed (x y c : ℕ) : Bool := B.cells.testBit (C.k * (x * B.n + y) + c)

/-- The name `z` is in the star of `x` and `a`. -/
def member (x a z : ℕ) : Bool := B.stars.testBit ((C.k * x + a) * B.n + z)

/-- The variable saying that the pair of names `{x, y}` is labelled `c`. -/
def var (x y c : ℕ) : ℕ := C.k * (min x y * B.n + max x y) + c

/-- A model of a board in a representation `R`: a naming of all points by the names of the
board, under which every pair has an allowed atom and every star is complete. The atoms are
symmetric. -/
structure Model {X : Type*} (R : C.Rep X) where
  /-- The point of a name. -/
  name : ℕ → X
  covers (t : X) : ∃ z, z < B.n ∧ name z = t
  fits (x y : ℕ) : x < B.n → y < B.n → B.allowed C x y (R.L (name x) (name y)) = true
  symm (s t : X) : R.L s t = R.L t s
  complete (x a : ℕ) : x < B.n → a < C.k → (∃ j, j < B.n ∧ B.member C x a j = true) →
    ∀ t, R.L (name x) t = a → ∃ z, z < B.n ∧ B.member C x a z = true ∧ name z = t

variable {C B}

/-- The valuation of the variables given by a model. -/
def Model.value {X : Type*} {R : C.Rep X} (M : B.Model C R) (j : ℕ) : Prop :=
  R.L (M.name (j / C.k / B.n)) (M.name (j / C.k % B.n)) = j % C.k

theorem Model.value_var {X : Type*} {R : C.Rep X} (M : B.Model C R) {x y c : ℕ}
    (hx : x < B.n) (hy : y < B.n) (hc : c < C.k) :
    M.value (B.var C x y c) ↔ R.L (M.name x) (M.name y) = c := by
  have m : max x y < B.n := max_lt hx hy
  have k0 : 0 < C.k := by omega
  have n0 : 0 < B.n := by omega
  rw [Model.value, Board.var, Nat.mul_add_div k0, Nat.div_eq_of_lt hc, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mul_comm (min x y) B.n, Nat.mul_add_div n0,
    Nat.div_eq_of_lt m, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt m]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, M.symm (M.name y) (M.name x)]

end Board

/-! ### Input rules -/

/-- `f` holds for all numbers below `n`. -/
def allN (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i done => Bool.and done (f i)) n

theorem allN_ok {f : ℕ → Bool} {n : ℕ} (h : allN n f = true) {i : ℕ} (lt : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (_ && f n) = true at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
    · exact ih h.1 l
    · exact h.2

/-- The rule of an input clause. -/
inductive Rule where
  /-- The pair `(x, y)` has an atom: the clause has all allowed atoms of the pair. -/
  | cover (x y : ℕ)
  /-- The pair `(x, y)` has not both atoms `a ≠ b`. -/
  | distinct (x y a b : ℕ)
  /-- The labels `a` of `(x, y)`, `b` of `(y, z)` and `c` of `(x, z)` do not form a cycle. -/
  | triangle (x y z a b c : ℕ)
  /-- The cycle `(a, b, c)` on a pair `(x, y)` labelled `c` has a witness among the names. -/
  | witness (x y a b c : ℕ)
  /-- The cycle `(a, b, c)` on a pair `(x, y)` labelled `c` has a witness in the star of `x`
  and `a`. -/
  | named (x y a b c : ℕ)

section Rules

variable (C : CycleCode) (B : Board)

/-- The clause `g` holds when `(x, y)` is labelled `c`: it contains that literal, or the atom is
not allowed. -/
def hasPos (g : Clause) (x y c : ℕ) : Bool :=
  !B.allowed C x y c || g.pos.testBit (B.var C x y c)

/-- The clause `g` holds when `(x, y)` is not labelled `c`: it contains that literal, or `c` is
the only allowed atom of the pair. -/
def hasNeg (g : Clause) (x y c : ℕ) : Bool :=
  allN C.k (fun d => Nat.beq d c || !B.allowed C x y d) || g.neg.testBit (B.var C x y c)

/-- The clause `g` follows from the rule `r`. -/
def ruleOk (g : Clause) : Rule → Bool
  | .cover x y => decide (x < B.n ∧ y < B.n) && allN C.k (hasPos C B g x y)
  | .distinct x y a b => decide (x < B.n ∧ y < B.n ∧ a < C.k ∧ b < C.k ∧ a ≠ b) &&
      hasNeg C B g x y a && hasNeg C B g x y b
  | .triangle x y z a b c => decide (x < B.n ∧ y < B.n ∧ z < B.n ∧ a < C.k ∧ b < C.k ∧ c < C.k) &&
      !C.cyc a b c && hasNeg C B g x y a && hasNeg C B g y z b && hasNeg C B g x z c
  | .witness x y a b c => decide (x < B.n ∧ y < B.n ∧ a < C.k ∧ b < C.k ∧ c < C.k) &&
      C.cyc a b c && hasNeg C B g x y c &&
      allN B.n (fun z => hasPos C B g x z a || hasPos C B g z y b)
  | .named x y a b c => decide (x < B.n ∧ y < B.n ∧ a < C.k ∧ b < C.k ∧ c < C.k) &&
      C.cyc a b c && hasNeg C B g x y c && !allN B.n (fun z => !B.member C x a z) &&
      allN B.n (fun z => !B.member C x a z || hasPos C B g z y b)

variable {C B}

theorem allN_intro {n : ℕ} {f : ℕ → Bool} (h : ∀ i, i < n → f i = true) : allN n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (_ && f n) = true
    exact Bool.and_eq_true_iff.mpr ⟨ih (fun _ hi => h _ (by omega)), h _ (by omega)⟩

theorem valid_of_hasPos {X : Type*} {R : C.Rep X} (M : B.Model C R) {g : Clause} {x y c : ℕ}
    (hx : x < B.n) (hy : y < B.n) (hc : c < C.k) (h : hasPos C B g x y c = true)
    (v : R.L (M.name x) (M.name y) = c) : Valid M.value g := by
  have fits := M.fits x y hx hy
  rw [v] at fits
  simp only [hasPos, fits, Bool.not_true, Bool.false_or] at h
  exact .inl ⟨_, h, (M.value_var hx hy hc).2 v⟩

theorem valid_of_hasNeg {X : Type*} {R : C.Rep X} (M : B.Model C R) {g : Clause} {x y c : ℕ}
    (hx : x < B.n) (hy : y < B.n) (hc : c < C.k) (h : hasNeg C B g x y c = true)
    (v : R.L (M.name x) (M.name y) ≠ c) : Valid M.value g := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have l := R.lt (M.name x) (M.name y)
    have e := allN_ok h l
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at e
    rcases e with e | e
    · exact absurd (Nat.eq_of_beq_eq_true e) v
    · rw [M.fits x y hx hy] at e
      exact absurd e (by decide)
  · exact .inr ⟨_, h, fun w => v ((M.value_var hx hy hc).1 w)⟩

theorem valid_of_ruleOk {X : Type*} {R : C.Rep X} (M : B.Model C R) {g : Clause} {r : Rule}
    (h : ruleOk C B g r = true) : Valid M.value g := by
  cases r with
  | cover x y =>
    simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have l := R.lt (M.name x) (M.name y)
    exact valid_of_hasPos M h.1.1 h.1.2 l (allN_ok h.2 l) rfl
  | distinct x y a b =>
    simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hx, hy, ha, hb, ne⟩, p⟩, q⟩ := h
    by_cases e : R.L (M.name x) (M.name y) = a
    · exact valid_of_hasNeg M hx hy hb q (e ▸ ne)
    · exact valid_of_hasNeg M hx hy ha p e
  | triangle x y z a b c =>
    simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hx, hy, hz, ha, hb, hc⟩, bad⟩, p⟩, q⟩, r⟩ := h
    by_cases l : R.L (M.name x) (M.name y) = a
    · by_cases m : R.L (M.name y) (M.name z) = b
      · refine valid_of_hasNeg M hx hz hc r fun e => ?_
        have tri := R.cyc (M.name x) (M.name z) (M.name y)
        rw [l, m, e, bad] at tri
        exact Bool.false_ne_true tri
      · exact valid_of_hasNeg M hy hz hb q m
    · exact valid_of_hasNeg M hx hy ha p l
  | witness x y a b c =>
    simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hx, hy, ha, hb, hc⟩, cy⟩, p⟩, w⟩ := h
    by_cases e : R.L (M.name x) (M.name y) = c
    · obtain ⟨t, l, r⟩ := R.wit (M.name x) (M.name y) a b ha hb (e ▸ cy)
      obtain ⟨z, hz, rfl⟩ := M.covers t
      rcases Bool.or_eq_true_iff.mp (allN_ok w hz) with s | s
      · exact valid_of_hasPos M hx hz ha s l
      · exact valid_of_hasPos M hz hy hb s r
    · exact valid_of_hasNeg M hx hy hc p e
  | named x y a b c =>
    simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hx, hy, ha, hb, hc⟩, cy⟩, p⟩, non⟩, ys⟩ := h
    have ex : ∃ j, j < B.n ∧ B.member C x a j = true := by
      by_contra! none
      rw [allN_intro (fun z hz => by simp [none z hz])] at non
      exact absurd non (by decide)
    by_cases e : R.L (M.name x) (M.name y) = c
    · obtain ⟨t, l, r⟩ := R.wit (M.name x) (M.name y) a b ha hb (e ▸ cy)
      obtain ⟨z, hz, mem, rfl⟩ := M.complete x a hx ha ex t l
      have s := allN_ok ys hz
      simp only [mem, Bool.not_true, Bool.false_or] at s
      exact valid_of_hasPos M hz hy hb s r
    · exact valid_of_hasNeg M hx hy hc p e

end Rules

/-! ### Checking a proof in ranges -/

/-- A row of a proof, with the index of its clause: an input clause with its rule, or a learned
clause with its packed distances to the earlier clauses for unit propagation. -/
inductive Row where
  /-- An input clause and its rule. -/
  | input (i : ℕ) (r : Rule)
  /-- A learned clause and its packed hints. -/
  | learned (i : ℕ) (hints : ℕ)

/-- The index of the clause of a row. -/
def Row.idx : Row → ℕ
  | .input i _ => i
  | .learned i _ => i

/-- The row `r` is correct for its clause. -/
def rowOk (C : CycleCode) (B : Board) (db : Bank ℕ) (wl wh : ℕ) : Row → Bool
  | .input i r => ruleOk C B (clauseOf wl (db.read i)) r
  | .learned i e => learnedOk (fun j => clauseOf wl (db.read j)) i wh e

/-- The rows `rows` are correct, and they are the clauses from index `i` on. The clauses are
packed in fields of `wl` bits, the hints in fields of `wh` bits. Each row carries its index, so
that the kernel never builds the index as a term. -/
def partOk (C : CycleCode) (B : Board) (db : Bank ℕ) (wl wh : ℕ) (rows : List Row) :
    ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun r _ k i => Bool.and (Nat.beq r.idx i)
      (Bool.and (rowOk C B db wl wh r) (k (Nat.succ r.idx)))) rows

/-- The clauses below `i` hold in the model `M`. -/
def Good {C : CycleCode} {B : Board} {X : Type*} {R : C.Rep X} (M : B.Model C R) (db : Bank ℕ)
    (wl i : ℕ) : Prop :=
  ∀ j, j < i → Valid M.value (clauseOf wl (db.read j))

theorem good_zero {C : CycleCode} {B : Board} {X : Type*} {R : C.Rep X} (M : B.Model C R)
    (db : Bank ℕ) (wl : ℕ) : Good M db wl 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem Good.extend {C : CycleCode} {B : Board} {X : Type*} {R : C.Rep X} {M : B.Model C R}
    {db : Bank ℕ} {wl wh : ℕ} {rows : List Row} :
    ∀ {i}, Good M db wl i → partOk C B db wl wh rows i = true →
      Good M db wl (i + rows.length) := by
  induction rows with
  | nil => intro i g _; simpa using g
  | cons r rows ih =>
    intro i g h
    change Bool.and _ (Bool.and _ _) = true at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨eb, ok, rest⟩ := h
    have e : r.idx = i := Nat.eq_of_beq_eq_true eb
    clear eb
    have gi : Good M db wl (i + 1) := by
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact g j hj
      · cases r with
        | input i' r =>
          simp only [Row.idx] at e
          subst e
          exact valid_of_ruleOk M ok
        | learned i' e' =>
          simp only [Row.idx] at e
          subst e
          exact valid_of_learnedOk (get := fun j => clauseOf wl (db.read j)) g ok
    rw [e] at rest
    have := ih gi rest
    rw [List.length_cons, ← Nat.add_assoc]
    rwa [Nat.add_right_comm] at this

/-- `Good.extend` with the end of the range given. -/
theorem Good.extendTo {C : CycleCode} {B : Board} {X : Type*} {R : C.Rep X} {M : B.Model C R}
    {db : Bank ℕ} {wl wh : ℕ} {rows : List Row} {i : ℕ} (g : Good M db wl i)
    (h : partOk C B db wl wh rows i = true) {n : ℕ} (e : i + rows.length = n) :
    Good M db wl n :=
  e ▸ g.extend h

/-- A board has no model when the clauses below `last + 1` are justified and the clause `last`
is empty. -/
theorem false_of_good {C : CycleCode} {B : Board} {X : Type*} {R : C.Rep X} {M : B.Model C R}
    {db : Bank ℕ} {wl last : ℕ} (g : Good M db wl (last + 1))
    (empty : clauseOf wl (db.read last) = ⟨0, 0⟩) : False :=
  not_valid_empty (empty ▸ g last (Nat.lt_succ_self last))

end Bounded

end Cslib.RelationAlgebra
