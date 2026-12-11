/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.FarGraphs
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Boards from the far graph of a point

For the algebras of `Solution.Theory.BoundedStars` whose star atom `3` has exactly five
neighbours at every point, which form a pentagon of the atoms `1` and `2`, this file describes
a representation around a point `x` by a `Board` (`Solution.Theory.Bounded`): its names are
the point `x` itself (`Tag.root`), its five neighbours (`Tag.near i`), its far points, those of
the atom `4` from `x` (`Tag.far i`), and the neighbours of each far point `i` that are not far
points (`Tag.outside i j`). The far points carry the graph of the atom `3` among them, a chart of
the census of `Solution.Theory.FarGraphs`; the neighbours of each far point form a pentagon too,
whose first one or two positions are its far neighbours (`Slots`).

A `Frame` is such a naming of all points with the atoms that every representation has between
them (`base`), the pentagons (`ring`), and the complete stars of the root and of the far points.
`Frame.model` turns it into a model of a board whose names are numbered by an `Index`, after a
check by `inverseCheck`, `cellsCheck` and `starCheck` that the board allows at least what the
frame says. Two names of the board may name the same point, which lets one board serve all ways
in which the outside points of different far points coincide.

The pentagons come from `renumber`: a colouring of the edges of five points by two colours
without monochromatic triangles is a pentagon and a pentagram.

The method is due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded

/-! ### Pentagons -/

/-- The atom of the pentagon between the positions `i ≠ j`: `1` between neighbours, `2`
otherwise. -/
def pent (i j : ℕ) : ℕ := if (i + 1) % 5 = j ∨ (j + 1) % 5 = i then 1 else 2

/-- The atoms of the pentagon, with `0` on the diagonal. -/
def pentLabel (i j : Fin 5) : ℕ := if i = j then 0 else pent i.val j.val

/-- The lists obtained by inserting `a` at each place of a list. -/
def insertEverywhere (a : ℕ) : List ℕ → List (List ℕ)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insertEverywhere a l).map (b :: ·)

/-- The permutations of the numbers below `n`. -/
def permsBelow : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (permsBelow n).flatMap (insertEverywhere n)

/-- The permutations of the five positions. -/
def fivePerms : List (List ℕ) := permsBelow 5

/-- The position at `i` of a list of positions. -/
def permAt (p : List ℕ) (i : Fin 5) : Fin 5 := Fin.ofNat 5 (p.getD i.val 0)

/-- The pairs of distinct positions, numbered from `0` to `9`. -/
def pairIx : Fin 5 → Fin 5 → Fin 10 :=
  ![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![1, 4, 0, 7, 8], ![2, 5, 7, 0, 9], ![3, 6, 8, 9, 0]]

/-- The atom of a colouring `w` of the pairs: `1` when the bit is set, `2` otherwise. -/
def pairCol (w : Fin 10 → Bool) (i j : Fin 5) : ℕ :=
  if i = j then 0 else if w (pairIx i j) then 1 else 2

/-- A permutation that turns the colouring `w` into the pentagon. -/
def turns (w : Fin 10 → Bool) (p : List ℕ) : Bool :=
  decide (∀ i j : Fin 5, pairCol w (permAt p i) (permAt p j) = pentLabel i j) &&
    decide (Function.Injective (permAt p))

/-- The first permutation that turns `w` into the pentagon. -/
def pentPerm (w : Fin 10 → Bool) : List ℕ := (fivePerms.find? (turns w)).getD []

private theorem classified : ∀ w : Fin 10 → Bool,
    (∀ i j k : Fin 5, i < j → j < k → ¬(pairCol w i j = pairCol w j k ∧
      pairCol w i j = pairCol w i k)) → turns w (pentPerm w) = true := by
  decide +kernel

/-- A colouring of the pairs of five points by the atoms `1` and `2` without monochromatic
triangles is the pentagon, up to a permutation. -/
theorem renumber (L : Fin 5 → Fin 5 → ℕ) (symm : ∀ i j, L i j = L j i)
    (diag : ∀ i, L i i = 0) (pal : ∀ i j, i ≠ j → L i j = 1 ∨ L i j = 2)
    (tri : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬(L i j = L j k ∧ L i j = L i k)) :
    ∃ e : Equiv.Perm (Fin 5), ∀ i j, L (e i) (e j) = pentLabel i j := by
  let w : Fin 10 → Bool := fun t =>
    ![decide (L 0 1 = 1), decide (L 0 2 = 1), decide (L 0 3 = 1), decide (L 0 4 = 1),
      decide (L 1 2 = 1), decide (L 1 3 = 1), decide (L 1 4 = 1), decide (L 2 3 = 1),
      decide (L 2 4 = 1), decide (L 3 4 = 1)] t
  have numeric (i j : Fin 5) (ne : i ≠ j) : L i j = (if L i j = 1 then 1 else 2) := by
    rcases pal i j ne with h | h <;> simp [h]
  have obs (i j : Fin 5) : pairCol w i j = L i j := by
    by_cases eq : i = j
    · subst j
      simp [pairCol, diag]
    · rw [numeric i j eq]
      simp only [pairCol, eq, ↓reduceIte]
      suffices w (pairIx i j) = decide (L i j = 1) by
        rw [this]
        simp
      fin_cases i <;> fin_cases j <;>
        first
        | contradiction
        | rfl
        | exact congrArg (fun v => decide (v = 1)) (symm _ _)
  have h := classified w (by
    intro i j k ij jk
    simpa only [obs] using tri i j k (ne_of_lt ij) (ne_of_lt jk) (ne_of_lt (lt_trans ij jk)))
  simp only [turns, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨labels, inj⟩ := h
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), ?_⟩
  intro i j
  simpa only [Equiv.ofBijective_apply, obs] using labels i j

/-! ### Names of a board -/

/-- The name of a point around the root. -/
inductive Tag where
  /-- The root. -/
  | root
  /-- The neighbour `i` of the root. -/
  | near (i : ℕ)
  /-- The far point `i`. -/
  | far (i : ℕ)
  /-- The neighbour `j` of the far point `i` that is not a far point. -/
  | outside (i j : ℕ)
  deriving DecidableEq, Inhabited

/-- The shape of a board: the number of far points, their graph and the number of outside
neighbours of each. -/
structure Shape where
  /-- The number of far points. -/
  f : ℕ
  /-- The graph of the far points. -/
  graph : ℕ
  /-- The number of outside neighbours of each far point. -/
  lengths : ℕ → ℕ

/-- The tag occurs in the shape. -/
def Shape.live (D : Shape) : Tag → Bool
  | .root => true
  | .near i => decide (i < 5)
  | .far i => decide (i < D.f)
  | .outside i j => decide (i < D.f ∧ j < D.lengths i)

/-- The neighbours of the root and of the far points, the complete stars of the boards. -/
def neighbor (D : Shape) : Tag → Tag → Bool
  | .root, .near _ => true
  | .far i, .far j => edge D.graph i j
  | .far i, .outside j _ => i == j
  | _, _ => false

/-- A numbering of the names of a board: the tag of each name, and the name of each tag. -/
structure Index where
  /-- The tag of a name. -/
  tag : Bank Tag
  /-- The name of a neighbour of the root. -/
  nearAt : ℕ → ℕ
  /-- The name of a far point. -/
  farAt : ℕ → ℕ
  /-- The name of an outside neighbour. -/
  outsideAt : ℕ → ℕ → ℕ

/-- The name of a tag. -/
def Index.find (I : Index) : Tag → ℕ
  | .root => 0
  | .near i => I.nearAt i
  | .far i => I.farAt i
  | .outside i j => I.outsideAt i j

/-- The name of the tag is a name of the board, of this tag. -/
def back (B : Board) (I : Index) (t : Tag) : Bool :=
  decide (I.find t < B.n) && decide (I.tag.read (I.find t) = t)

/-- Every tag of the shape has a name. -/
def inverseCheck (D : Shape) (B : Board) (I : Index) : Bool :=
  back B I .root && allN 5 (fun j => back B I (.near j)) &&
  allN D.f (fun i => back B I (.far i) && allN (D.lengths i) (fun j => back B I (.outside i j)))

theorem inverse_ok {D B I} (h : inverseCheck D B I = true) {t} (l : Shape.live D t = true) :
    I.find t < B.n ∧ I.tag.read (I.find t) = t := by
  simp only [inverseCheck, Bool.and_eq_true] at h
  have o : back B I t = true := by
    cases t with
    | root => exact h.1.1
    | near i => exact allN_ok h.1.2 (of_decide_eq_true l)
    | far i => exact (Bool.and_eq_true_iff.mp (allN_ok h.2 (of_decide_eq_true l))).1
    | outside i j =>
      obtain ⟨li, lj⟩ := of_decide_eq_true l
      exact allN_ok (Bool.and_eq_true_iff.mp (allN_ok h.2 li)).2 lj
  simpa [back] using o

/-- The tags with complete stars. -/
def center : Tag → Bool
  | .root | .far _ => true
  | _ => false

/-- The stars of the board (`Board.member` for the code `C`) are those of the root and of the far
points, for the atom `3`, and are complete. -/
def starCheck (C : CycleCode) (D : Shape) (B : Board) (I : Index) : Bool :=
  allN B.n (fun x => allN 5 (fun a =>
    allN B.n (fun z => !(B.member C x a z)) ||
      (a == 3 && center (I.tag.read x) && allN B.n (fun z =>
        !(neighbor D (I.tag.read x) (I.tag.read z)) || B.member C x a z))))

/-! ### Pentagons of the far points -/

/-- The far neighbours of each far point: one or two of them, `first` and `second`. -/
structure Slots where
  /-- The number of far neighbours. -/
  counts : Bank ℕ
  /-- The first far neighbour. -/
  first : Bank ℕ
  /-- The second far neighbour. -/
  second : Bank ℕ

/-- The number of far neighbours of the far point `i`. -/
def Slots.deg (P : Slots) (i : ℕ) : ℕ := P.counts.read i

/-- The far neighbour `j` of the far point `i`. -/
def Slots.vertex (P : Slots) (i j : ℕ) : ℕ := if j = 0 then P.first.read i else P.second.read i

/-- The slots list the neighbours of each far point in the graph `g`. -/
def Slots.OK (P : Slots) (f g : ℕ) : Prop := ∀ i : Fin f,
  (P.deg i = 1 ∨ P.deg i = 2) ∧
  (∀ k : Fin (P.deg i), P.vertex i k < f) ∧
  (P.deg i = 2 → P.vertex i 0 ≠ P.vertex i 1) ∧
  ∀ j : Fin f, edge g i j = true ↔ ∃ k : Fin (P.deg i), P.vertex i k = j.val

instance (P : Slots) (f g : ℕ) : Decidable (P.OK f g) := by
  unfold Slots.OK
  infer_instance

/-- The point at position `j` of the pentagon of the far point `i`: first its far neighbours,
then its outside neighbours. -/
def Slots.slot (P : Slots) (i j : ℕ) : Tag :=
  if j < P.deg i then .far (P.vertex i j) else .outside i (j - P.deg i)

/-- The rotation or reflection of the pentagon that starts at `a`. -/
def rot (a : Fin 5) (d : Bool) (j : Fin 5) : Fin 5 :=
  Fin.ofNat 5 (a.val + (if d then 5 - j.val else j.val))

/-- Two neighbours `a`, `b` of the pentagon are the first two positions of a rotation or a
reflection. -/
theorem align : ∀ a b : Fin 5, pentLabel a b = 1 → ∃ d : Bool,
    Function.Bijective (rot a d) ∧ rot a d 0 = a ∧ rot a d 1 = b ∧
    ∀ j k : Fin 5, pentLabel (rot a d j) (rot a d k) = pentLabel j k := by
  decide +kernel

/-! ### Frames and boards -/

/-- The shape of the far points of the graph `g` with the slots `P`. -/
def shape (f g : ℕ) (P : Slots) : Shape := ⟨f, g, fun i => 5 - P.deg i⟩

/-- The atoms between two tags in every representation, before the pentagons. -/
def base (D : Shape) : Tag → Tag → ℕ → Bool
  | .root, .root, c => c == 0
  | .root, .near _, c | .near _, .root, c => c == 3
  | .root, .far _, c | .far _, .root, c => c == 4
  | .root, .outside _ _, c | .outside _ _, .root, c => c == 1 || c == 2
  | .near i, .near j, c => c == (if i = j then 0 else pent i j)
  | .near _, .far _, c | .far _, .near _, c => c == 1 || c == 2 || c == 4
  | .near _, .outside _ _, c | .outside _ _, .near _, c => c != 0
  | .far i, .far j, c => if i = j then c == 0 else if edge D.graph i j then c == 3 else
      c == 1 || c == 4
  | .far i, .outside j _, c | .outside j _, .far i, c => if i = j then c == 3 else c != 0
  | .outside _ _, .outside _ _, _ => true

/-- A naming of the points of a representation `R` by the tags of a shape. -/
structure Frame {C : CycleCode} {X : Type*} (D : Shape) (P : Slots) (R : C.Rep X) where
  /-- The point of a tag. -/
  atTag : Tag → X
  covers : ∀ x, ∃ t, D.live t = true ∧ atTag t = x
  fits : ∀ t, D.live t = true → ∀ s, D.live s = true →
    base D t s (R.L (atTag t) (atTag s)) = true
  stars : ∀ t, D.live t = true → (t = .root ∨ ∃ i, t = .far i) → ∀ x,
    R.L (atTag t) x = 3 → ∃ v, D.live v = true ∧ neighbor D t v = true ∧ atTag v = x
  ring : ∀ i, i < D.f → ∀ j k : Fin 5,
    R.L (atTag (P.slot i j)) (atTag (P.slot i k)) = pentLabel j k
  symm : ∀ x y, R.L x y = R.L y x
  rank : C.k = 5

/-- The atoms between two tags, where a positive `hint` `1 + 25 * i + 5 * j + k` says that the
tags are at the positions `j` and `k` of the pentagon of the far point `i`. -/
def permitted (D : Shape) (P : Slots) (x y : Tag) (hint c : ℕ) : Bool :=
  if hint = 0 then base D x y c else
    let z := hint - 1
    let i := z / 25
    let j := (z / 5) % 5
    let k := z % 5
    if i < D.f ∧ P.slot i j = x ∧ P.slot i k = y then
      c == (if j = k then 0 else pent j k)
    else base D x y c

/-- The board allows every atom that is permitted between the tags of two names, with the hint
`hints.read (n * x + y)`. -/
def cellsCheck (C : CycleCode) (D : Shape) (P : Slots) (B : Board) (I : Index)
    (hints : Bank ℕ) : Bool :=
  allN B.n (fun x => D.live (I.tag.read x) && allN B.n (fun y => allN 5 (fun c =>
    !(permitted D P (I.tag.read x) (I.tag.read y) (hints.read (B.n * x + y)) c) ||
      B.allowed C x y c)))

theorem Frame.permitted {C : CycleCode} {X : Type*} {D P} {R : C.Rep X} (A : Frame D P R)
    (x y : Tag) (lx : D.live x = true) (ly : D.live y = true) (hint : ℕ) :
    permitted D P x y hint (R.L (A.atTag x) (A.atTag y)) = true := by
  unfold Bounded.permitted
  split
  · exact A.fits _ lx _ ly
  · dsimp only
    split
    next e =>
      obtain ⟨hi, rfl, rfl⟩ := e
      let j : Fin 5 := ⟨(hint - 1) / 5 % 5, Nat.mod_lt _ (by decide)⟩
      let k : Fin 5 := ⟨(hint - 1) % 5, Nat.mod_lt _ (by decide)⟩
      apply beq_iff_eq.mpr
      simpa only [pentLabel, Fin.ext_iff] using A.ring _ hi j k
    next _ => exact A.fits _ lx _ ly

/-- A frame gives a model of a board that passes the checks. -/
def Frame.model {C : CycleCode} {X : Type*} {R : C.Rep X} {D P} {B : Board} (A : Frame D P R)
    (I : Index) (hints : Bank ℕ) (inv : inverseCheck D B I = true)
    (fits : cellsCheck C D P B I hints = true) (stars : starCheck C D B I = true) :
    B.Model C R := by
  let use (i : ℕ) := A.atTag (I.tag.read i)
  have row {x} (hx : x < B.n) := Bool.and_eq_true_iff.mp (allN_ok fits hx)
  refine { name := use, symm := A.symm, covers := ?_, fits := ?_, complete := ?_ }
  · intro x
    obtain ⟨u, lu, e⟩ := A.covers x
    obtain ⟨lt, hit⟩ := inverse_ok inv lu
    exact ⟨I.find u, lt, by simpa [use, hit] using e⟩
  · intro x y hx hy
    have lab := A.permitted _ _ (row hx).1 (row hy).1 (hints.read (B.n * x + y))
    have lt := R.lt (use x) (use y)
    rw [A.rank] at lt
    have hit := allN_ok (allN_ok (row hx).2 hy) lt
    simpa [use, lab] using hit
  · intro x a hx ha non t e
    have h := Bool.or_eq_true_iff.mp (allN_ok (allN_ok stars hx) (A.rank ▸ ha))
    rcases h with no | yes
    · obtain ⟨k, hk, w⟩ := non
      have impossible := allN_ok no hk
      simp [w] at impossible
    · simp only [Bool.and_eq_true, beq_iff_eq] at yes
      obtain ⟨⟨rfl, cent⟩, good⟩ := yes
      have ct : I.tag.read x = .root ∨ ∃ i, I.tag.read x = .far i := by
        cases eq : I.tag.read x <;> simp [eq, center] at cent ⊢
      obtain ⟨v, lv, adj, id⟩ := A.stars _ (row hx).1 ct _ e
      obtain ⟨lt, hit⟩ := inverse_ok inv lv
      refine ⟨_, lt, ?_, ?_⟩
      · have z := allN_ok good lt
        simpa [hit, adj] using z
      · simpa [use, hit] using id

end Bounded

end Cslib.RelationAlgebra
