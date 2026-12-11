/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997.Scene
public import Solution.Theory.StarFlow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Shells and their masses in a representation of $2997_{3013}$

Around a point `x` of a representation of $2997_{3013}$, the shells `ball R x k` (the points at
the atom `k` from `x`, `Solution.Theory.StarFlow`) and the masses `mass R 3 x k j` (the numbers of
`c`-edges between the shells `k` and `j`) satisfy the inequalities of a `Record`
(`book`): every point at the atom `k` has between `low k j` and `high k j` neighbours in the
shell `j` (`range`), the masses are symmetric, add up to five times the shells and are even on the
diagonal, the shells of `a` and `b` have at least six points (`shell_1`, `shell_2`), and five
times each of them is at least the number of points plus four.

A representation whose far points carry one of the 63 *hard* charts of `charts` has a sparse
graph of `c` on the far points (`costly`), and the inequalities then give at least 27 points
(`lower`) and, for 28, 30, 32 and 34 points, a short list of possible sizes of the shells of
`a`, `b` and `d` (`allowed28` to `allowed34`).

The argument is due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded StarFlow Finset

variable {X : Type} [Fintype X] [DecidableEq X]

theorem near_zero {C : CycleCode} (R : C.Rep X) (G : ∀ u v, R.L u v = R.L v u) {x y : X}
    {s : Color} (h : R.L x y = s.val) : cnt R s x y 0 = 1 := by
  have p : ball R x 0 = {x} := by
    ext z
    simp [ball, R.eq_zero_iff, eq_comm]
  have q : x ∈ ball R y s := (mem_ball _ _ _ _).2 ((G y x).trans h)
  change (ball R y s ∩ ball R x 0).card = 1
  rw [p, Finset.inter_singleton_of_mem q, card_singleton]

omit [DecidableEq X] in
/-- The `c`-neighbours of `x` have two neighbours each in the shell of the atom `m` of `a` or `b`,
and the points of that shell with two neighbours among them have one neighbour in it: the shell
has at least six points. -/
theorem shell_middle (R : C.Rep X) (x : X) (m : Color) (hm : m = 1 ∨ m = 2) :
    6 ≤ (ball R x m).card := by
  classical
  let G := graph R laws
  have five (y : X) : (ball R y 3).card = 5 := degree_five R y
  apply six (fun y => ball R y 3) (ball R x 3) (ball R x m)
    (fun u v => by simp [mem_ball, G.sym u v])
    (fun u m => by
      have z := (mem_ball _ _ _ _).1 m
      rw [(R.eq_zero_iff _ _).2 rfl] at z
      contradiction) (five x)
  · intro y hy
    let h := cnt R 3 x y
    have base := (mem_ball _ _ _ _).1 hy
    have ze : h 0 = 1 := near_zero R G.sym (s := 3) (x := x) (y := y) base
    have all := total R rfl 3 x y
    rw [sum_five] at all
    change h 0 + h 1 + h 2 + h 3 + h 4 = (ball R y 3).card at all
    rw [five] at all
    have smallA : h 1 ≤ 2 := cap_middle R G x y 1 (.inl rfl)
    have smallB : h 2 ≤ 2 := cap_middle R G x y 2 (.inr rfl)
    have p3 := positive R G.sym rfl 3 x y 3
    change 0 < h 3 ↔ C.cyc 3 3 (R.L x y) = true at p3
    rw [base, show C.cyc 3 3 3 = false from by decide] at p3
    have p4 := positive R G.sym rfl 3 x y 4
    change 0 < h 4 ↔ C.cyc 4 3 (R.L x y) = true at p4
    rw [base, show C.cyc 4 3 3 = false from by decide] at p4
    simp only [Bool.false_eq_true, iff_false, not_lt, Nat.le_zero] at p3 p4
    change h m = 2
    rcases hm with rfl | rfl <;> omega
  · intro y hy
    let h := cnt R 3 x y
    have base := (mem_ball _ _ _ _).1 hy
    have all := total R rfl 3 x y
    rw [sum_five] at all
    change h 0 + h 1 + h 2 + h 3 + h 4 = (ball R y 3).card at all
    rw [five] at all
    have p1 := positive R G.sym rfl 3 x y 1
    change 0 < h 1 ↔ C.cyc 1 3 (R.L x y) = true at p1
    have p2 := positive R G.sym rfl 3 x y 2
    change 0 < h 2 ↔ C.cyc 2 3 (R.L x y) = true at p2
    have p4 := positive R G.sym rfl 3 x y 4
    change 0 < h 4 ↔ C.cyc 4 3 (R.L x y) = true at p4
    change h 3 ≤ 2 ∧ (h 3 = 2 → h m = 1)
    rcases hm with rfl | rfl <;> rw [base] at p1 p2 p4 <;>
      have q1 := p1.2 (by decide) <;> have q2 := p2.2 (by decide) <;>
      have q4 := p4.2 (by decide) <;> omega

/-! ### The record of a point -/

/-- Lower bounds on the number of neighbours that a point at the atom `k` from `x` has at the
atom `j` from `x`. -/
def low : Color → Color → ℕ :=
  ![![0, 0, 0, 5, 0], ![0, 1, 1, 1, 1], ![0, 1, 1, 1, 1], ![1, 2, 2, 0, 0], ![0, 1, 1, 0, 1]]

/-- Upper bounds on the number of neighbours that a point at the atom `k` from `x` has at the
atom `j` from `x`. -/
def high : Color → Color → ℕ :=
  ![![0, 0, 0, 5, 0], ![0, 2, 2, 2, 2], ![0, 2, 2, 2, 2], ![1, 2, 2, 0, 0], ![0, 2, 2, 0, 3]]

/-- The signature of a pair bounds its counts by `low` and `high`. -/
theorem range (k j : Color) (h : Color → ℕ) (T : Signature C 3 1 2 k h)
    (sum : h 0 + h 1 + h 2 + h 3 + h 4 = 5) (cap : h 0 ≤ 1) :
    low k j ≤ h j ∧ h j ≤ high k j := by
  obtain ⟨_, ⟨ma, mb⟩, seen⟩ := T
  fin_cases k
  · have p0 := seen 0
    change 0 < h 0 ↔ C.cyc 0 3 0 = true at p0
    rw [show C.cyc 0 3 0 = false from by decide] at p0
    have p1 := seen 1
    change 0 < h 1 ↔ C.cyc 1 3 0 = true at p1
    rw [show C.cyc 1 3 0 = false from by decide] at p1
    have p2 := seen 2
    change 0 < h 2 ↔ C.cyc 2 3 0 = true at p2
    rw [show C.cyc 2 3 0 = false from by decide] at p2
    have p3 := seen 3
    change 0 < h 3 ↔ C.cyc 3 3 0 = true at p3
    rw [show C.cyc 3 3 0 = true from by decide] at p3
    have p4 := seen 4
    change 0 < h 4 ↔ C.cyc 4 3 0 = true at p4
    rw [show C.cyc 4 3 0 = false from by decide] at p4
    simp at p0 p1 p2 p3 p4
    fin_cases j <;> simp [low, high] <;> omega
  · have p0 := seen 0
    change 0 < h 0 ↔ C.cyc 0 3 1 = true at p0
    rw [show C.cyc 0 3 1 = false from by decide] at p0
    have p1 := seen 1
    change 0 < h 1 ↔ C.cyc 1 3 1 = true at p1
    rw [show C.cyc 1 3 1 = true from by decide] at p1
    have p2 := seen 2
    change 0 < h 2 ↔ C.cyc 2 3 1 = true at p2
    rw [show C.cyc 2 3 1 = true from by decide] at p2
    have p3 := seen 3
    change 0 < h 3 ↔ C.cyc 3 3 1 = true at p3
    rw [show C.cyc 3 3 1 = true from by decide] at p3
    have p4 := seen 4
    change 0 < h 4 ↔ C.cyc 4 3 1 = true at p4
    rw [show C.cyc 4 3 1 = true from by decide] at p4
    simp at p0 p1 p2 p3 p4
    fin_cases j <;> simp [low, high] <;> omega
  · have p0 := seen 0
    change 0 < h 0 ↔ C.cyc 0 3 2 = true at p0
    rw [show C.cyc 0 3 2 = false from by decide] at p0
    have p1 := seen 1
    change 0 < h 1 ↔ C.cyc 1 3 2 = true at p1
    rw [show C.cyc 1 3 2 = true from by decide] at p1
    have p2 := seen 2
    change 0 < h 2 ↔ C.cyc 2 3 2 = true at p2
    rw [show C.cyc 2 3 2 = true from by decide] at p2
    have p3 := seen 3
    change 0 < h 3 ↔ C.cyc 3 3 2 = true at p3
    rw [show C.cyc 3 3 2 = true from by decide] at p3
    have p4 := seen 4
    change 0 < h 4 ↔ C.cyc 4 3 2 = true at p4
    rw [show C.cyc 4 3 2 = true from by decide] at p4
    simp at p0 p1 p2 p3 p4
    fin_cases j <;> simp [low, high] <;> omega
  · have p0 := seen 0
    change 0 < h 0 ↔ C.cyc 0 3 3 = true at p0
    rw [show C.cyc 0 3 3 = true from by decide] at p0
    have p1 := seen 1
    change 0 < h 1 ↔ C.cyc 1 3 3 = true at p1
    rw [show C.cyc 1 3 3 = true from by decide] at p1
    have p2 := seen 2
    change 0 < h 2 ↔ C.cyc 2 3 3 = true at p2
    rw [show C.cyc 2 3 3 = true from by decide] at p2
    have p3 := seen 3
    change 0 < h 3 ↔ C.cyc 3 3 3 = true at p3
    rw [show C.cyc 3 3 3 = false from by decide] at p3
    have p4 := seen 4
    change 0 < h 4 ↔ C.cyc 4 3 3 = true at p4
    rw [show C.cyc 4 3 3 = false from by decide] at p4
    simp at p0 p1 p2 p3 p4
    fin_cases j <;> simp [low, high] <;> omega
  · have p0 := seen 0
    change 0 < h 0 ↔ C.cyc 0 3 4 = true at p0
    rw [show C.cyc 0 3 4 = false from by decide] at p0
    have p1 := seen 1
    change 0 < h 1 ↔ C.cyc 1 3 4 = true at p1
    rw [show C.cyc 1 3 4 = true from by decide] at p1
    have p2 := seen 2
    change 0 < h 2 ↔ C.cyc 2 3 4 = true at p2
    rw [show C.cyc 2 3 4 = true from by decide] at p2
    have p3 := seen 3
    change 0 < h 3 ↔ C.cyc 3 3 4 = true at p3
    rw [show C.cyc 3 3 4 = false from by decide] at p3
    have p4 := seen 4
    change 0 < h 4 ↔ C.cyc 4 3 4 = true at p4
    rw [show C.cyc 4 3 4 = true from by decide] at p4
    simp at p0 p1 p2 p3 p4
    fin_cases j <;> simp [low, high] <;> omega

/-- A row of numbers indexed by the atoms. -/
abbrev NatRow := Color → ℕ

/-- The inequalities satisfied by the sizes `D` of the shells of a point and the masses `M`
between them, in a representation with `n` points. -/
structure Record (n : ℕ) (D : NatRow) (M : Color → NatRow) : Prop where
  zero : D 0 = 1
  near : D 3 = 5
  part : D 0 + D 1 + D 2 + D 3 + D 4 = n
  bounds : ∀ k j, D k * low k j ≤ M k j ∧ M k j ≤ D k * high k j
  balance : ∀ k j, M k j = M j k
  total : ∀ k, M k 0 + M k 1 + M k 2 + M k 3 + M k 4 = 5 * D k
  even : ∀ k, Even (M k k)
  minA : 6 ≤ D 1
  minB : 6 ≤ D 2
  coverA : n + 4 ≤ 5 * D 1
  coverB : n + 4 ≤ 5 * D 2

/-- The shells and masses of every point satisfy the `Record`. -/
theorem book (R : C.Rep X) (x : X) :
    Record (Fintype.card X) (fun k : Color => (ball R x k).card) (mass R 3 x) := by
  let G := graph R laws
  have five (y : X) : (ball R y 3).card = 5 := degree_five R y
  have each (y : X) (j : Color) :
      low (color R rfl x y) j ≤ cnt R 3 x y j ∧ cnt R 3 x y j ≤ high (color R rfl x y) j := by
    have t := total R rfl 3 x y
    rw [sum_five] at t
    change _ = (ball R y 3).card at t
    rw [five] at t
    exact range _ _ _ (signature G rfl 3 1 2 rfl rfl rfl x y) t (zero_cap R 3 x y)
  have obs (k j : Color) (y : X) (mem : y ∈ ball R x k) :
      low k j ≤ cnt R 3 x y j ∧ cnt R 3 x y j ≤ high k j := by
    have h := each y j
    rwa [show color R rfl x y = k from Fin.ext ((mem_ball _ _ _ _).1 mem)] at h
  have cover (j : Color) (m : j = 1 ∨ j = 2) : Fintype.card X + 4 ≤ 5 * (ball R x j).card := by
    apply StarFlow.cover (fun y => ball R y 3) (ball R x j) x
      (fun u v => by simp [mem_ball, G.sym u v])
      (fun h => by
        have z := (mem_ball _ _ _ _).1 h
        rw [(R.eq_zero_iff _ _).2 rfl] at z
        contradiction) five
    · intro y hy
      have h := obs 3 j y hy
      rcases m with rfl | rfl <;> change 2 ≤ _ ∧ _ ≤ 2 at h <;> exact Nat.le_antisymm h.2 h.1
    · intro y ne
      apply (positive R G.sym rfl 3 x y j).2
      have c : ∀ t w : Color, t ≠ 0 → (w = 1 ∨ w = 2) → C.cyc w 3 t = true := by decide +kernel
      exact c (color R rfl x y) j
        (fun z => ne (((R.eq_zero_iff _ _).1 (congrArg Fin.val z)).symm)) m
  refine ⟨shell_zero R x, five x, shell_partition R rfl x, ?_, mass_symmetric R G.sym 3 x, ?_,
    (fun k => mass_even R G.sym 3 k (by decide) x), shell_middle R x 1 (.inl rfl),
    shell_middle R x 2 (.inr rfl), cover 1 (.inl rfl), cover 2 (.inr rfl)⟩
  · intro k j
    exact mass_bounds R 3 x k j _ _ (obs k j)
  · intro k
    have t := mass_sum R rfl 3 five x k
    rwa [sum_five] at t

/-! ### Sparse charts -/

/-- The enumeration of the far points by a chart. -/
noncomputable def chartEquiv {F : Type*} {E : F → F → Bool} {f g : ℕ}
    (c : Named E Set.univ f g) : Fin f ≃ F :=
  Equiv.ofBijective (fun i : Fin f => c.point i)
    ⟨fun i j h => Fin.ext (c.inj _ i.isLt _ j.isLt h), fun y => by
      obtain ⟨j, hj, eq⟩ := (c.covers y).1 (Set.mem_univ _)
      exact ⟨⟨j, hj⟩, eq⟩⟩

/-- The number of neighbours of the vertex `i` in the graph `g`. -/
def rowSize {f : ℕ} (g : ℕ) (i : Fin f) : ℕ := (univ.filter fun j : Fin f => edge g i j = true).card

omit [Fintype X] [DecidableEq X] in
theorem rows (F : Finset X) (A : X → X → Bool) {f g : ℕ}
    (c : Named (fun u v : ↥F => A u.val v.val) Set.univ f g) (i : Fin f) :
    (F.filter fun y => A (c.point i).val y = true).card = rowSize g i := by
  classical
  let e := chartEquiv c
  let T := univ.filter (fun j : Fin f => edge g i j = true)
  have same : T.image (fun j : Fin f => (e j).val) =
      F.filter (fun y => A (c.point i).val y = true) := by
    ext y
    constructor
    · rintro h
      obtain ⟨j, mem, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(e j).property, (c.fits i i.isLt j j.isLt).trans (mem_filter.mp mem).2⟩
    · intro h
      obtain ⟨mem, yes⟩ := mem_filter.mp h
      obtain ⟨j, eq⟩ := e.surjective ⟨y, mem⟩
      have val : (c.point j).val = y := congrArg Subtype.val eq
      exact mem_image.mpr
        ⟨j, mem_filter.mpr ⟨mem_univ _, (c.fits i i.isLt j j.isLt).symm.trans (val ▸ yes)⟩, val⟩
  have inj : Function.Injective (fun j : Fin f => (e j).val) :=
    Subtype.val_injective.comp e.injective
  simpa only [same, T, rowSize] using card_image_of_injective T inj

/-- The far neighbours of a far point are counted by the row of its vertex in the chart. -/
theorem count (R : C.Rep X) (x : X) {f g : ℕ} (c : Chart R x f g) (i : Fin f) :
    cnt R 3 x (c.point i).val 4 = rowSize g i := by
  have h := rows (shell R x 4) (fun u v => decide (R.L u v = 3)) c i
  have eq : (shell R x 4).filter (fun y => decide (R.L (c.point i).val y = 3) = true) =
      ball R (c.point i).val 3 ∩ ball R x 4 := by
    ext z
    simp [and_comm, ball]
  rwa [eq] at h

/-- The mass of the far shell is the sum of the rows of the chart. -/
theorem chart_total (R : C.Rep X) (x : X) {f g : ℕ} (c : Chart R x f g) :
    mass R 3 x 4 4 = ∑ i : Fin f, rowSize g i := by
  change (∑ y ∈ shell R x 4, cnt R 3 x y 4) = _
  rw [← sum_attach (shell R x 4) (fun y => cnt R 3 x y 4)]
  change (∑ y : ↥(shell R x 4), cnt R 3 x y.val 4) = _
  rw [← (chartEquiv c).sum_comp (fun y : ↥(shell R x 4) => cnt R 3 x y.val 4)]
  apply sum_congr rfl
  intro i _
  exact count R x c i

/-! ### Hard charts -/

/-- The hard charts: the graphs of the census on seven to ten vertices that are not excluded by
boards, with few edges. -/
def charts : List (ℕ × ℕ) :=
  [(7, 0x1901c000000000000), (7, 0xe00c010000000000), (7, 0xb018010000000000),
    (7, 0x29018010000000000), (7, 0x1a01c010000000000), (7, 0x7038010000000000),
    (7, 0xe014030000000000), (7, 0x1c014030000000000), (7, 0x38014030000000000),
    (7, 0x7030030000000000), (7, 0x1c030030000000000), (7, 0xe034030000000000),
    (7, 0x1c034030000000000), (7, 0x7010020040000000), (7, 0x6014020040000000),
    (7, 0x7014020040000000), (7, 0xe014020040000000), (7, 0x1c01c020040000000),
    (7, 0x7018030040000000), (7, 0xc018030040000000), (7, 0xe018030040000000),
    (7, 0x7028030040000000), (8, 0x700e00c010000000000), (8, 0x700b018010000000000),
    (8, 0x300a014030000000000), (8, 0x340a014030000000000), (8, 0x700a014030000000000),
    (8, 0x2c0e014030000000000), (8, 0xe00e014030000000000), (8, 0xa81c014030000000000),
    (8, 0x3407030030000000000), (8, 0x7007030030000000000), (8, 0x8c1c030030000000000),
    (8, 0xe007010020040000000), (8, 0x540e014020040000000), (8, 0x700e014020040000000),
    (8, 0x1c0c018030040000000), (9, 0x380580d00c000000000000), (9, 0xb0700600c010000000000),
    (9, 0x490700600c010000000000), (9, 0x520340c00c010000000000),
    (9, 0x70700e00c010000000000), (9, 0x160340a018010000000000),
    (9, 0x380340a018010000000000), (9, 0x700340a018010000000000),
    (9, 0x540a40a018010000000000), (9, 0x160340b018010000000000),
    (9, 0x70700b018010000000000), (9, 0xd0700b018010000000000), (9, 0xe0700b018010000000000),
    (9, 0x290700b018010000000000), (9, 0x1c0300a014030000000000),
    (9, 0xe0340a014030000000000), (9, 0x2a0340a014030000000000),
    (9, 0x70700a014030000000000), (9, 0x2a0700a014030000000000),
    (9, 0x2a07007010020040000000), (9, 0xe0e007010020040000000),
    (10, 0x701602c1901c000000000000), (10, 0xe01c0380700c010000000000),
    (10, 0x701602c29018010000000000), (10, 0xe03103807010020040000000),
    (10, 0xc42a07007010020040000000)]

/-- The far points of `x` carry a hard chart. -/
def Hard (R : C.Rep X) (x : X) : Prop := ∃ f g, (f, g) ∈ charts ∧ Nonempty (Chart R x f g)

/-- The least number of far neighbours of a far point in a hard chart on `f` vertices. -/
def minDeg (f : ℕ) : ℕ := if f = 10 then 3 else if f = 7 then 1 else 2

/-- A graph on `f` vertices with `t` incidences is sparse. -/
def flowCase (f t : ℕ) : Prop :=
  (f = 7 ∧ t ≤ 16) ∨ (f = 8 ∧ t ≤ 20) ∨ (f = 9 ∧ t ≤ 24) ∨ (f = 10 ∧ t ≤ 30)

/-- The check of one hard chart. -/
def good (fg : ℕ × ℕ) : Bool :=
  decide ((fg.1 = 7 ∧ (∑ i : Fin fg.1, rowSize fg.2 i) ≤ 16) ∨
    (fg.1 = 8 ∧ (∑ i : Fin fg.1, rowSize fg.2 i) ≤ 20) ∨
    (fg.1 = 9 ∧ (∑ i : Fin fg.1, rowSize fg.2 i) ≤ 24) ∨
    (fg.1 = 10 ∧ (∑ i : Fin fg.1, rowSize fg.2 i) ≤ 30)) &&
    decide (∀ i : Fin fg.1, minDeg fg.1 ≤ rowSize fg.2 i)

theorem all_good : charts.all good = true := by decide +kernel

theorem chartGood {f g : ℕ} (h : (f, g) ∈ charts) :
    flowCase f (∑ i : Fin f, rowSize g i) ∧ (∀ i : Fin f, minDeg f ≤ rowSize g i) := by
  have z := List.all_eq_true.mp all_good (f, g) h
  simpa [good, flowCase] using z

/-- A hard chart is sparse. -/
theorem costly (R : C.Rep X) (x : X) (h : Hard R x) :
    flowCase (ball R x 4).card (mass R 3 x 4 4) := by
  obtain ⟨f, g, mem, ⟨ch⟩⟩ := h
  have size := Fintype.card_congr (chartEquiv ch)
  have fc : (ball R x 4).card = f := by
    rw [Fintype.card_fin, Fintype.card_coe] at size
    exact size.symm
  rw [fc, chart_total R x ch]
  exact (chartGood mem).1

/-- The arithmetic consequences of a `Record` with a sparse far shell, for `n` points and shells
of sizes `a`, `b` and `f` at the atoms `a`, `b` and `d`. -/
def Budget (n a b f : ℕ) : Prop :=
  6 + a + b + f = n ∧ 6 ≤ a ∧ 6 ≤ b ∧ a ≤ 10 ∧ b ≤ 10 ∧ n + 4 ≤ 5 * a ∧ n + 4 ≤ 5 * b ∧
  ∃ aa bb c fa fb t : ℕ, Even aa ∧ Even bb ∧ a ≤ aa ∧ b ≤ bb ∧ a ≤ c ∧ b ≤ c ∧
    a ≤ fa ∧ b ≤ fb ∧ f ≤ fa ∧ f ≤ fb ∧ aa + c + fa + 10 = 5 * a ∧ bb + c + fb + 10 = 5 * b ∧
    fa + fb + t = 5 * f ∧ ((f = 7 ∧ t ≤ 16) ∨ (f = 8 ∧ t ≤ 20) ∨ (f = 9 ∧ t ≤ 24) ∨
      (f = 10 ∧ t ≤ 30))

theorem budget {n : ℕ} {D : NatRow} {M : Color → NatRow} (r : Record n D M)
    (c : flowCase (D 4) (M 4 4)) : Budget n (D 1) (D 2) (D 4) := by
  have cap1 := r.bounds 1 3
  have cap2 := r.bounds 2 3
  have ca := r.bounds 3 1
  have cb := r.bounds 3 2
  change _ * 1 ≤ _ ∧ _ ≤ _ * 2 at cap1 cap2
  change _ * 2 ≤ _ ∧ _ ≤ _ * 2 at ca cb
  have ea := r.balance 1 3
  have eb := r.balance 2 3
  have near := r.near
  have zero := r.zero
  have part := r.part
  refine ⟨by omega, r.minA, r.minB, by omega, by omega, r.coverA, r.coverB,
    M 1 1, M 2 2, M 1 2, M 1 4, M 2 4, M 4 4, r.even 1, r.even 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, c⟩
  · have h := (r.bounds 1 1).1
    change D 1 * 1 ≤ M 1 1 at h
    simpa using h
  · have h := (r.bounds 2 2).1
    change D 2 * 1 ≤ M 2 2 at h
    simpa using h
  · have h := (r.bounds 1 2).1
    change D 1 * 1 ≤ M 1 2 at h
    simpa using h
  · rw [r.balance 1 2]
    have h := (r.bounds 2 1).1
    change D 2 * 1 ≤ M 2 1 at h
    simpa using h
  · have h := (r.bounds 1 4).1
    change D 1 * 1 ≤ M 1 4 at h
    simpa using h
  · have h := (r.bounds 2 4).1
    change D 2 * 1 ≤ M 2 4 at h
    simpa using h
  · rw [r.balance 1 4]
    have h := (r.bounds 4 1).1
    change D 4 * 1 ≤ M 4 1 at h
    simpa using h
  · rw [r.balance 2 4]
    have h := (r.bounds 4 2).1
    change D 4 * 1 ≤ M 4 2 at h
    simpa using h
  · have q := r.total 1
    have z := (r.bounds 1 0).2
    change _ ≤ _ * 0 at z
    omega
  · have q := r.total 2
    have z := (r.bounds 2 0).2
    change _ ≤ _ * 0 at z
    have e := r.balance 2 1
    omega
  · have q := r.total 4
    have z := (r.bounds 4 0).2
    change _ ≤ _ * 0 at z
    have e := r.balance 4 1
    have e' := r.balance 4 2
    have zz := (r.bounds 4 3).2
    change _ ≤ _ * 0 at zz
    omega

omit [DecidableEq X] in
/-- A representation in which a point has a hard chart has at least 27 points. -/
theorem lower (R : C.Rep X) (x : X) (h : Hard R x) : 27 ≤ Fintype.card X := by
  classical
  obtain ⟨part, ma, mb, _, _, _, _, aa, bb, c, fa, fb, t, _, _, q1, q2, q3, q4, q5, q6, q7, q8, s1,
    s2, s3, chart⟩ := budget (book R x) (costly R x h)
  rcases chart with z | z | z | z <;> omega

/-- The possible sizes of the shells of `a`, `b` and `d` with 28 points. -/
def Profiles28 : List (ℕ × ℕ × ℕ) := [(7, 7, 8), (7, 8, 7), (8, 7, 7)]

theorem allowed28 {a b f : ℕ} (r : Budget 28 a b f) : (a, b, f) ∈ Profiles28 := by
  obtain ⟨part, la, lb, ha, hb, ca, cb, aa, bb, c, fa, fb, t, ⟨u, hu⟩, ⟨v, hv⟩, q1, q2, q3, q4,
    q5, q6, q7, q8, s1, s2, s3, chart⟩ := r
  interval_cases a <;> interval_cases b <;>
    rcases chart with ⟨rfl, cap⟩ | ⟨rfl, cap⟩ | ⟨rfl, cap⟩ | ⟨rfl, cap⟩ <;>
    first | decide +kernel | omega

/-- The possible sizes of the shells of `a`, `b` and `d` with 30 points. -/
def Profiles30 : List (ℕ × ℕ × ℕ) :=
  [(7, 7, 10), (7, 8, 9), (7, 9, 8), (7, 10, 7), (8, 7, 9), (8, 8, 8), (8, 9, 7), (9, 7, 8),
    (9, 8, 7), (10, 7, 7)]

theorem allowed30 {a b f : ℕ} (r : Budget 30 a b f) : (a, b, f) ∈ Profiles30 := by
  obtain ⟨part, la, lb, ha, hb, ca, cb, aa, bb, c, fa, fb, t, ⟨u, hu⟩, ⟨v, hv⟩, q1, q2, q3, q4,
    q5, q6, q7, q8, s1, s2, s3, chart⟩ := r
  interval_cases a <;> interval_cases b <;>
    rcases chart with ⟨rfl, cap⟩ | ⟨rfl, cap⟩ | ⟨rfl, cap⟩ | ⟨rfl, cap⟩ <;>
    first | decide +kernel | omega

/-- The possible sizes of the shells of `a`, `b` and `d` with 32 points. -/
def Profiles32 : List (ℕ × ℕ × ℕ) :=
  [(8, 8, 10), (8, 9, 9), (8, 10, 8), (9, 8, 9), (9, 9, 8), (9, 10, 7), (10, 8, 8), (10, 9, 7)]

theorem allowed32 {a b f : ℕ} (r : Budget 32 a b f) : (a, b, f) ∈ Profiles32 := by
  obtain ⟨part, la, lb, ha, hb, ca, cb, aa, bb, c, fa, fb, t, ⟨u, hu⟩, ⟨v, hv⟩, q1, q2, q3, q4,
    q5, q6, q7, q8, s1, s2, s3, chart⟩ := r
  interval_cases a <;> interval_cases b <;>
    rcases chart with ⟨rfl, cap⟩ | ⟨rfl, cap⟩ | ⟨rfl, cap⟩ | ⟨rfl, cap⟩ <;>
    first | decide +kernel | omega

/-- The possible sizes of the shells of `a`, `b` and `d` with 34 points. -/
def Profiles34 : List (ℕ × ℕ × ℕ) :=
  [(8, 10, 10), (9, 9, 10), (9, 10, 9), (10, 8, 10), (10, 9, 9), (10, 10, 8)]

theorem allowed34 {a b f : ℕ} (r : Budget 34 a b f) : (a, b, f) ∈ Profiles34 := by
  obtain ⟨part, la, lb, ha, hb, ca, cb, aa, bb, c, fa, fb, t, ⟨u, hu⟩, ⟨v, hv⟩, q1, q2, q3, q4,
    q5, q6, q7, q8, s1, s2, s3, chart⟩ := r
  interval_cases a <;> interval_cases b <;>
    rcases chart with ⟨rfl, cap⟩ | ⟨rfl, cap⟩ | ⟨rfl, cap⟩ | ⟨rfl, cap⟩ <;>
    first | decide +kernel | omega

end Bounded2997

end Cslib.RelationAlgebra
