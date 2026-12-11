/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.BoundedStars
public import Solution.Theory.FarFrames
public import Solution.Theory.StarTypes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# The algebra $2963_{3013}$ has only small representations

The algebra $2963_{3013}$ has the atoms `a, b, c, d` (coded `1` to `4`) and the diversity cycles
`ddd abb baa acc caa add daa bcc cbb dbb cdd abc abd acd bcd`. Its atoms satisfy
`Solution.Theory.BoundedStars.Laws` with the star atom `c` and the far atom `d`, so that a
representation is finite and each point has four or five `c`-neighbours. This file reduces
non-representability to finitely many finite checks, which are generated in
`Solution.Catalog.Atoms5.S4N0.RA2963`:

* Every point has exactly five `c`-neighbours (`five_of_four`), when a point with four
  `c`-neighbours is impossible for each of the three ways to colour the edges between them
  (`FourExcluded`; `Solution.Theory.StarTypes`). The neighbours then form a pentagon of `a` and
  `b` (`orderedStar`).
* Counting shows that the far points of a point `x` (those at the atom `d`) are at least four
  (`fourFar`) and at most seven (`far_seven`), and that there are at most 32 points
  (`walk_bounds`).
* The graph of `c` on the far points of `x` is a graph of the census of
  `Solution.Theory.FarGraphs` (`indexed`) in which every vertex has one or two neighbours
  (`goodChart`). For each such graph with four, five or six vertices, a board
  (`Solution.Theory.Bounded`) with a frame (`makeFrame`, `Solution.Theory.FarFrames`) has no
  model (`SizeExcluded`). Then every point has exactly seven far points, so that at most three
  far points have a single far neighbour (`leaf_bound`); this excludes three graphs on seven
  vertices (`exclude_leaves`), and four more are excluded by boards.

The argument and the boards are due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2963

open Bounded Finset

/-- The code of the atom structure of $2963_{3013}$. -/
abbrev C : CycleCode := ⟨5, IntegralAtom.convCode 4, 0x1bb3bd0b1fde43bdbf13def745041041⟩

/-- The roles of the atoms: `a`, `b`, the star atom `c` and the far atom `d`. -/
abbrev P : Colors := ⟨1, 2, 3, 4⟩

theorem laws : Laws C P := by decide +kernel

variable {X : Type} [Fintype X]

/-- The points at the atom `a` from `x`. -/
abbrev shell (R : C.Rep X) (x : X) (a : ℕ) : Finset X := univ.filter fun y => R.L x y = a

/-- Every point has five `c`-neighbours. -/
def Five (R : C.Rep X) : Prop := ∀ x, (shell R x 3).card = 5

/-! ### Five neighbours -/

/-- The atoms of the five points of a point and four `c`-neighbours, in the three ways to colour
the edges between the neighbours by `a` and `b` such that each neighbour has both colours and
there is no monochromatic triangle: a path of three edges of each colour, or a cycle of four of
`a` with diagonals `b`, or the converse. Row `i` is a number whose digit `j` in base 5 is the
atom from `i` to `j`. -/
def fourShape (t : Fin 3) (i j : Fin 5) : Fin 5 :=
  decode ((![![0x924, 0x57b, 0x373, 0x2ab, 0xa3], ![0x924, 0x57b, 0x373, 0x51c, 0x120],
    ![0x924, 0x5f8, 0x5e4, 0x2b0, 0xbc]] : Fin 3 → Fin 5 → ℕ) t i) j

/-- No point of a representation has exactly four `c`-neighbours, with each colouring. -/
def FourExcluded : Prop :=
  ∀ (t : Fin 3) {X : Type} (R : C.Rep X), (∀ x y, R.L x y = R.L y x) →
    FourFrame R 3 (fourShape t) → False

/-- The first end of the pair `p` of four points. -/
def pairLeft (p : Fin 6) : Fin 4 := (#[0, 0, 0, 1, 1, 2] : Array (Fin 4))[p.val]!

/-- The second end of the pair `p` of four points. -/
def pairRight (p : Fin 6) : Fin 4 := (#[1, 2, 3, 2, 3, 3] : Array (Fin 4))[p.val]!

/-- The pair of two points of four. -/
def pairOf (i j : Fin 4) : Fin 6 :=
  (#[0, 0, 1, 2, 0, 0, 3, 4, 1, 3, 0, 5, 2, 4, 5, 0] : Array (Fin 6))[4 * i.val + j.val]!

/-- The permutations of four points. -/
def perm4 (t : Fin 24) (i : Fin 4) : Fin 4 :=
  (#[0, 1, 2, 3, 0, 1, 3, 2, 0, 2, 1, 3, 0, 2, 3, 1, 0, 3, 1, 2, 0, 3, 2, 1, 1, 0, 2, 3, 1, 0, 3,
    2, 1, 2, 0, 3, 1, 2, 3, 0, 1, 3, 0, 2, 1, 3, 2, 0, 2, 0, 1, 3, 2, 0, 3, 1, 2, 1, 0, 3, 2, 1,
    3, 0, 2, 3, 0, 1, 2, 3, 1, 0, 3, 0, 1, 2, 3, 0, 2, 1, 3, 1, 0, 2, 3, 1, 2, 0, 3, 2, 0, 1, 3,
    2, 1, 0] : Array (Fin 4))[4 * t.val + i.val]!

/-- The atom between two of four points, for a colouring of the pairs. -/
def fourVal (w : Fin 6 → Bool) (i j : Fin 4) : Fin 5 :=
  if i = j then 0 else if w (pairOf i j) then 1 else 2

/-- A colouring without monochromatic triangles in which each point has both colours. -/
def fourGood (w : Fin 6 → Bool) : Prop :=
  (∀ i j k : Fin 4, ¬(fourVal w i j = 1 ∧ fourVal w j k = 1 ∧ fourVal w i k = 1) ∧
    ¬(fourVal w i j = 2 ∧ fourVal w j k = 2 ∧ fourVal w i k = 2)) ∧
  ∀ i, (∃ j, fourVal w j i = 1) ∧ ∃ j, fourVal w j i = 2

instance (w : Fin 6 → Bool) : Decidable (fourGood w) := by
  unfold fourGood
  infer_instance

theorem reordered (w : Fin 6 → Bool) (h : fourGood w) :
    ∃ s : Fin 3, ∃ t : Fin 24, ∀ i j,
      fourVal w (perm4 t i) (perm4 t j) = fourShape s i.succ j.succ := by
  have test : ∀ a b c d e f : Bool, fourGood ![a, b, c, d, e, f] →
      ∃ s : Fin 3, ∃ t : Fin 24, ∀ i j,
        fourVal ![a, b, c, d, e, f] (perm4 t i) (perm4 t j) = fourShape s i.succ j.succ := by
    decide +kernel
  have eta : ![w 0, w 1, w 2, w 3, w 4, w 5] = w := by
    funext i
    fin_cases i <;> rfl
  have ok := test (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (by rw [eta]; exact h)
  simpa only [eta] using ok

/-- A point with exactly four `c`-neighbours `u i` is impossible. -/
theorem exclude_four (four : FourExcluded) {X : Type} (R : C.Rep X) (G : StarGraph R.L P)
    (x : X) (u : Fin 4 → X) (near : ∀ i, R.L x (u i) = 3) (inj : Function.Injective u)
    (full : ∀ y, R.L x y = 3 → ∃ i, u i = y) : False := by
  let raw (p : Fin 6) := decide (R.L (u (pairLeft p)) (u (pairRight p)) = 1)
  have obs (i j : Fin 4) : R.L (u i) (u j) = (fourVal raw i j).val := by
    by_cases eq : i = j
    · subst j
      simp [fourVal, (R.eq_zero_iff _ _).2 rfl]
    · have d := G.two x (u i) (u j) (fun e => eq (inj e)) (near _) (near _)
      change R.L (u i) (u j) = 1 ∨ R.L (u i) (u j) = 2 at d
      have enum : ∀ i j : Fin 4, i ≠ j →
          (pairLeft (pairOf i j) = i ∧ pairRight (pairOf i j) = j) ∨
          (pairLeft (pairOf i j) = j ∧ pairRight (pairOf i j) = i) := by decide +kernel
      have ordered :
          R.L (u (pairLeft (pairOf i j))) (u (pairRight (pairOf i j))) = R.L (u i) (u j) := by
        rcases enum i j eq with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
        · rw [a, b]
          apply G.sym
      rcases d with h | h <;> simp [fourVal, eq, raw, ordered, h]
  have ready : fourGood raw := by
    constructor
    · intro i j k
      have t := G.triangle (u i) (u j) (u k)
      constructor
      · rintro ⟨a, b, c⟩
        apply t.1
        exact ⟨(obs i j).trans (congrArg Fin.val a), (obs j k).trans (congrArg Fin.val b),
          (obs i k).trans (congrArg Fin.val c)⟩
      · rintro ⟨a, b, c⟩
        apply t.2
        exact ⟨(obs i j).trans (congrArg Fin.val a), (obs j k).trans (congrArg Fin.val b),
          (obs i k).trans (congrArg Fin.val c)⟩
    · intro i
      obtain ⟨z, p, q⟩ := G.both x (u i) (near i) 1 (.inl rfl)
      obtain ⟨j, rfl⟩ := full z p
      obtain ⟨z, p, r⟩ := G.both x (u i) (near i) 2 (.inr rfl)
      obtain ⟨k, rfl⟩ := full z p
      exact ⟨⟨j, Fin.ext ((obs j i).symm.trans q)⟩, ⟨k, Fin.ext ((obs k i).symm.trans r)⟩⟩
  obtain ⟨s, t, edges⟩ := reordered raw ready
  let vertices : Fin 5 → X := Fin.cases x (fun i => u (perm4 t i))
  have zero : ∀ s : Fin 3, (fourShape s 0 0).val = 0 ∧ ∀ i : Fin 4,
      (fourShape s 0 i.succ).val = 3 ∧ (fourShape s i.succ 0).val = 3 := by decide +kernel
  let B : FourFrame R 3 (fourShape s) := {
    v := vertices
    edges := by
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact ((R.eq_zero_iff _ _).2 rfl).trans (zero s).1.symm
        · exact (near _).trans ((zero s).2 j).1.symm
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact (G.sym _ x).trans ((near _).trans ((zero s).2 i).2.symm)
        · exact (obs _ _).trans (congrArg Fin.val (edges i j))
    full := by
      intro y h
      obtain ⟨i, eq⟩ := full y h
      have sur : ∀ t : Fin 24, ∀ i : Fin 4, ∃ j, perm4 t j = i := by decide +kernel
      obtain ⟨j, hj⟩ := sur t i
      exact ⟨j, eq.symm.trans (congrArg u hj.symm)⟩ }
  exact four s R G.sym B

/-- Every point has five `c`-neighbours. -/
theorem five_of_four (four : FourExcluded) (R : C.Rep X) : Five R := by
  classical
  intro x
  let G := graph R laws
  let S := {z : X // R.L x z = 3}
  have bounds := valency G x
  change 4 ≤ Fintype.card S ∧ Fintype.card S ≤ 5 at bounds
  suffices h : Fintype.card S = 5 by
    change Fintype.card {z : X // R.L x z = 3} = 5 at h
    simpa only [Fintype.card_subtype] using h
  by_contra h
  have size : Fintype.card S = 4 := by omega
  let e : S ≃ Fin 4 := Fintype.equivFinOfCardEq size
  let u (i : Fin 4) : X := (e.symm i).val
  apply exclude_four four R G x u (fun i => (e.symm i).property)
  · intro i j eq
    apply e.symm.injective
    exact Subtype.ext eq
  · intro y hy
    exact ⟨e ⟨y, hy⟩, congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)⟩

/-- The number of points is even, and `4` divides the sum of the numbers of far points. -/
theorem degree_parity (R : C.Rep X) (hfive : Five R) :
    Even (Fintype.card X) ∧ 4 ∣ ∑ x, (shell R x 4).card := by
  have more : ∀ u : Fin C.k, u.val = 1 ∨ u.val = 2 →
      C.cyc 3 1 u = true ∧ C.cyc 3 2 u = true ∧ C.cyc 3 4 u = true ∧ C.cyc 3 3 u = true := by
    decide +kernel
  have only : ∀ u : Fin C.k, u.val ≠ 0 → C.cyc 3 3 u = true → u.val = 1 ∨ u.val = 2 := by
    decide +kernel
  obtain ⟨even, h⟩ := degree_balance R rfl (graph R laws).sym more only hfive
  exact ⟨even, far_degree_divisibility even h⟩

/-! ### Bounds -/

/-- The roles of the atoms on the edges from the middle shell: `a`, `b` and `c`. -/
def escapeRow (_ : Bool) (j : Fin 3) : Fin 5 := ⟨j.val + 1, by omega⟩

theorem escape : Escape C P escapeRow := by decide +kernel

/-- Around a point `x`: at most 12 far points, at most 38 points, and every point has at most
two `c`-neighbours among the far points. -/
theorem shell_bounds [DecidableEq X] (R : C.Rep X) (hfive : Five R) (x : X) :
    let f := (univ.filter fun y => (R.L x y) = 4).card
    f ≤ 12 ∧ Fintype.card X ≤ 38 ∧ (Fintype.card X = 38 → f = 12) ∧ ∀ v,
      ((univ.filter fun y => (R.L v y) = 3) ∩
       (univ.filter fun y => (R.L x y) = 4)).card ≤ 2 := by
  classical
  let G := graph R laws
  let N (v : X) := univ.filter fun y => R.L v y = 3
  let M := univ.filter fun y => R.L x y = 1 ∨ R.L x y = 2
  let F := univ.filter fun y => R.L x y = 4
  have hit (v y) : y ∈ N v ↔ R.L v y = 3 := by simp [N]
  have far (y) : y ∈ F ↔ R.L x y = 4 := by simp [F]
  have cap (v) : (N v ∩ F).card ≤ 2 := by
    by_contra! h
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp h
    have col (u w : X) (p : u ∈ N v ∩ F) (q : w ∈ N v ∩ F) (ne : u ≠ w) : R.L u w = 1 := by
      obtain ⟨nv, fv⟩ := mem_inter.mp p
      obtain ⟨nw, fw⟩ := mem_inter.mp q
      apply (G.two v u w ne ((hit _ _).1 nv) ((hit _ _).1 nw)).resolve_right
      intro h
      have t := R.cyc u w x
      rw [G.sym u x, (far _).1 fv, (far _).1 fw, h] at t
      contradiction
    exact (G.triangle a b c).1 ⟨col a b ha hb ab, col b c hb hc bc, col a c ha hc ac⟩
  have incoming (v : X) (hv : R.L x v = 4) : 3 ≤ (N v ∩ M).card := by
    have cover : N v ⊆ (N v ∩ F) ∪ (N v ∩ M) := by
      intro u hu
      have t := R.cyc x v u
      rw [G.sym u v, (hit _ _).1 hu, hv] at t
      rcases G.palette x u with z | z | z | z | z
      · rw [z] at t; contradiction
      · rw [z] at t; contradiction
      · exact mem_union_right _ (mem_inter.mpr ⟨hu, by simp [M, z]⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hu, by simp [M, z]⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hu, (far _).2 z⟩)
    have sz := (card_le_card cover).trans (card_union_le _ _)
    have five : (N v).card = 5 := hfive v
    have := cap v
    omega
  obtain ⟨m, h, size⟩ := shell_budget R G rfl (by decide) x escapeRow escape 3 incoming
  change M.card ≤ 20 at m
  change 3 * F.card ≤ 2 * M.card at h
  change Fintype.card X ≤ 6 + M.card + F.card at size
  obtain ⟨k, hk⟩ := (degree_parity R hfive).1
  have dis₁ : Disjoint M F := by
    rw [disjoint_left]; intro y hy h; rcases (mem_filter.mp hy).2 with col | col <;> have :=
      (far _).1 h <;> omega
  have dis₂ : Disjoint (N x) (M ∪ F) := by
    rw [disjoint_left]; intro y hy h; have v := (hit _ _).1 hy
    rcases mem_union.mp h with h | h
    · rcases (mem_filter.mp h).2 with col | col <;> omega
    · have := (far _).1 h; omega
  have sub : N x ∪ (M ∪ F) ⊆ univ.erase x := by
    intro y hy; apply mem_erase.mpr; refine ⟨?_, mem_univ _⟩
    intro eq; subst y; simp [N, M, F, (R.eq_zero_iff x x).2 rfl] at hy
  have lower := card_le_card sub
  rw [card_union_of_disjoint dis₂, card_union_of_disjoint dis₁, card_erase_of_mem (mem_univ _),
      card_univ] at lower
  have five : (N x).card = 5 := hfive x
  have bound : F.card ≤ 12 := by omega
  exact ⟨bound, by omega, fun ord => by change F.card = 12; omega, cap⟩

/-- The arithmetic that bounds the number of points by 32. -/
theorem cutoff (n a b f : ℕ) (even : Even n) (upper : n ≤ 38) (ac : a ≤ 10)
    (bc : b ≤ 10) (fc : f ≤ 12) (size : n = 6 + a + b + f)
    (h : f * b + 2 * n + 8 ≤ 7 * f + 10 * b ∧ f * b + n + 4 ≤ 8 * f + 5 * b) : n ≤ 32 := by
  have check : ∀ k : Fin 20, ∀ v : Fin 11, ∀ w : Fin 13,
      (2 * k.val ≤ 16 + v.val + w.val) →
      w.val * v.val + 4 * k.val + 8 ≤ 7 * w.val + 10 * v.val →
      w.val * v.val + 2 * k.val + 4 ≤ 8 * w.val + 5 * v.val → 2 * k.val ≤ 32 := by decide +kernel
  obtain ⟨k, hk⟩ := even
  have ht := check ⟨k, by omega⟩ ⟨b, by omega⟩ ⟨f, by omega⟩
  simp only at ht
  omega

/-- At most 32 points, and at most eight far points. -/
theorem walk_bounds (R : C.Rep X) (hfive : Five R) (x : X) :
    Fintype.card X ≤ 32 ∧ (univ.filter fun y => (R.L x y) = 4).card ≤ 8 := by
  classical
  let G := graph R laws
  let N (v : X) := univ.filter fun y => R.L v y = 3
  let S (c : ℕ) := univ.filter fun y => R.L x y = c
  let U := (S 1 ∪ S 2) ∪ S 4
  let f (v : X) := (N v ∩ S 4).card
  let b (v : X) := (N v ∩ S 2).card
  have nn (v y) : y ∈ N v ↔ R.L v y = 3 := by simp [N]
  have ss (c y) : y ∈ S c ↔ R.L x y = c := by simp [S]
  have sym (v y) : v ∈ N y ↔ y ∈ N v := by simp only [nn, G.sym v y]
  have five (v) : (N v).card = 5 := hfive v
  obtain ⟨fc, upper, _, cap_f⟩ := shell_bounds R hfive x
  change (S 4).card ≤ 12 at fc
  change ∀ v, f v ≤ 2 at cap_f
  have distinct {a c : ℕ} (ne : a ≠ c) : Disjoint (S a) (S c) := by
    rw [disjoint_left]; intro v ha hc; exact ne (((ss _ _).1 ha).symm.trans ((ss _ _).1 hc))
  have unique : S 0 = {x} := by ext v; simp [ss, R.eq_zero_iff, eq_comm]
  have su (v) : v ∈ U ↔ R.L x v = 1 ∨ R.L x v = 2 ∨ R.L x v = 4 := by
    simp [U, ss]
  have dis : Disjoint U (S 3 ∪ S 0) := by
    rw [disjoint_left]; intro y hu h
    rcases (su _).1 hu with z | z | z <;> rcases mem_union.mp h with h | h <;> have :=
      (ss _ _).1 h <;> omega
  have union : U ∪ (S 3 ∪ S 0) = univ := by
    ext v; have h : R.L x v < 5 := R.lt _ _
    simp only [mem_union, su, ss, mem_univ, iff_true]; omega
  have split (g : X → ℕ) : ∑ v, g v = (∑ v ∈ U, g v) + (∑ v ∈ N x, g v) + g x := by
    rw [← union, sum_union dis, sum_union (distinct (by decide : (3:ℕ) ≠ 0)), unique]
    simp [S, N, Nat.add_assoc]
  have cardinal := split (fun _ => 1)
  simp only [sum_const, card_univ, Nat.nsmul_eq_mul, Nat.mul_one, five] at cardinal
  have usize : U.card = (S 1).card + (S 2).card + (S 4).card := by
    change ((S 1 ∪ S 2) ∪ S 4).card = _
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨distinct (by decide), distinct
        (by decide)⟩),
      card_union_of_disjoint (distinct (by decide))]
  have ab_cap (v : X) (q : ℕ) (hq : q = 1 ∨ q = 2) : (N v ∩ S q).card ≤ 2 := by
    by_contra! h
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp h
    have col (i j : X) (hi : i ∈ N v ∩ S q) (hj : j ∈ N v ∩ S q) (ne : i ≠ j) :
        R.L i j = if q = 1 then 2 else 1 := by
      obtain ⟨ia, ib⟩ := mem_inter.mp hi; obtain ⟨ja, jb⟩ := mem_inter.mp hj
      have two := G.two v i j ne ((nn _ _).1 ia) ((nn _ _).1 ja)
      rcases hq with rfl | rfl
      · exact two.resolve_left fun h => (G.triangle x i j).1 ⟨(ss _ _).1 ib, h, (ss _ _).1 jb⟩
      · exact two.resolve_right fun h => (G.triangle x i j).2 ⟨(ss _ _).1 ib, h, (ss _ _).1 jb⟩
    have h₁ := col a b ha hb ab; have h₂ := col b c hb hc bc; have h₃ := col a c ha hc ac
    rcases hq with rfl | rfl
    · exact (G.triangle a b c).2 ⟨h₁, h₂, h₃⟩
    · exact (G.triangle a b c).1 ⟨h₁, h₂, h₃⟩
  have near (v : X) (hv : v ∈ N x) : (N v ∩ S 1).card = 2 ∧ b v = 2 ∧ f v = 0 := by
    have neighbors (y : X) (hy : y ∈ N v) : y = x ∨ y ∈ S 1 ∨ y ∈ S 2 := by
      by_cases eq : y = x
      · exact .inl eq
      · have t := G.two v x y (Ne.symm eq) ((nn _ _).1 ((sym v x).1 hv)) ((nn _ _).1 hy)
        exact .inr (by simpa only [ss] using t)
    have sub : N v ⊆ {x} ∪ (N v ∩ S 1) ∪ (N v ∩ S 2) := by
      intro y hy; rcases neighbors y hy with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr h))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hy, h⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hy, h⟩)
    have count := card_le_card sub
    have u₁ := card_union_le ({x} : Finset X) (N v ∩ S 1)
    have u₂ := card_union_le ({x} ∪ (N v ∩ S 1)) (N v ∩ S 2)
    simp only [five, card_singleton] at count u₁ u₂
    have no : N v ∩ S 4 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have yy := (ss _ _).1 (mem_inter.mp hy).2
      rcases neighbors y (mem_inter.mp hy).1 with eq | h | h
      · rw [eq, (R.eq_zero_iff x x).2 rfl] at yy; contradiction
      all_goals have := (ss _ _).1 h; omega
    have p := ab_cap v 1 (.inl rfl); have q := ab_cap v 2 (.inr rfl)
    exact ⟨by omega, by change (N v ∩ S 2).card = 2; omega, by simp [f, no]⟩
  have shell_cap (q : ℕ) (hq : q = 1 ∨ q = 2) : (S q).card ≤ 10 := by
    have p (v) (hv : v ∈ S q) : 1 ≤ (N v ∩ N x).card := by
      obtain ⟨w, xw, wv⟩ := G.mid x v (by rw [(ss _ _).1 hv]; exact hq)
      exact card_pos.mpr ⟨w, mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans wv), (nn _ _).2 xw⟩⟩
    have count := sum_le_sum p
    rw [exchange N (S q) (N x) sym] at count
    have hi := sum_le_sum (fun v (_ : v ∈ N x) => ab_cap v q hq)
    simpa [five] using count.trans hi
  have fx : f x = 0 := by simp [f, show N x = S 3 from rfl, Finset.disjoint_iff_inter_eq_empty.mp
      (distinct (by decide : (3:ℕ) ≠ 4))]
  have bx : b x = 0 := by simp [b, show N x = S 3 from rfl, Finset.disjoint_iff_inter_eq_empty.mp
      (distinct (by decide : (3:ℕ) ≠ 2))]
  have fsum : ∑ v ∈ U, f v = 5 * (S 4).card := by
    have h := sum_in N sym five (S 4)
    change ∑ v, f v = _ at h
    rw [split, fx, sum_eq_zero (fun v hv => (near v hv).2.2)] at h; simpa using h
  have bsum : (∑ v ∈ U, b v) + 10 = 5 * (S 2).card := by
    have h := sum_in N sym five (S 2)
    change ∑ v, b v = _ at h
    rw [split, bx, sum_congr (s₁ := N x) rfl (fun v hv => (near v hv).2.1)] at h
    simpa [five] using h
  have walk (y : X) (hy : y ∈ S 4) (z : X) (hz : z ∈ S 2) :
      z ∈ N y ∨ ∃ w ∈ N y, z ∈ N w := by
    have t := R.cyc y z x
    rw [G.sym y x, (ss _ _).1 hy, (ss _ _).1 hz] at t
    have nz : R.L y z ≠ 0 := by
      intro zero; have eq := (R.eq_zero_iff _ _).1 zero
      have p := (ss _ _).1 hy; have q := (ss _ _).1 hz; rw [eq] at p; omega
    rcases G.palette y z with h | h | h | h | h
    · contradiction
    · exact .inl ((nn _ _).2 h)
    · obtain ⟨w, p, q⟩ := G.mid y z (.inl h); exact .inr ⟨w, (nn _ _).2 p, (nn _ _).2 q⟩
    · obtain ⟨w, p, q⟩ := G.mid y z (.inr h); exact .inr ⟨w, (nn _ _).2 p, (nn _ _).2 q⟩
    · rw [h] at t; contradiction
  have paths := two_steps N (S 4) (S 2) sym walk
  change (S 4).card * (S 2).card ≤ (∑ v ∈ S 4, b v) + ∑ v, f v * b v at paths
  rw [split, fx, sum_eq_zero (s := N x) (fun v hv => by rw [(near v hv).2.2]; simp)] at paths
  have degree := sum_le_sum (fun v (_ : v ∈ S 4) => ab_cap v 2 (.inr rfl))
  change (∑ v ∈ S 4, b v) ≤ _ at degree
  simp only [sum_const, Nat.nsmul_eq_mul] at degree
  have positive (v) (hv : v ∈ U) : 1 ≤ b v := by
    obtain ⟨w, hw, kw⟩ := R.wit x v 2 3 (by decide) (by decide) (by
      rcases (su _).1 hv with z | z | z <;> rw [z] <;> decide)
    exact card_pos.mpr ⟨w, mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans kw), (ss _ _).2 hw⟩⟩
  have middle (v : X) (hv : v ∈ U) (out : v ∉ S 4) : f v + b v ≤ 3 := by
    have col := (su _).1 hv
    have notfar := mt (ss 4 v).2 out
    have mid : R.L x v = 1 ∨ R.L x v = 2 := by omega
    obtain ⟨a, xa, av⟩ := R.wit x v 1 3 (by decide) (by decide)
        (by rcases mid with z | z <;> rw [z] <;> decide)
    obtain ⟨c, xc, cv⟩ := G.mid x v mid
    have ac : a ≠ c := by intro eq; rw [eq, xc] at xa; contradiction
    have sub : ({a, c} : Finset X) ∪ ((N v ∩ S 4) ∪ (N v ∩ S 2)) ⊆ N v := by
      intro w hw
      rcases mem_union.mp hw with h | h
      · simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl <;> exact (nn _ _).2 ((G.sym _ _).trans (by assumption))
      · rcases mem_union.mp h with h | h <;> exact (mem_inter.mp h).1
    have d₁ : Disjoint (N v ∩ S 4) (N v ∩ S 2) := (distinct (by decide :
        (4:ℕ) ≠ 2)).mono inter_subset_right inter_subset_right
    have d₂ : Disjoint ({a, c} : Finset X) ((N v ∩ S 4) ∪ (N v ∩ S 2)) := by
      rw [disjoint_left]; intro w h hw; simp only [mem_insert, mem_singleton] at h
      change R.L x c = 3 at xc
      rcases mem_union.mp hw with g | g <;> have wlab := (ss _ _).1
          (mem_inter.mp g).2 <;> rcases h with rfl | rfl <;> omega
    have h := card_le_card sub
    rw [card_union_of_disjoint d₂, card_union_of_disjoint d₁, card_pair ac, five] at h
    change (N v ∩ S 4).card + (N v ∩ S 2).card ≤ 3
    omega
  have est := estimate U (S 4) f b (S 2).card (Fintype.card X)
      (by intro v hv; exact mem_union_right _ hv)
    (by omega) fsum bsum (fun v hv => ⟨cap_f v, positive v hv, ab_cap v 2 (.inr rfl),
        middle v hv⟩) (by omega)
  refine ⟨cutoff _ _ _ _ (degree_parity R hfive).1 upper
    (shell_cap 1 (.inl rfl)) (shell_cap 2 (.inr rfl)) fc (by omega) est, ?_⟩
  change (S 4).card ≤ 8
  by_contra! many
  have common (z : X) (hz : z ∈ S 2) : (N z ∩ N x).card = 1 := by
    have cover : S 4 ⊆ (N z ∩ S 4) ∪ (N z \ N x).biUnion (fun w => N w ∩ S 4) := by
      intro y hy
      rcases walk y hy z hz with hit | ⟨w, hw, hz'⟩
      · exact mem_union_left _ (mem_inter.mpr ⟨(sym _ _).1 hit, hy⟩)
      · have yf := mem_inter.mpr ⟨(sym _ _).1 hw, hy⟩
        have notnear : w ∉ N x := fun h => (by
          have hp : 0 < f w := card_pos.mpr ⟨y, yf⟩
          have := (near w h).2.2; omega)
        exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_sdiff.mpr ⟨(sym _ _).1 hz', notnear⟩, yf⟩)
    have size := (card_le_card cover).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
    have add := sum_le_sum fun w (_ : w ∈ N z \ N x) => cap_f w
    change (S 4).card ≤ f z + ∑ w ∈ N z \ N x, f w at size
    simp only [sum_const, Nat.nsmul_eq_mul] at add
    have part := card_sdiff_add_card_inter (N z) (N x)
    rw [five] at part
    have h := cap_f z
    obtain ⟨w, xw, wz⟩ := G.mid x z (.inr ((ss _ _).1 hz))
    have low : 0 < (N z ∩ N x).card := card_pos.mpr ⟨w, mem_inter.mpr
      ⟨(nn _ _).2 ((G.sym _ _).trans wz), (nn _ _).2 xw⟩⟩
    omega
  have back := exchange N (S 2) (N x) sym
  rw [sum_congr rfl common, sum_congr (s₁ := N x) rfl (fun v hv => (near v hv).2.1)] at back
  simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_one, five] at back
  obtain ⟨y, hy⟩ := G.has x
  have cy : ∀ j : Fin 4, C.cyc 1 (j.val + 1) 3 = true := by decide +kernel
  choose w hw lab using fun j : Fin 4 => R.wit x y 1 (j.val + 1) (by decide)
    (by have := j.isLt; change _ < 5; omega) (hy ▸ cy j)
  let u (j : Fin 4) : ↥(S 1) := ⟨w j, (ss _ _).2 (hw j)⟩
  have inj : Function.Injective u := by
    intro i j eq
    have eq' : w i = w j := congrArg Subtype.val eq
    have A := lab i; rw [eq', lab j] at A
    apply Fin.ext; omega
  have four := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin, Fintype.card_coe] at four
  obtain ⟨_, last⟩ := est
  rw [back] at last usize
  omega


/-- At most seven far points. -/
theorem far_seven (R : C.Rep X) (hfive : Five R) (x : X) :
    (univ.filter fun y => (R.L x y) = 4).card ≤ 7 := by
  classical
  let G := graph R laws
  let N (v : X) := univ.filter fun y => R.L v y = 3
  let S (c : ℕ) := univ.filter fun y => R.L x y = c
  let U := (S 1 ∪ S 2) ∪ S 4
  let f (v : X) := (N v ∩ S 4).card
  let b (v : X) := (N v ∩ S 2).card
  have nn (v y) : y ∈ N v ↔ R.L v y = 3 := by simp [N]
  have ss (c y) : y ∈ S c ↔ R.L x y = c := by simp [S]
  have sym (v y) : v ∈ N y ↔ y ∈ N v := by simp only [nn, G.sym v y]
  have five (v) : (N v).card = 5 := hfive v
  obtain ⟨fc, upper, _, cap_f⟩ := shell_bounds R hfive x
  change (S 4).card ≤ 12 at fc
  change ∀ v, f v ≤ 2 at cap_f
  have distinct {a c : ℕ} (ne : a ≠ c) : Disjoint (S a) (S c) := by
    rw [disjoint_left]; intro v ha hc; exact ne (((ss _ _).1 ha).symm.trans ((ss _ _).1 hc))
  have unique : S 0 = {x} := by ext v; simp [ss, R.eq_zero_iff, eq_comm]
  have su (v) : v ∈ U ↔ R.L x v = 1 ∨ R.L x v = 2 ∨ R.L x v = 4 := by
    simp [U, ss]
  have dis : Disjoint U (S 3 ∪ S 0) := by
    rw [disjoint_left]; intro y hu h
    rcases (su _).1 hu with z | z | z <;> rcases mem_union.mp h with h | h <;> have :=
      (ss _ _).1 h <;> omega
  have union : U ∪ (S 3 ∪ S 0) = univ := by
    ext v; have h : R.L x v < 5 := R.lt _ _
    simp only [mem_union, su, ss, mem_univ, iff_true]; omega
  have split (g : X → ℕ) : ∑ v, g v = (∑ v ∈ U, g v) + (∑ v ∈ N x, g v) + g x := by
    rw [← union, sum_union dis, sum_union (distinct (by decide : (3:ℕ) ≠ 0)), unique]
    simp [S, N, Nat.add_assoc]
  have cardinal := split (fun _ => 1)
  simp only [sum_const, card_univ, Nat.nsmul_eq_mul, Nat.mul_one, five] at cardinal
  have usize : U.card = (S 1).card + (S 2).card + (S 4).card := by
    change ((S 1 ∪ S 2) ∪ S 4).card = _
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨distinct (by decide), distinct
        (by decide)⟩),
      card_union_of_disjoint (distinct (by decide))]
  have ab_cap (v : X) (q : ℕ) (hq : q = 1 ∨ q = 2) : (N v ∩ S q).card ≤ 2 := by
    by_contra! h
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp h
    have col (i j : X) (hi : i ∈ N v ∩ S q) (hj : j ∈ N v ∩ S q) (ne : i ≠ j) :
        R.L i j = if q = 1 then 2 else 1 := by
      obtain ⟨ia, ib⟩ := mem_inter.mp hi; obtain ⟨ja, jb⟩ := mem_inter.mp hj
      have two := G.two v i j ne ((nn _ _).1 ia) ((nn _ _).1 ja)
      rcases hq with rfl | rfl
      · exact two.resolve_left fun h => (G.triangle x i j).1 ⟨(ss _ _).1 ib, h, (ss _ _).1 jb⟩
      · exact two.resolve_right fun h => (G.triangle x i j).2 ⟨(ss _ _).1 ib, h, (ss _ _).1 jb⟩
    have h₁ := col a b ha hb ab; have h₂ := col b c hb hc bc; have h₃ := col a c ha hc ac
    rcases hq with rfl | rfl
    · exact (G.triangle a b c).2 ⟨h₁, h₂, h₃⟩
    · exact (G.triangle a b c).1 ⟨h₁, h₂, h₃⟩
  have near (v : X) (hv : v ∈ N x) : (N v ∩ S 1).card = 2 ∧ b v = 2 ∧ f v = 0 := by
    have neighbors (y : X) (hy : y ∈ N v) : y = x ∨ y ∈ S 1 ∨ y ∈ S 2 := by
      by_cases eq : y = x
      · exact .inl eq
      · have t := G.two v x y (Ne.symm eq) ((nn _ _).1 ((sym v x).1 hv)) ((nn _ _).1 hy)
        exact .inr (by simpa only [ss] using t)
    have sub : N v ⊆ {x} ∪ (N v ∩ S 1) ∪ (N v ∩ S 2) := by
      intro y hy; rcases neighbors y hy with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr h))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hy, h⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hy, h⟩)
    have count := card_le_card sub
    have u₁ := card_union_le ({x} : Finset X) (N v ∩ S 1)
    have u₂ := card_union_le ({x} ∪ (N v ∩ S 1)) (N v ∩ S 2)
    simp only [five, card_singleton] at count u₁ u₂
    have no : N v ∩ S 4 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have yy := (ss _ _).1 (mem_inter.mp hy).2
      rcases neighbors y (mem_inter.mp hy).1 with eq | h | h
      · rw [eq, (R.eq_zero_iff x x).2 rfl] at yy; contradiction
      all_goals have := (ss _ _).1 h; omega
    have p := ab_cap v 1 (.inl rfl); have q := ab_cap v 2 (.inr rfl)
    exact ⟨by omega, by change (N v ∩ S 2).card = 2; omega, by simp [f, no]⟩
  have shell_cap (q : ℕ) (hq : q = 1 ∨ q = 2) : (S q).card ≤ 10 := by
    have p (v) (hv : v ∈ S q) : 1 ≤ (N v ∩ N x).card := by
      obtain ⟨w, xw, wv⟩ := G.mid x v (by rw [(ss _ _).1 hv]; exact hq)
      exact card_pos.mpr ⟨w, mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans wv), (nn _ _).2 xw⟩⟩
    have count := sum_le_sum p
    rw [exchange N (S q) (N x) sym] at count
    have hi := sum_le_sum (fun v (_ : v ∈ N x) => ab_cap v q hq)
    simpa [five] using count.trans hi
  have fx : f x = 0 := by simp [f, show N x = S 3 from rfl, Finset.disjoint_iff_inter_eq_empty.mp
      (distinct (by decide : (3:ℕ) ≠ 4))]
  have bx : b x = 0 := by simp [b, show N x = S 3 from rfl, Finset.disjoint_iff_inter_eq_empty.mp
      (distinct (by decide : (3:ℕ) ≠ 2))]
  have fsum : ∑ v ∈ U, f v = 5 * (S 4).card := by
    have h := sum_in N sym five (S 4)
    change ∑ v, f v = _ at h
    rw [split, fx, sum_eq_zero (fun v hv => (near v hv).2.2)] at h; simpa using h
  have bsum : (∑ v ∈ U, b v) + 10 = 5 * (S 2).card := by
    have h := sum_in N sym five (S 2)
    change ∑ v, b v = _ at h
    rw [split, bx, sum_congr (s₁ := N x) rfl (fun v hv => (near v hv).2.1)] at h
    simpa [five] using h
  have walk (y : X) (hy : y ∈ S 4) (z : X) (hz : z ∈ S 2) :
      z ∈ N y ∨ ∃ w ∈ N y, z ∈ N w := by
    have t := R.cyc y z x
    rw [G.sym y x, (ss _ _).1 hy, (ss _ _).1 hz] at t
    have nz : R.L y z ≠ 0 := by
      intro zero; have eq := (R.eq_zero_iff _ _).1 zero
      have p := (ss _ _).1 hy; have q := (ss _ _).1 hz; rw [eq] at p; omega
    rcases G.palette y z with h | h | h | h | h
    · contradiction
    · exact .inl ((nn _ _).2 h)
    · obtain ⟨w, p, q⟩ := G.mid y z (.inl h); exact .inr ⟨w, (nn _ _).2 p, (nn _ _).2 q⟩
    · obtain ⟨w, p, q⟩ := G.mid y z (.inr h); exact .inr ⟨w, (nn _ _).2 p, (nn _ _).2 q⟩
    · rw [h] at t; contradiction
  have paths := two_steps N (S 4) (S 2) sym walk
  change (S 4).card * (S 2).card ≤ (∑ v ∈ S 4, b v) + ∑ v, f v * b v at paths
  rw [split, fx, sum_eq_zero (s := N x) (fun v hv => by rw [(near v hv).2.2]; simp)] at paths
  have degree := sum_le_sum (fun v (_ : v ∈ S 4) => ab_cap v 2 (.inr rfl))
  change (∑ v ∈ S 4, b v) ≤ _ at degree
  simp only [sum_const, Nat.nsmul_eq_mul] at degree
  have positive (v) (hv : v ∈ U) : 1 ≤ b v := by
    obtain ⟨w, hw, kw⟩ := R.wit x v 2 3 (by decide) (by decide) (by
      rcases (su _).1 hv with z | z | z <;> rw [z] <;> decide)
    exact card_pos.mpr ⟨w, mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans kw), (ss _ _).2 hw⟩⟩
  have middle (v : X) (hv : v ∈ U) (out : v ∉ S 4) : f v + b v ≤ 3 := by
    have col := (su _).1 hv
    have notfar := mt (ss 4 v).2 out
    have mid : R.L x v = 1 ∨ R.L x v = 2 := by omega
    obtain ⟨a, xa, av⟩ := R.wit x v 1 3 (by decide) (by decide)
        (by rcases mid with z | z <;> rw [z] <;> decide)
    obtain ⟨c, xc, cv⟩ := G.mid x v mid
    have ac : a ≠ c := by intro eq; rw [eq, xc] at xa; contradiction
    have sub : ({a, c} : Finset X) ∪ ((N v ∩ S 4) ∪ (N v ∩ S 2)) ⊆ N v := by
      intro w hw
      rcases mem_union.mp hw with h | h
      · simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl <;> exact (nn _ _).2 ((G.sym _ _).trans (by assumption))
      · rcases mem_union.mp h with h | h <;> exact (mem_inter.mp h).1
    have d₁ : Disjoint (N v ∩ S 4) (N v ∩ S 2) := (distinct (by decide :
        (4:ℕ) ≠ 2)).mono inter_subset_right inter_subset_right
    have d₂ : Disjoint ({a, c} : Finset X) ((N v ∩ S 4) ∪ (N v ∩ S 2)) := by
      rw [disjoint_left]; intro w h hw; simp only [mem_insert, mem_singleton] at h
      change R.L x c = 3 at xc
      rcases mem_union.mp hw with g | g <;> have wlab := (ss _ _).1
          (mem_inter.mp g).2 <;> rcases h with rfl | rfl <;> omega
    have h := card_le_card sub
    rw [card_union_of_disjoint d₂, card_union_of_disjoint d₁, card_pair ac, five] at h
    change (N v ∩ S 4).card + (N v ∩ S 2).card ≤ 3
    omega
  have est := estimate U (S 4) f b (S 2).card (Fintype.card X)
      (by intro v hv; exact mem_union_right _ hv)
    (by omega) fsum bsum (fun v hv => ⟨cap_f v, positive v hv, ab_cap v 2 (.inr rfl),
        middle v hv⟩) (by omega)
  have reserve (v : X) (mid : R.L x v = 1 ∨ R.L x v = 2) :
      (N v ∩ N x).card + f v ≤ 3 := by
    have get (a : ℕ) (ha : a = 1 ∨ a = 2) : ∃ z, R.L x z = a ∧ z ∈ N v := by
      obtain ⟨w, xw, wv⟩ := R.wit x v a 3 (by rcases ha with rfl | rfl <;> decide) (by decide)
        (by rcases ha with rfl | rfl <;> rcases mid with h | h <;> rw [h] <;> decide)
      exact ⟨w, xw, (nn _ _).2 ((G.sym _ _).trans wv)⟩
    obtain ⟨a, xa, an⟩ := get 1 (.inl rfl)
    obtain ⟨b, xb, bn⟩ := get 2 (.inr rfl)
    have ab : a ≠ b := fun eq => by rw [eq, xb] at xa; contradiction
    have d₁ : Disjoint (N v ∩ N x) (N v ∩ S 4) :=
      (distinct (by decide : (3:ℕ) ≠ 4)).mono inter_subset_right inter_subset_right
    have d₂ : Disjoint ({a, b} : Finset X) ((N v ∩ N x) ∪ (N v ∩ S 4)) := by
      rw [disjoint_left]; intro w h hw; simp only [mem_insert, mem_singleton] at h
      rcases mem_union.mp hw with g | g
      · have val := (nn _ _).1 (mem_inter.mp g).2; rcases h with rfl | rfl <;> omega
      · have val := (ss _ _).1 (mem_inter.mp g).2; rcases h with rfl | rfl <;> omega
    have sub : ({a, b} : Finset X) ∪ ((N v ∩ N x) ∪ (N v ∩ S 4)) ⊆ N v := by
      refine union_subset ?_ (union_subset inter_subset_left inter_subset_left)
      intro w hw; simp only [mem_insert,
          mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
    have z := card_le_card sub
    rw [card_union_of_disjoint d₂, card_union_of_disjoint d₁, card_pair ab, five] at z
    change (N v ∩ N x).card + (N v ∩ S 4).card ≤ 3; omega
  change (S 4).card ≤ 7
  by_contra! many
  have common (z : X) (hz : z ∈ S 2) : (N z ∩ N x).card = 1 := by
    have cover : S 4 ⊆ (N z ∩ S 4) ∪ (N z \ N x).biUnion (fun w => N w ∩ S 4) := by
      intro y hy
      rcases walk y hy z hz with hit | ⟨w, hw, hz'⟩
      · exact mem_union_left _ (mem_inter.mpr ⟨(sym _ _).1 hit, hy⟩)
      · have yf := mem_inter.mpr ⟨(sym _ _).1 hw, hy⟩
        have notnear : w ∉ N x := fun h => (by
          have hp : 0 < f w := card_pos.mpr ⟨y, yf⟩
          have := (near w h).2.2; omega)
        exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_sdiff.mpr ⟨(sym _ _).1 hz', notnear⟩, yf⟩)
    have size := (card_le_card cover).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
    have add := sum_le_sum fun w (_ : w ∈ N z \ N x) => cap_f w
    change (S 4).card ≤ f z + ∑ w ∈ N z \ N x, f w at size
    simp only [sum_const, Nat.nsmul_eq_mul] at add
    have part := card_sdiff_add_card_inter (N z) (N x)
    rw [five] at part
    have h := cap_f z
    obtain ⟨w, xw, wz⟩ := G.mid x z (.inr ((ss _ _).1 hz))
    have low : 0 < (N z ∩ N x).card := card_pos.mpr ⟨w, mem_inter.mpr
      ⟨(nn _ _).2 ((G.sym _ _).trans wz), (nn _ _).2 xw⟩⟩
    have pair := reserve z (.inr ((ss _ _).1 hz))
    omega
  have back := exchange N (S 2) (N x) sym
  rw [sum_congr rfl common, sum_congr (s₁ := N x) rfl (fun v hv => (near v hv).2.1)] at back
  simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_one, five] at back
  have f8 : (S 4).card = 8 := by
    have cap := (walk_bounds R hfive x).2
    change (S 4).card ≤ 8 at cap; omega
  have b10 : (S 2).card = 10 := by omega
  have steps := est.2
  rw [f8, b10] at steps
  have Aupper : (S 1).card ≤ 6 := by omega
  have positiveA (v) (vcol : R.L x v = 1 ∨ R.L x v = 2 ∨ R.L x v = 4) : 1 ≤ (N v ∩ S 1).card := by
    obtain ⟨w, xw, wv⟩ := R.wit x v 1 3 (by decide) (by decide)
      (by rcases vcol with h | h | h <;> rw [h] <;> decide)
    exact card_pos.mpr ⟨w, mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans wv), (ss _ _).2 xw⟩⟩
  have budget (v : X) (hv : v ∈ S 1) :
      (N v ∩ S 1).card + (N v ∩ S 2).card + (N v ∩ N x).card + (N v ∩ S 4).card ≤ 5 := by
    have d (i j : ℕ) (ne : i ≠ j) : Disjoint (N v ∩ S i) (N v ∩ S j) :=
      (distinct ne).mono inter_subset_right inter_subset_right
    have d₁ := d 1 2 (by decide)
    have d₂ := disjoint_union_left.mpr ⟨d 1 3 (by decide), d 2 3 (by decide)⟩
    have d₃ := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d 1 4 (by decide), d 2 4
        (by decide)⟩, d 3 4 (by decide)⟩
    have z := card_le_card (union_subset (union_subset (union_subset
        (inter_subset_left : N v ∩ S 1 ⊆ N v) (inter_subset_left : N v ∩ S 2 ⊆ N v))
        (inter_subset_left : N v ∩ S 3 ⊆ N v)) (inter_subset_left : N v ∩ S 4 ⊆ N v))
    rwa [card_union_of_disjoint d₃, card_union_of_disjoint d₂, card_union_of_disjoint d₁, five] at z
  have total := sum_le_sum budget
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at total
  have e₁ := sum_le_sum (fun y (hy : y ∈ S 1) => positiveA y (.inl ((ss _ _).1 hy)))
  have e₂ := sum_le_sum (fun y (hy : y ∈ S 2) => positiveA y (.inr (.inl ((ss _ _).1 hy))))
  have e₄ := sum_le_sum (fun y (hy : y ∈ S 4) => positiveA y (.inr (.inr ((ss _ _).1 hy))))
  rw [exchange N (S 2) (S 1) sym] at e₂
  rw [exchange N (S 4) (S 1) sym] at e₄
  have e₃ := exchange N (S 1) (N x) sym
  rw [sum_congr (s₁ := N x) rfl (fun v hv => (near v hv).1)] at e₃
  simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_one, five] at e₁ e₂ e₄ e₃
  omega


/-- When every point has seven far points, at most three far points of `x` have a single
`c`-neighbour among the far points. -/
theorem leaf_bound [DecidableEq X] (R : C.Rep X) (hfive : Five R) (x : X)
    (uniform : ∀ z, (univ.filter fun y => (R.L z y) = 4).card = 7) :
    ((univ.filter fun v => (R.L x v) = 4).filter fun v =>
      ((univ.filter fun y => (R.L v y) = 3) ∩ (univ.filter fun y =>
        (R.L x y) = 4)).card = 1).card ≤ 3 := by
  classical
  let G := graph R laws
  let N (v : X) := univ.filter fun y => R.L v y = 3
  let S (c : ℕ) := univ.filter fun y => R.L x y = c
  let U := (S 1 ∪ S 2) ∪ S 4
  let f (v : X) := (N v ∩ S 4).card
  let b (v : X) := (N v ∩ S 2).card
  have nn (v y) : y ∈ N v ↔ R.L v y = 3 := by simp [N]
  have ss (c y) : y ∈ S c ↔ R.L x y = c := by simp [S]
  have sym (v y) : v ∈ N y ↔ y ∈ N v := by simp only [nn, G.sym v y]
  have five (v) : (N v).card = 5 := hfive v
  obtain ⟨fc, upper, _, cap_f⟩ := shell_bounds R hfive x
  change (S 4).card ≤ 12 at fc
  change ∀ v, f v ≤ 2 at cap_f
  have distinct {a c : ℕ} (ne : a ≠ c) : Disjoint (S a) (S c) := by
    rw [disjoint_left]; intro v ha hc; exact ne (((ss _ _).1 ha).symm.trans ((ss _ _).1 hc))
  have unique : S 0 = {x} := by ext v; simp [ss, R.eq_zero_iff, eq_comm]
  have su (v) : v ∈ U ↔ R.L x v = 1 ∨ R.L x v = 2 ∨ R.L x v = 4 := by
    simp [U, ss]
  have dis : Disjoint U (S 3 ∪ S 0) := by
    rw [disjoint_left]; intro y hu h
    rcases (su _).1 hu with z | z | z <;> rcases mem_union.mp h with h | h <;> have :=
      (ss _ _).1 h <;> omega
  have union : U ∪ (S 3 ∪ S 0) = univ := by
    ext v; have h : R.L x v < 5 := R.lt _ _
    simp only [mem_union, su, ss, mem_univ, iff_true]; omega
  have split (g : X → ℕ) : ∑ v, g v = (∑ v ∈ U, g v) + (∑ v ∈ N x, g v) + g x := by
    rw [← union, sum_union dis, sum_union (distinct (by decide : (3:ℕ) ≠ 0)), unique]
    simp [S, N, Nat.add_assoc]
  have cardinal := split (fun _ => 1)
  simp only [sum_const, card_univ, Nat.nsmul_eq_mul, Nat.mul_one, five] at cardinal
  have usize : U.card = (S 1).card + (S 2).card + (S 4).card := by
    change ((S 1 ∪ S 2) ∪ S 4).card = _
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨distinct (by decide), distinct
        (by decide)⟩),
      card_union_of_disjoint (distinct (by decide))]
  have ab_cap (v : X) (q : ℕ) (hq : q = 1 ∨ q = 2) : (N v ∩ S q).card ≤ 2 := by
    by_contra! h
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp h
    have col (i j : X) (hi : i ∈ N v ∩ S q) (hj : j ∈ N v ∩ S q) (ne : i ≠ j) :
        R.L i j = if q = 1 then 2 else 1 := by
      obtain ⟨ia, ib⟩ := mem_inter.mp hi; obtain ⟨ja, jb⟩ := mem_inter.mp hj
      have two := G.two v i j ne ((nn _ _).1 ia) ((nn _ _).1 ja)
      rcases hq with rfl | rfl
      · exact two.resolve_left fun h => (G.triangle x i j).1 ⟨(ss _ _).1 ib, h, (ss _ _).1 jb⟩
      · exact two.resolve_right fun h => (G.triangle x i j).2 ⟨(ss _ _).1 ib, h, (ss _ _).1 jb⟩
    have h₁ := col a b ha hb ab; have h₂ := col b c hb hc bc; have h₃ := col a c ha hc ac
    rcases hq with rfl | rfl
    · exact (G.triangle a b c).2 ⟨h₁, h₂, h₃⟩
    · exact (G.triangle a b c).1 ⟨h₁, h₂, h₃⟩
  have near (v : X) (hv : v ∈ N x) : (N v ∩ S 1).card = 2 ∧ b v = 2 ∧ f v = 0 := by
    have neighbors (y : X) (hy : y ∈ N v) : y = x ∨ y ∈ S 1 ∨ y ∈ S 2 := by
      by_cases eq : y = x
      · exact .inl eq
      · have t := G.two v x y (Ne.symm eq) ((nn _ _).1 ((sym v x).1 hv)) ((nn _ _).1 hy)
        exact .inr (by simpa only [ss] using t)
    have sub : N v ⊆ {x} ∪ (N v ∩ S 1) ∪ (N v ∩ S 2) := by
      intro y hy; rcases neighbors y hy with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr h))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hy, h⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hy, h⟩)
    have count := card_le_card sub
    have u₁ := card_union_le ({x} : Finset X) (N v ∩ S 1)
    have u₂ := card_union_le ({x} ∪ (N v ∩ S 1)) (N v ∩ S 2)
    simp only [five, card_singleton] at count u₁ u₂
    have no : N v ∩ S 4 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have yy := (ss _ _).1 (mem_inter.mp hy).2
      rcases neighbors y (mem_inter.mp hy).1 with eq | h | h
      · rw [eq, (R.eq_zero_iff x x).2 rfl] at yy; contradiction
      all_goals have := (ss _ _).1 h; omega
    have p := ab_cap v 1 (.inl rfl); have q := ab_cap v 2 (.inr rfl)
    exact ⟨by omega, by change (N v ∩ S 2).card = 2; omega, by simp [f, no]⟩
  have shell_cap (q : ℕ) (hq : q = 1 ∨ q = 2) : (S q).card ≤ 10 := by
    have p (v) (hv : v ∈ S q) : 1 ≤ (N v ∩ N x).card := by
      obtain ⟨w, xw, wv⟩ := G.mid x v (by rw [(ss _ _).1 hv]; exact hq)
      exact card_pos.mpr ⟨w, mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans wv), (nn _ _).2 xw⟩⟩
    have count := sum_le_sum p
    rw [exchange N (S q) (N x) sym] at count
    have hi := sum_le_sum (fun v (_ : v ∈ N x) => ab_cap v q hq)
    simpa [five] using count.trans hi
  have fx : f x = 0 := by simp [f, show N x = S 3 from rfl, Finset.disjoint_iff_inter_eq_empty.mp
      (distinct (by decide : (3:ℕ) ≠ 4))]
  have bx : b x = 0 := by simp [b, show N x = S 3 from rfl, Finset.disjoint_iff_inter_eq_empty.mp
      (distinct (by decide : (3:ℕ) ≠ 2))]
  have fsum : ∑ v ∈ U, f v = 5 * (S 4).card := by
    have h := sum_in N sym five (S 4)
    change ∑ v, f v = _ at h
    rw [split, fx, sum_eq_zero (fun v hv => (near v hv).2.2)] at h; simpa using h
  have bsum : (∑ v ∈ U, b v) + 10 = 5 * (S 2).card := by
    have h := sum_in N sym five (S 2)
    change ∑ v, b v = _ at h
    rw [split, bx, sum_congr (s₁ := N x) rfl (fun v hv => (near v hv).2.1)] at h
    simpa [five] using h
  have walk (y : X) (hy : y ∈ S 4) (z : X) (hz : z ∈ S 2) :
      z ∈ N y ∨ ∃ w ∈ N y, z ∈ N w := by
    have t := R.cyc y z x
    rw [G.sym y x, (ss _ _).1 hy, (ss _ _).1 hz] at t
    have nz : R.L y z ≠ 0 := by
      intro zero; have eq := (R.eq_zero_iff _ _).1 zero
      have p := (ss _ _).1 hy; have q := (ss _ _).1 hz; rw [eq] at p; omega
    rcases G.palette y z with h | h | h | h | h
    · contradiction
    · exact .inl ((nn _ _).2 h)
    · obtain ⟨w, p, q⟩ := G.mid y z (.inl h); exact .inr ⟨w, (nn _ _).2 p, (nn _ _).2 q⟩
    · obtain ⟨w, p, q⟩ := G.mid y z (.inr h); exact .inr ⟨w, (nn _ _).2 p, (nn _ _).2 q⟩
    · rw [h] at t; contradiction
  have paths := two_steps N (S 4) (S 2) sym walk
  change (S 4).card * (S 2).card ≤ (∑ v ∈ S 4, b v) + ∑ v, f v * b v at paths
  rw [split, fx, sum_eq_zero (s := N x) (fun v hv => by rw [(near v hv).2.2]; simp)] at paths
  have degree := sum_le_sum (fun v (_ : v ∈ S 4) => ab_cap v 2 (.inr rfl))
  change (∑ v ∈ S 4, b v) ≤ _ at degree
  simp only [sum_const, Nat.nsmul_eq_mul] at degree
  have positive (v) (hv : v ∈ U) : 1 ≤ b v := by
    obtain ⟨w, hw, kw⟩ := R.wit x v 2 3 (by decide) (by decide) (by
      rcases (su _).1 hv with z | z | z <;> rw [z] <;> decide)
    exact card_pos.mpr ⟨w, mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans kw), (ss _ _).2 hw⟩⟩
  have middle (v : X) (hv : v ∈ U) (out : v ∉ S 4) : f v + b v ≤ 3 := by
    have col := (su _).1 hv
    have notfar := mt (ss 4 v).2 out
    have mid : R.L x v = 1 ∨ R.L x v = 2 := by omega
    obtain ⟨a, xa, av⟩ := R.wit x v 1 3 (by decide) (by decide)
        (by rcases mid with z | z <;> rw [z] <;> decide)
    obtain ⟨c, xc, cv⟩ := G.mid x v mid
    have ac : a ≠ c := by intro eq; rw [eq, xc] at xa; contradiction
    have sub : ({a, c} : Finset X) ∪ ((N v ∩ S 4) ∪ (N v ∩ S 2)) ⊆ N v := by
      intro w hw
      rcases mem_union.mp hw with h | h
      · simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl <;> exact (nn _ _).2 ((G.sym _ _).trans (by assumption))
      · rcases mem_union.mp h with h | h <;> exact (mem_inter.mp h).1
    have d₁ : Disjoint (N v ∩ S 4) (N v ∩ S 2) := (distinct (by decide :
        (4:ℕ) ≠ 2)).mono inter_subset_right inter_subset_right
    have d₂ : Disjoint ({a, c} : Finset X) ((N v ∩ S 4) ∪ (N v ∩ S 2)) := by
      rw [disjoint_left]; intro w h hw; simp only [mem_insert, mem_singleton] at h
      change R.L x c = 3 at xc
      rcases mem_union.mp hw with g | g <;> have wlab := (ss _ _).1
          (mem_inter.mp g).2 <;> rcases h with rfl | rfl <;> omega
    have h := card_le_card sub
    rw [card_union_of_disjoint d₂, card_union_of_disjoint d₁, card_pair ac, five] at h
    change (N v ∩ S 4).card + (N v ∩ S 2).card ≤ 3
    omega
  have positiveA (v) (vcol : R.L x v = 1 ∨ R.L x v = 2 ∨ R.L x v = 4) : 1 ≤ (N v ∩ S 1).card := by
    obtain ⟨w, xw, wv⟩ := R.wit x v 1 3 (by decide) (by decide)
      (by rcases vcol with h | h | h <;> rw [h] <;> decide)
    exact card_pos.mpr ⟨w, mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans wv), (ss _ _).2 xw⟩⟩
  have budget (v : X) :
      (N v ∩ S 1).card + (N v ∩ S 2).card + (N v ∩ N x).card + (N v ∩ S 4).card ≤ 5 := by
    have d (i j : ℕ) (ne : i ≠ j) : Disjoint (N v ∩ S i) (N v ∩ S j) :=
      (distinct ne).mono inter_subset_right inter_subset_right
    have d₁ := d 1 2 (by decide)
    have d₂ := disjoint_union_left.mpr ⟨d 1 3 (by decide), d 2 3 (by decide)⟩
    have d₃ := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d 1 4 (by decide), d 2 4
        (by decide)⟩, d 3 4 (by decide)⟩
    have z := card_le_card (union_subset (union_subset (union_subset
        (inter_subset_left : N v ∩ S 1 ⊆ N v) (inter_subset_left : N v ∩ S 2 ⊆ N v))
        (inter_subset_left : N v ∩ S 3 ⊆ N v)) (inter_subset_left : N v ∩ S 4 ⊆ N v))
    rwa [card_union_of_disjoint d₃, card_union_of_disjoint d₂, card_union_of_disjoint d₁, five] at z
  let M := S 1 ∪ S 2
  let F := S 4
  let leaves := F.filter fun v => f v = 1
  let doubles := F.filter fun v => f v ≠ 1
  change leaves.card ≤ 3
  have cf : F.card = 7 := uniform x
  have dl : doubles.card + leaves.card = F.card := by
    simpa [leaves, doubles, Nat.add_comm] using F.card_filter_add_card_filter_not (fun v => f v = 1)
  have subF : F ⊆ U := by intro v hv; exact mem_union_right _ hv
  have sd : U.filter (· ∈ doubles) = doubles := by
    ext v; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨subF (filter_subset _ _ h), h⟩⟩
  have step (v : X) (hv : v ∈ U) : f v * b v + 1 ≤ f v + b v + if v ∈ doubles then 1 else 0 := by
    have cap := cap_f v
    have low := positive v hv
    have hi : b v ≤ 2 := ab_cap v 2 (.inr rfl)
    by_cases h : v ∈ F
    · by_cases leaf : f v = 1
      · simp [doubles, h, leaf]
      · have yes : v ∈ doubles := mem_filter.mpr ⟨h, leaf⟩
        simp only [yes, ite_true]
        rcases (by omega : b v = 1 ∨ b v = 2) with z | z <;> rw [z] <;> omega
    · have no : v ∉ doubles := fun a => h (filter_subset _ _ a)
      have mid := middle v hv h
      simp only [no, ite_false]
      rcases (by omega : b v = 1 ∨ b v = 2) with z | z <;> rw [z] <;> omega
  have st := sum_le_sum step
  simp only [sum_add_distrib, sum_boole, sd, Nat.cast_id, sum_const, Nat.nsmul_eq_mul,
      Nat.mul_one, fsum] at st
  have f7 : (S 4).card = 7 := cf
  rw [f7] at paths fsum st degree usize
  have d := (degree_parity R hfive).2
  rw [sum_congr rfl (fun v (_ : v ∈ (univ : Finset X)) => uniform v)] at d
  simp only [sum_const, card_univ, Nat.nsmul_eq_mul] at d
  have size := (walk_bounds R hfive x).1
  have acap := shell_cap 1 (.inl rfl)
  have splitM (g : X → ℕ) : (∑ v ∈ M, g v) = (∑ v ∈ S 1, g v) + (∑ v ∈ S 2, g v) :=
    sum_union (distinct (by decide))
  have splitU (g : X → ℕ) : (∑ v ∈ U, g v) = (∑ v ∈ M, g v) + (∑ v ∈ F, g v) :=
    sum_union (disjoint_union_left.mpr ⟨distinct (by decide), distinct (by decide)⟩)
  have rc : M.card = (S 1).card + (S 2).card := card_union_of_disjoint (distinct (by decide))
  have farCost (v : X) (hv : v ∈ F) : f v + (if v ∈ leaves then 1 else 0) ≤ 2 := by
    by_cases k : f v = 1 <;> simp [leaves, hv, k, cap_f]
  have lc : F.filter (· ∈ leaves) = leaves := by
    ext v; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨filter_subset _ _ h, h⟩⟩
  have fcost := sum_le_sum farCost
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, lc, sum_const, Nat.nsmul_eq_mul, cf] at fcost
  rw [splitU] at fsum
  have allc := sum_le_sum (s := M) (fun v _ => budget v)
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at allc
  have n1 := exchange N (S 1) (N x) sym
  have n2 := exchange N (S 2) (N x) sym
  rw [sum_congr (s₁ := N x) rfl (fun v hv => (near v hv).1)] at n1
  rw [sum_congr (s₁ := N x) rfl (fun v hv => (near v hv).2.1)] at n2
  simp only [sum_const, Nat.nsmul_eq_mul, five] at n1 n2
  have ab := exchange N (S 1) (S 2) sym
  have lowA (q : ℕ) (hq : q = 1 ∨ q = 2) := sum_le_sum (s := S q) (fun y hy => positiveA y (by
    have z := (ss _ _).1 hy; omega))
  have lowB (q : ℕ) (hq : q = 1 ∨ q = 2) := sum_le_sum (s := S q) (fun y hy => positive y
      ((su _).2 (by
    have z := (ss _ _).1 hy; omega)))
  have aa := lowA 1 (.inl rfl); have ba := lowA 2 (.inr rfl)
  have bb := lowB 2 (.inr rfl); have ab' := lowB 1 (.inl rfl)
  simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_one] at aa ba bb ab'
  dsimp only [b] at bb ab'
  change (∑ v ∈ M, (N v ∩ S 1).card) + (∑ v ∈ M, (N v ∩ S 2).card)+
      (∑ v ∈ M, (N v ∩ N x).card) + (∑ v ∈ M, f v) ≤ _ at allc
  rw [splitM (fun v => (N v ∩ S 1).card), splitM (fun v => (N v ∩ S 2).card),
    splitM (fun v => (N v ∩ N x).card)] at allc
  have ab1 : (S 1).card + (S 2).card + 2 * (S 1).card + 20 + (∑ v ∈ M, f v) ≤ M.card * 5 := by
    clear * - aa bb ab' ab allc n1 n2
    omega
  have ab2 : (S 1).card + (S 2).card + 2 * (S 2).card + 20 + (∑ v ∈ M, f v) ≤ M.card * 5 := by
    clear * - aa bb ba ab allc n1 n2
    omega
  have charge : 21 + leaves.card ≤ ∑ v ∈ M, f v := by
    clear * - fsum fcost
    omega
  have pathbound : 7 * (S 2).card + Fintype.card X + 4 + leaves.card ≤ 56 + 5 * (S 2).card := by
    clear * - paths degree st cardinal bsum dl cf
    omega
  have z28 : Fintype.card X ≤ 28 → leaves.card ≤ 3 := by
    clear * - ab1 ab2 rc usize cardinal charge
    omega
  have z32 : Fintype.card X = 32 → leaves.card ≤ 3 := by
    clear * - pathbound cardinal usize acap
    omega
  clear * - z28 z32 size d
  omega


/-! ### The far graph -/

/-- A point has at least four far points: witnesses of the cycles `d0d`, `dad`, `dcd`, `ddd` on
the pair of a far point. -/
theorem fourFar (R : C.Rep X) (x : X) : 4 ≤ (shell R x 4).card := by
  classical
  obtain ⟨y, fy, _⟩ := R.wit x x 4 4 (by decide) (by decide)
    (by rw [(R.eq_zero_iff _ _).2 rfl]; decide)
  let c : Fin 4 → Fin 5 := ![0, 1, 3, 4]
  have need (i : Fin 4) : C.cyc 4 (c i) 4 = true := by fin_cases i <;> decide
  have w (i : Fin 4) := R.wit x y 4 (c i) (by decide) (c i).isLt (fy ▸ need i)
  let dest (i : Fin 4) : ↑(shell R x 4) :=
    ⟨(w i).choose, mem_filter.mpr ⟨mem_univ _, (w i).choose_spec.1⟩⟩
  have lab (i : Fin 4) : R.L (dest i).val y = c i := (w i).choose_spec.2
  have unique : Function.Injective c := by decide
  have inject : Function.Injective dest := by
    intro i j eq
    apply unique
    apply Fin.ext
    exact (lab i).symm.trans
      ((congrArg (fun p : ↑(shell R x 4) => R.L p.val y) eq).trans (lab j))
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective dest inject

/-- A chart of the graph of `c` on the far points of `x`, with `f` vertices and the graph `g`. -/
abbrev Chart (R : C.Rep X) (x : X) (f g : ℕ) :=
  Named (fun u v : ↑(shell R x 4) => decide (R.L u.val v.val = 3)) Set.univ f g

/-- The far points have a chart by a graph of a census. -/
theorem indexed (R : C.Rep X) (hfive : Five R) (x : X) (bank : Bank ℕ)
    (count : ℕ) (coverage : Universal bank count (shell R x 4).card) :
    ∃ j, j < count ∧ Nonempty (Chart R x (shell R x 4).card (bank.read j)) := by
  classical
  let T := shell R x 4
  let N (z : X) := shell R z 3
  let G := graph R laws
  have cap := (shell_bounds R hfive x).2.2.2
  let E (u v : ↑T) := decide (R.L u.val v.val = 3)
  have axioms : GraphLaws E := by
    constructor
    · intro u v
      simp only [E, G.sym u.val v.val]
    · intro u
      simp [E, (R.eq_zero_iff _ _).2 rfl]
    · intro u v w uv vw uw
      rw [decide_eq_true_eq] at uv vw uw
      have cy := R.cyc u.val w.val v.val
      rw [uv, vw, uw] at cy
      contradiction
    · intro u p inj edges
      let q (i : Fin 4) : X := (p i).val
      have iq : Function.Injective q := fun i j h => inj (Subtype.ext h)
      have sub : univ.image q ⊆ N u.val ∩ T := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := mem_image.mp hz
        exact mem_inter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, of_decide_eq_true (edges i)⟩, (p i).property⟩
      have n := (card_le_card sub).trans (cap u.val)
      rw [card_image_of_injective _ iq, card_univ, Fintype.card_fin] at n
      omega
  have pos : 0 < T.card := by
    have := fourFar R x
    change 0 < (shell R x 4).card
    omega
  obtain ⟨u, hu⟩ := card_pos.mp pos
  have z := coverage E axioms univ (by simp [T]) ⟨⟨u, hu⟩⟩
  simpa only [Finset.coe_univ] using z

/-- The neighbours of a vertex in a graph. -/
def nearIx (f g : ℕ) (u : Fin f) : Finset (Fin f) := univ.filter (fun v : Fin f => edge g u v)

/-- Every vertex has one or two neighbours. -/
def Good (f g : ℕ) : Prop := ∀ u : Fin f, 0 < (nearIx f g u).card ∧ (nearIx f g u).card ≤ 2

instance (f g : ℕ) : Decidable (Good f g) := by
  unfold Good
  infer_instance

/-- In a chart of the far graph, every vertex has one or two neighbours: one of `x` and a far
point is joined by `c` to a common neighbour, and a point has at most two `c`-neighbours among
the far points (`shell_bounds`). -/
theorem goodChart (R : C.Rep X) (hfive : Five R) (x : X) {f g : ℕ}
    (B : Chart R x f g) : Good f g := by
  classical
  let F := shell R x 4
  let N (u : X) := shell R u 3
  let V (i : Fin f) : X := (B.point i).val
  have inF (i : Fin f) := (B.point i).property
  have inject : Function.Injective V := fun i j eq =>
    Fin.ext (B.inj _ i.isLt _ j.isLt (Subtype.ext eq))
  have onto {p : X} (hp : p ∈ F) : ∃ i : Fin f, V i = p := by
    obtain ⟨j, hj, eq⟩ := (B.covers ⟨p, hp⟩).1 (Set.mem_univ _)
    exact ⟨⟨j, hj⟩, congrArg Subtype.val eq⟩
  have chart (i j : Fin f) : edge g i j = true ↔ V j ∈ N (V i) := by
    have h := B.fits i i.isLt j j.isLt
    change decide (R.L (V i) (V j) = 3) = edge g i j at h
    simp only [← h, decide_eq_true_eq, N, shell, mem_filter, mem_univ, true_and]
  have image (i : Fin f) : (nearIx f g i).image V = N (V i) ∩ F := by
    ext y
    constructor
    · rintro h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨(chart _ _).1 (mem_filter.mp hj).2, inF j⟩
    · intro h
      obtain ⟨ny, fy⟩ := mem_inter.mp h
      obtain ⟨j, rfl⟩ := onto fy
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (chart _ _).2 ny⟩, rfl⟩
  have card (i : Fin f) : (nearIx f g i).card = (N (V i) ∩ F).card := by
    rw [← image, card_image_of_injective _ inject]
  intro u
  rw [card]
  have lab : R.L x (V u) = 4 := (mem_filter.mp (inF u)).2
  obtain ⟨p, xp, pu⟩ := R.wit x (V u) 4 3 (by decide) (by decide) (by rw [lab]; decide)
  have symm := (graph R laws).sym
  exact ⟨card_pos.mpr ⟨p, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (symm _ _).trans pu⟩,
    mem_filter.mpr ⟨mem_univ _, xp⟩⟩⟩, (shell_bounds R hfive x).2.2.2 (V u)⟩

/-- Every point has seven far points. -/
def Uniform (R : C.Rep X) : Prop := ∀ z, (shell R z 4).card = 7

/-- No representation has a point with `f` far points; with `strong`, only representations in
which every point has seven far points are considered. -/
def SizeExcluded (f : ℕ) (strong : Bool) : Prop :=
  ∀ {X : Type} [Fintype X] (R : C.Rep X), Five R →
    (strong = true → Uniform R) → ∀ x, (shell R x 4).card = f → False

/-- A size is excluded when every chart of a census of the graphs of that size is impossible. -/
theorem excludeSize {f count : ℕ} {bank : Bank ℕ} {strong : Bool}
    (cover : Universal bank count f)
    (prune : ∀ j, j < count → ∀ {X : Type} [Fintype X] (R : C.Rep X), Five R →
      (strong = true → Uniform R) → ∀ x, Chart R x f (bank.read j) → False) :
    SizeExcluded f strong := by
  intro X _ R hfive uni x size
  obtain ⟨j, hj, ⟨chart⟩⟩ := indexed R hfive x bank count (size ▸ cover)
  rw [size] at chart
  exact prune j hj R hfive uni x chart

/-! ### Frames -/

/-- The five `c`-neighbours of a point form a pentagon of the atoms `a` and `b`. -/
theorem orderedStar (R : C.Rep X) (hfive : Five R) (x : X) :
    ∃ E : Fin 5 ≃ ↑(shell R x 3), ∀ i j : Fin 5, R.L (E i).val (E j).val = pentLabel i j := by
  classical
  let G := graph R laws
  let nearSet := shell R x 3
  have card : nearSet.card = 5 := hfive x
  let e : Fin 5 ≃ ↑nearSet := (Fintype.equivFinOfCardEq (by simpa using card)).symm
  let L (i j : Fin 5) := R.L (e i).val (e j).val
  have hit (i : Fin 5) : R.L x (e i).val = 3 := (mem_filter.mp (e i).property).2
  have dif {i j : Fin 5} (h : i ≠ j) : (e i).val ≠ (e j).val := fun eq =>
    h (e.injective (Subtype.ext eq))
  have pal (i j : Fin 5) (ne : i ≠ j) : L i j = 1 ∨ L i j = 2 :=
    G.two _ _ _ (dif ne) (hit i) (hit j)
  have triangle (i j k : Fin 5) (ij : i ≠ j) (_ : j ≠ k) (_ : i ≠ k) :
      ¬(L i j = L j k ∧ L i j = L i k) := by
    rintro ⟨a, b⟩
    rcases pal i j ij with v | v
    · exact (G.triangle (e i).val (e j).val (e k).val).1 ⟨v, a.symm.trans v, b.symm.trans v⟩
    · exact (G.triangle (e i).val (e j).val (e k).val).2 ⟨v, a.symm.trans v, b.symm.trans v⟩
  obtain ⟨p, hp⟩ := renumber L (fun i j => G.sym _ _) (fun i => (R.eq_zero_iff _ _).2 rfl)
    pal triangle
  exact ⟨p.trans e, hp⟩

section Chart

variable {R : C.Rep X} {x : X} {f g : ℕ}

/-- The far point of a vertex of a chart. -/
abbrev farAt (A : Chart R x f g) (i : ℕ) : X := (A.point i).val

theorem farColor (A : Chart R x f g) (i : ℕ) : R.L x (farAt A i) = 4 :=
  (mem_filter.mp (A.point i).property).2

theorem edgeColor (A : Chart R x f g) (i j : ℕ) (hi : i < f) (hj : j < f) :
    R.L (farAt A i) (farAt A j) = 3 ↔ edge g i j = true := by
  have eq := A.fits i hi j hj
  simp only [← eq, decide_eq_true_eq]

theorem insideEq (A : Chart R x f g) {i j : ℕ} (hi : i < f) (hj : j < f) :
    farAt A i = farAt A j → i = j := fun eq => A.inj i hi j hj (Subtype.ext eq)

/-- The pentagon of the neighbours of a far point starts with its far neighbours. -/
theorem ring (hfive : Five R) (A : Chart R x f g) (slots : Slots) (ok : slots.OK f g)
    (i : Fin f) :
    ∃ Q : Fin 5 ≃ ↑(shell R (farAt A i) 3),
      (∀ j k : Fin 5, R.L (Q j).val (Q k).val = pentLabel j k) ∧
      ∀ j : Fin 5, j.val < slots.deg i → (Q j).val = farAt A (slots.vertex i j) := by
  classical
  obtain ⟨E, labels⟩ := orderedStar R hfive (farAt A i)
  obtain ⟨sz, lt, diff, ix⟩ := ok i
  have left (k : Fin (slots.deg i)) : farAt A (slots.vertex i k) ∈ shell R (farAt A i) 3 :=
    mem_filter.mpr ⟨mem_univ _, (edgeColor A _ _ i.isLt (lt k)).2 ((ix ⟨_, lt k⟩).2 ⟨k, rfl⟩)⟩
  let a (k : Fin (slots.deg i)) := E.symm ⟨_, left k⟩
  have val (k : Fin (slots.deg i)) : (E (a k)).val = farAt A (slots.vertex i k) :=
    congrArg Subtype.val (E.apply_symm_apply _)
  let first : Fin (slots.deg i) := ⟨0, by omega⟩
  let second : Fin 5 := if h : 1 < slots.deg i then a ⟨1, h⟩ else (a first) + 1
  have joins : pentLabel (a first) second = 1 := by
    dsimp only [second]
    split
    next h =>
      let k : Fin (slots.deg i) := ⟨1, h⟩
      rw [← labels, val first, val k]
      let G := graph R laws
      have ne : farAt A (slots.vertex i first) ≠ farAt A (slots.vertex i k) :=
        fun eq => diff (by omega) (insideEq A (lt first) (lt k) eq)
      have dis := G.two _ _ _ ne (mem_filter.mp (left first)).2 (mem_filter.mp (left k)).2
      rcases dis with yes | bad
      · exact yes
      · have cy := R.cyc (farAt A (slots.vertex i first)) (farAt A (slots.vertex i k)) x
        have fc (j : ℕ) : R.L x (farAt A j) = 4 := farColor A j
        rw [(G.sym _ _).trans (fc _), fc _, bad] at cy
        contradiction
    next _ =>
      exact (by decide +kernel : ∀ j : Fin 5, pentLabel j (j + 1) = 1) _
  obtain ⟨d, bij, zero, one, same⟩ := align _ _ joins
  let Q := (Equiv.ofBijective (rot (a first) d) bij).trans E
  refine ⟨Q, fun j k => (labels _ _).trans (same j k), ?_⟩
  intro j hj
  have alt : j = 0 ∨ j = 1 := by
    have : j.val = 0 ∨ j.val = 1 := by omega
    exact this.imp (fun e => Fin.ext e) (fun e => Fin.ext e)
  rcases alt with rfl | rfl
  · change (E (rot (a first) d 0)).val = _
    rw [zero]
    exact val first
  · change (E (rot (a first) d 1)).val = _
    rw [one]
    simpa [second, show 1 < slots.deg i from hj] using val (⟨1, hj⟩ : Fin (slots.deg i))

theorem nearColors : ∀ a : Fin 5, C.cyc 3 a 4 = true → a.val = 1 ∨ a.val = 2 ∨ a.val = 4 := by
  decide +kernel

theorem outerColors : ∀ a : Fin 5, C.cyc a 3 4 = true → a.val = 1 ∨ a.val = 2 ∨ a.val = 4 := by
  decide +kernel

/-- A chart of the far points of `x` with slots for its graph gives a frame. -/
theorem makeFrame (hfive : Five R) (A : Chart R x f g) (slots : Slots) (ok : slots.OK f g) :
    Nonempty (Frame (shape f g slots) slots R) := by
  classical
  let G := graph R laws
  let D := shape f g slots
  obtain ⟨E, rootPent⟩ := orderedStar R hfive x
  choose Q pentQ pinned using ring hfive A slots ok
  let near (j : ℕ) := (E (Fin.ofNat 5 j)).val
  let outside (i k : ℕ) :=
    if h : i < f then (Q ⟨i, h⟩ (Fin.ofNat 5 (slots.deg i + k))).val else x
  let pt : Tag → X
    | .root => x
    | .near j => near j
    | .far i => farAt A i
    | .outside i k => outside i k
  have watch (i : Fin f) (j : Fin 5) : pt (slots.slot i j) = (Q i j).val := by
    unfold Slots.slot
    split
    next h => exact (pinned i j h).symm
    next h =>
      change outside i (j.val - slots.deg i) = (Q i j).val
      have idx : Fin.ofNat 5 (slots.deg i + (j.val - slots.deg i)) = j := by
        apply Fin.ext
        have e : slots.deg i + (j.val - slots.deg i) = j.val := by omega
        simp [Fin.ofNat, e]
      rw [show outside i (j.val - slots.deg i) =
        (Q i (Fin.ofNat 5 (slots.deg i + (j.val - slots.deg i)))).val from
          by simp only [outside, i.isLt, ↓reduceDIte], idx]
  have liveSlot (i : Fin f) (j : Fin 5) : D.live (slots.slot i j) = true := by
    unfold Slots.slot
    split
    next h => exact decide_eq_true ((ok i).2.1 ⟨_, h⟩)
    next h =>
      have ji := j.isLt
      change decide (i.val < f ∧ j.val - slots.deg i < 5 - slots.deg i) = true
      exact decide_eq_true ⟨i.isLt, by omega⟩
  have adjSlot (i : Fin f) (j : Fin 5) : neighbor D (.far i) (slots.slot i j) = true := by
    unfold Slots.slot
    split
    next h =>
      let k : Fin (slots.deg i) := ⟨_, h⟩
      exact ((ok i).2.2.2 ⟨slots.vertex i k, (ok i).2.1 k⟩).2 ⟨k, rfl⟩
    next _ => simp [neighbor]
  have nc (j : ℕ) : R.L x (near j) = 3 := (mem_filter.mp (E (Fin.ofNat 5 j)).property).2
  have fc (i : ℕ) : R.L x (farAt A i) = 4 := farColor A i
  have fullFar (v : X) (hv : R.L x v = 4) : ∃ j : Fin f, farAt A j = v := by
    let t : ↑(shell R x 4) := ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
    obtain ⟨j, hj, eq⟩ := (A.covers t).1 (Set.mem_univ _)
    exact ⟨⟨j, hj⟩, congrArg Subtype.val eq⟩
  have outer (i k : ℕ) (hi : i < f) (hk : k < 5 - slots.deg i) :
      R.L (farAt A i) (outside i k) = 3 ∧
        (R.L x (outside i k) = 1 ∨ R.L x (outside i k) = 2) := by
    let t : Fin f := ⟨i, hi⟩
    let j : Fin 5 := ⟨slots.deg i + k, by omega⟩
    have val : outside i k = (Q t j).val := by
      simp [outside, hi, t, j, Fin.ofNat, show slots.deg i + k < 5 by omega]
    have edge : R.L (farAt A i) (outside i k) = 3 := by
      rw [val]
      exact (mem_filter.mp (Q t j).property).2
    have no : R.L x (outside i k) ≠ 4 := by
      intro yes
      obtain ⟨v, eq⟩ := fullFar _ yes
      have ed := (edgeColor A i v hi v.isLt).1 (eq ▸ edge)
      obtain ⟨l, hit⟩ := ((ok t).2.2.2 v).1 ed
      have lim : l.val < 5 := by
        have sz := (ok t).1
        have := l.isLt
        change l.val < slots.deg i at this
        change slots.deg i = 1 ∨ slots.deg i = 2 at sz
        omega
      let q : Fin 5 := ⟨_, lim⟩
      have atq := pinned t q l.isLt
      have same : (Q t q).val = (Q t j).val :=
        atq.trans ((congrArg (farAt A) hit).trans (eq.trans val))
      have equal := congrArg Fin.val ((Q t).injective (Subtype.ext same))
      change l.val = slots.deg i + k at equal
      have lt := l.isLt
      change l.val < slots.deg i at lt
      omega
    have cy := R.cyc x (farAt A i) (outside i k)
    rw [(G.sym _ _).trans edge, fc] at cy
    rcases outerColors ⟨_, R.lt _ _⟩ cy with c | c | c
    · exact ⟨edge, .inl c⟩
    · exact ⟨edge, .inr c⟩
    · exact (no c).elim
  have centerNear (t) (lt : D.live t = true) (ctr : t = .root ∨ ∃ i, t = .far i) (v)
      (l : R.L (pt t) v = 3) : ∃ s, D.live s = true ∧ neighbor D t s = true ∧ pt s = v := by
    rcases ctr with rfl | ⟨i, rfl⟩
    · let y : ↑(shell R x 3) := ⟨v, mem_filter.mpr ⟨mem_univ _, l⟩⟩
      let j := E.symm y
      refine ⟨.near j, decide_eq_true j.isLt, rfl, ?_⟩
      change (E (Fin.ofNat 5 j.val)).val = v
      simpa only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self] using
        congrArg Subtype.val (E.apply_symm_apply y)
    · have hi : i < f := of_decide_eq_true lt
      let v' : ↑(shell R (farAt A i) 3) := ⟨v, mem_filter.mpr ⟨mem_univ _, l⟩⟩
      let n : Fin f := ⟨i, hi⟩
      let j := (Q n).symm v'
      exact ⟨_, liveSlot n j, adjSlot n j,
        (watch n j).trans (congrArg Subtype.val ((Q n).apply_symm_apply v'))⟩
  have covers (v : X) : ∃ t, D.live t = true ∧ pt t = v := by
    by_cases z : R.L x v = 0
    · exact ⟨.root, rfl, (R.eq_zero_iff _ _).1 z⟩
    by_cases n : R.L x v = 3
    · obtain ⟨t, ht, _, e⟩ := centerNear .root rfl (.inl rfl) v n
      exact ⟨t, ht, e⟩
    by_cases d : R.L x v = 4
    · obtain ⟨i, hit⟩ := fullFar _ d
      exact ⟨.far i, decide_eq_true i.isLt, hit⟩
    have lim : R.L x v < 5 := R.lt _ _
    have cyc : C.cyc 4 3 (R.L x v) = true := by
      have c : R.L x v = 1 ∨ R.L x v = 2 := by omega
      rcases c with eq | eq <;> rw [eq] <;> decide
    obtain ⟨w, fw, wv⟩ := R.wit x v 4 3 (by decide) (by decide) cyc
    obtain ⟨i, hit⟩ := fullFar _ fw
    obtain ⟨t, ht, _, tv⟩ := centerNear (.far i) (decide_eq_true i.isLt) (.inr ⟨_, rfl⟩) v
      (show R.L (farAt A i) v = 3 by rw [hit]; exact wv)
    exact ⟨t, ht, tv⟩
  have nearPair (i j : ℕ) (hi : i < 5) (hj : j < 5) :
      R.L (near i) (near j) = if i = j then 0 else pent i j := by
    simpa [near, Fin.ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, pentLabel,
      Fin.ext_iff] using rootPent (Fin.ofNat 5 i) (Fin.ofNat 5 j)
  have farPair (i j : ℕ) (hi : i < f) (hj : j < f) :
      base D (.far i) (.far j) (R.L (farAt A i) (farAt A j)) = true := by
    by_cases eq : i = j
    · subst j
      simp [base, (R.eq_zero_iff _ _).2 rfl]
    by_cases ed : edge g i j = true
    · simp [base, D, shape, eq, ed, (edgeColor A i j hi hj).2 ed]
    have n3 : R.L (farAt A i) (farAt A j) ≠ 3 := fun e => ed ((edgeColor A i j hi hj).1 e)
    have n0 : R.L (farAt A i) (farAt A j) ≠ 0 := fun e =>
      eq (insideEq A hi hj ((R.eq_zero_iff _ _).1 e))
    have n2 : R.L (farAt A i) (farAt A j) ≠ 2 := by
      intro e
      have cy := R.cyc (farAt A i) (farAt A j) x
      rw [(G.sym _ _).trans (fc i), fc j, e] at cy
      contradiction
    have lim : R.L (farAt A i) (farAt A j) < 5 := R.lt _ _
    have choice : R.L (farAt A i) (farAt A j) = 1 ∨ R.L (farAt A i) (farAt A j) = 4 := by
      omega
    simpa [base, D, shape, eq, ed] using choice
  have nfar (i j : ℕ) : R.L (near i) (farAt A j) = 1 ∨ R.L (near i) (farAt A j) = 2 ∨
      R.L (near i) (farAt A j) = 4 := by
    have cy := R.cyc x (farAt A j) (near i)
    rw [nc, fc] at cy
    exact nearColors ⟨_, R.lt _ _⟩ cy
  have no (v w : X) (va : ℕ) (atv : R.L x v = va) (diff : R.L x w ≠ va) : R.L v w ≠ 0 :=
    fun e => diff (((R.eq_zero_iff _ _).1 e) ▸ atv)
  have nout (i j k : ℕ) (hj : j < f) (hk : k < 5 - slots.deg j) :
      R.L (near i) (outside j k) ≠ 0 := by
    have c := (outer j k hj hk).2
    apply no _ _ 3 (nc i)
    omega
  have fout (i j k : ℕ) (hj : j < f) (hk : k < 5 - slots.deg j) :
      base D (.far i) (.outside j k) (R.L (farAt A i) (outside j k)) = true := by
    by_cases eq : i = j
    · subst j
      simp [base, (outer i k hj hk).1]
    · have c := (outer j k hj hk).2
      have nz := no _ _ 4 (fc i) (by omega : R.L x (outside j k) ≠ 4)
      simpa [base, eq] using nz
  have root (v) (hv : D.live v = true) : base D .root v (R.L x (pt v)) = true := by
    cases v with
    | root => simp [base, pt, (R.eq_zero_iff _ _).2 rfl]
    | near i => simp [base, pt, nc]
    | far i => simp [base, pt, fc]
    | outside i k =>
      obtain ⟨hi, hk⟩ := of_decide_eq_true hv
      simpa [base, pt] using (outer i k hi hk).2
  refine ⟨⟨pt, covers, ?_, centerNear, ?_, G.sym, rfl⟩⟩
  · intro s hs t ht
    cases s with
    | root => exact root t ht
    | near i =>
      cases t with
      | root =>
        rw [G.sym]
        exact root _ hs
      | near j =>
        exact beq_iff_eq.mpr (nearPair i j (of_decide_eq_true hs) (of_decide_eq_true ht))
      | far j => simpa [base, pt, or_assoc] using nfar i j
      | outside j k =>
        obtain ⟨hj, hk⟩ := of_decide_eq_true ht
        simpa [base, pt] using nout i j k hj hk
    | far i =>
      cases t with
      | root =>
        rw [G.sym]
        exact root _ hs
      | near j =>
        rw [G.sym]
        simpa [base, pt, or_assoc] using nfar j i
      | far j => exact farPair i j (of_decide_eq_true hs) (of_decide_eq_true ht)
      | outside j k =>
        obtain ⟨hj, hk⟩ := of_decide_eq_true ht
        exact fout i j k hj hk
    | outside i k =>
      obtain ⟨hi, hk⟩ := of_decide_eq_true hs
      cases t with
      | root =>
        rw [G.sym]
        exact root _ hs
      | near j =>
        rw [G.sym]
        simpa [base, pt] using nout j i k hi hk
      | far j =>
        rw [G.sym]
        exact fout j i k hi hk
      | outside _ _ => rfl
  · intro i hi j k
    rw [watch (⟨i, hi⟩ : Fin f) j, watch (⟨i, hi⟩ : Fin f) k]
    exact pentQ ⟨i, hi⟩ j k

/-- A chart by a graph with four vertices that have a single neighbour each is impossible when
every point has seven far points (`leaf_bound`). The vertices `p i` have the single neighbours
`q i`. -/
theorem exclude_leaves (hfive : Five R) (uniform : Uniform R) {g : ℕ} (A : Chart R x 7 g)
    (p q : Fin 4 → Fin 7) (ip : Function.Injective p)
    (edges : ∀ i : Fin 4, ∀ j : Fin 7, edge g (p i) j = true ↔ j = q i) : False := by
  classical
  let F := shell R x 4
  let L := F.filter fun v => ((shell R v 3) ∩ F).card = 1
  have limit : L.card ≤ 3 := leaf_bound R hfive x uniform
  have leaf (i : Fin 4) : (A.point (p i)).val ∈ L := by
    apply mem_filter.mpr
    refine ⟨(A.point _).property, ?_⟩
    suffices h : shell R (A.point (p i)).val 3 ∩ F = {(A.point (q i)).val} by simp [h]
    ext y
    simp only [mem_inter, mem_singleton]
    constructor
    · intro ⟨c, far⟩
      obtain ⟨j, hj, eq⟩ := (A.covers ⟨y, far⟩).1 (Set.mem_univ _)
      have col : R.L (A.point (p i)).val (A.point j).val = 3 := by
        rw [eq]
        exact (mem_filter.mp c).2
      have z := (edges i ⟨j, hj⟩).1 ((A.fits _ (p i).isLt _ hj).symm.trans (decide_eq_true col))
      exact (congrArg Subtype.val eq).symm.trans (congrArg (fun k : Fin 7 => (A.point k).val) z)
    · rintro rfl
      refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, (A.point _).property⟩
      exact of_decide_eq_true ((A.fits _ (p i).isLt _ (q i).isLt).trans ((edges i (q i)).2 rfl))
  let e (i : Fin 4) : ↑L := ⟨(A.point (p i)).val, leaf i⟩
  have inj : Function.Injective e := by
    intro i j eq
    apply ip
    apply Fin.ext
    apply A.inj _ (p i).isLt _ (p j).isLt
    exact Subtype.ext (congrArg (fun z : ↑L => z.val) eq)
  have h := Fintype.card_le_of_injective e inj
  simp only [Fintype.card_fin, Fintype.card_coe] at h
  omega

end Chart

/-! ### Conclusion -/

/-- A representation of the code of $2963_{3013}$ is impossible, given the checks. -/
theorem false_of_excluded (four : FourExcluded) (e4 : SizeExcluded 4 false)
    (e5 : SizeExcluded 5 false) (e6 : SizeExcluded 6 false) (e7 : SizeExcluded 7 true)
    {X : Type} [Nonempty X] (R : C.Rep X) : False := by
  classical
  have := finite_base (graph R laws)
  let _ := Fintype.ofFinite X
  have hfive := five_of_four four R
  have uniform : Uniform R := by
    intro z
    have lo := fourFar R z
    have hi : (shell R z 4).card ≤ 7 := far_seven R hfive z
    have h4 : (shell R z 4).card ≠ 4 := e4 R hfive (by simp) z
    have h5 : (shell R z 4).card ≠ 5 := e5 R hfive (by simp) z
    have h6 : (shell R z 4).card ≠ 6 := e6 R hfive (by simp) z
    omega
  obtain ⟨x⟩ := ‹Nonempty X›
  exact e7 R hfive (fun _ => uniform) x (uniform x)

end Bounded2963

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is not representable when its code is that of
$2963_{3013}$ and the finite checks of `Bounded2963.false_of_excluded` pass. -/
theorem not_representable_of_bounded2963 {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    (hk : (cycleCode g).k = 5) (hm : (cycleCode g).mask = Bounded2963.C.mask)
    (four : Bounded2963.FourExcluded) (e4 : Bounded2963.SizeExcluded 4 false)
    (e5 : Bounded2963.SizeExcluded 5 false) (e6 : Bounded2963.SizeExcluded 6 false)
    (e7 : Bounded2963.SizeExcluded 7 true) :
    ¬Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  intro hr
  obtain ⟨X, _, ⟨R⟩⟩ := (cycleCodeSound g).representable_iff.mp hr
  exact Bounded2963.false_of_excluded four e4 e5 e6 e7 (R.recode hk hm)

end IntegralAtom

end Cslib.RelationAlgebra
