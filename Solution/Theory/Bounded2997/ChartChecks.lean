/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997.Scene
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Conditions on the charts of the far points of $2997_{3013}$

The graph `g` of a chart of the far points of a point in a representation of $2997_{3013}$ is
`Good` (`goodChart`): every vertex has a neighbour, at least three other vertices that are not
its neighbours, at most five neighbours and vertices of `missIx` together
(`Solution.Theory.Bounded2997.Scene.missing_bound`), and two vertices have at most two common
neighbours. A point has at least four far points (`fourFar`).

These conditions are decidable and select the graphs of the census for which boards are needed.

The argument is due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded Finset

/-- The neighbours of a vertex in a graph. -/
def nearIx (f g : ℕ) (u : Fin f) : Finset (Fin f) :=
  univ.filter (fun v : Fin f => edge g u v = true)

/-- The vertices other than `u` that are neither neighbours of `u` nor have a common neighbour
with it. -/
def missIx (f g : ℕ) (u : Fin f) : Finset (Fin f) := univ.filter (fun v : Fin f =>
  v ≠ u ∧ edge g u v = false ∧ (nearIx f g u ∩ nearIx f g v) = ∅)

/-- The conditions on the graph of a chart. -/
def Good (f g : ℕ) : Prop := ∀ u : Fin f,
  0 < (nearIx f g u).card ∧ (nearIx f g u).card + 3 ≤ f ∧
  (nearIx f g u).card + (missIx f g u).card ≤ 5 ∧
  ∀ v : Fin f, u ≠ v → (nearIx f g u ∩ nearIx f g v).card ≤ 2

instance (f g : ℕ) : Decidable (Good f g) := by
  unfold Good
  infer_instance

variable {X : Type} [Fintype X]

/-- A point has at least four far points. -/
theorem fourFar (R : C.Rep X) (x : X) : 4 ≤ (shell R x 4).card := by
  obtain ⟨y, fy, _⟩ := R.wit x x 4 4 (by decide) (by decide)
    (by rw [(R.eq_zero_iff _ _).2 rfl]; decide)
  have need (i : Fin 4) : C.cyc 4 i.val 4 = true := by
    revert i
    decide +kernel
  have w (i : Fin 4) := R.wit x y 4 i.val (by decide) (by change i.val < 5; omega)
    (by rw [fy]; exact need i)
  let dest (i : Fin 4) : ↑(shell R x 4) :=
    ⟨(w i).choose, mem_filter.mpr ⟨mem_univ _, (w i).choose_spec.1⟩⟩
  have lab (i : Fin 4) : R.L (dest i).val y = i.val := (w i).choose_spec.2
  have inject : Function.Injective dest := by
    intro i j eq
    apply Fin.ext
    exact (lab i).symm.trans
      ((congrArg (fun p : ↑(shell R x 4) => R.L p.val y) eq).trans (lab j))
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective dest inject

/-- The graph of a chart of the far points is `Good`. -/
theorem goodChart (R : C.Rep X) (x : X) {f g : ℕ} (B : Chart R x f g) :
    Good f g := by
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
  have full : (univ.image V) = F := by
    ext p
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact inF i
    · intro hp
      obtain ⟨i, eq⟩ := onto hp
      exact mem_image.mpr ⟨i, mem_univ _, eq⟩
  have size : F.card = f := by
    rw [← full, card_image_of_injective _ inject, card_univ, Fintype.card_fin]
  have geom := geometry R x
  intro u
  have msub : (missIx f g u).image V ⊆ missing N F (V u) := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    obtain ⟨different, non, empty⟩ := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨inF v, fun eq => different (inject eq), fun near => ?_, ?_⟩
    · have h := (chart _ _).2 near
      rw [non] at h
      contradiction
    · apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨h, tf⟩ := mem_inter.mp ht
      obtain ⟨w, rfl⟩ := onto tf
      have h' : w ∈ nearIx f g u ∩ nearIx f g v := mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, (chart _ _).2 (mem_inter.mp h).1⟩,
          mem_filter.mpr ⟨mem_univ _, (chart _ _).2 (mem_inter.mp h).2⟩⟩
      rw [empty] at h'
      exact notMem_empty _ h'
  have packed := card_le_card msub
  rw [card_image_of_injective _ inject] at packed
  obtain ⟨v, vf, vn⟩ := geom.reaches (V u) (inF u)
  have pos : 0 < (N (V u) ∩ F).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨vn, vf⟩⟩
  have cap := geom.packed (V u) (inF u)
  have needed : (N (V u) ∩ F).card + 3 ≤ f := by
    let cols : Fin 3 → ℕ := ![0, 1, 2]
    have cycle (j : Fin 3) : C.cyc 4 (cols j) 4 = true := by fin_cases j <;> decide
    have fv : R.L x (V u) = 4 := (mem_filter.mp (inF u)).2
    have wit (j : Fin 3) := R.wit x (V u) 4 (cols j) (by decide) (by fin_cases j <;> decide)
      (fv ▸ cycle j)
    let W (j : Fin 3) := (wit j).choose
    have symm := (graph R laws).sym
    have val (j) : R.L (V u) (W j) = cols j := (symm _ _).trans (wit j).choose_spec.2
    have injCols : Function.Injective cols := by decide
    have unique : Function.Injective W := fun i j eq =>
      injCols ((val i).symm.trans ((congrArg (R.L (V u)) eq).trans (val j)))
    have dis : Disjoint (N (V u) ∩ F) (univ.image W) := by
      rw [disjoint_left]
      intro p h w
      obtain ⟨j, _, rfl⟩ := mem_image.mp w
      have no : ∀ i, cols i ≠ 3 := by decide
      exact no j ((val j).symm.trans (mem_filter.mp (mem_inter.mp h).1).2)
    have sub : (N (V u) ∩ F) ∪ (univ.image W) ⊆ F := by
      intro p h
      rcases mem_union.mp h with h | h
      · exact (mem_inter.mp h).2
      · obtain ⟨j, _, rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_univ _, (wit j).choose_spec.1⟩
    have lim := card_le_card sub
    rwa [card_union_of_disjoint dis, card_image_of_injective _ unique, card_univ,
      Fintype.card_fin, size] at lim
  refine ⟨by rwa [card], by rwa [card], ?_, ?_⟩
  · rw [card]
    change (missing N F (V u)).card + (N (V u) ∩ F).card ≤ 5 at cap
    omega
  · intro w ne
    have sub : ((nearIx f g u ∩ nearIx f g w).image V) ⊆ N (V u) ∩ N (V w) := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
      exact mem_inter.mpr ⟨(chart _ _).1 (mem_filter.mp (mem_inter.mp hj).1).2,
        (chart _ _).1 (mem_filter.mp (mem_inter.mp hj).2).2⟩
    have le := (card_le_card sub).trans (geom.codegree _ _ (fun h => ne (inject h)))
    rwa [card_image_of_injective _ inject] at le

end Bounded2997

end Cslib.RelationAlgebra
