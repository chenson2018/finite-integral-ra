/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997.Far
public import Solution.Theory.FarGraphs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The graph of `c` on the far points in a representation of $2997_{3013}$

This file collects the properties of the graph `N` of the atom `c` around the far points `F` of a
point `x` in a representation of $2997_{3013}$ (`Geometry`, `geometry`): far points have at most
three neighbours in `F` and other points at most two, two far points are joined by a path of
length at most two, every far point has a neighbour in `F`, two points have at most two common
neighbours, and a far point `u` has at most `5 - r` far points that it reaches only through a
point outside `F`, where `r` is the number of its neighbours in `F` (`missing_bound`). The graph
of `c` on `F` has a `Chart` by a graph of a census (`indexed`).

The argument is due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded Finset

/-- The far points other than `u` that are neither neighbours of `u` nor have a common neighbour
with `u` in `F`. -/
def missing {X : Type*} [DecidableEq X] (N : X → Finset X) (F : Finset X) (u : X) : Finset X :=
  F.filter (fun v => v ≠ u ∧ v ∉ N u ∧ (N u ∩ N v ∩ F) = ∅)

/-- Distinct points of `missing` need distinct neighbours of `u` outside `F`, since a point
outside `F` has at most two neighbours in `F`. -/
theorem missing_bound {X : Type*} [DecidableEq X] (N : X → Finset X) (F : Finset X) (u : X)
    (hu : u ∈ F) (symm : ∀ a b, a ∈ N b ↔ b ∈ N a)
    (outside : ∀ t, t ∉ F → (N t ∩ F).card ≤ 2)
    (short : ∀ v ∈ F, u = v ∨ v ∈ N u ∨ ∃ w ∈ N u, v ∈ N w) :
    (missing N F u).card + (N u ∩ F).card ≤ (N u).card := by
  let D := missing N F u
  have data (v : ↑D) : v.val ∈ F ∧ v.val ≠ u ∧ v.val ∉ N u ∧ (N u ∩ N v.val ∩ F) = ∅ :=
    mem_filter.mp v.property
  have wit (v : ↑D) : ∃ t, t ∈ N u ∧ t ∉ F ∧ v.val ∈ N t := by
    obtain ⟨vf, ne, off, empty⟩ := data v
    obtain e | e | ⟨t, ut, vt⟩ := short v.val vf
    · exact (ne e.symm).elim
    · exact (off e).elim
    · refine ⟨t, ut, ?_, vt⟩
      intro tf
      have mem : t ∈ N u ∩ N v.val ∩ F :=
        mem_inter.mpr ⟨mem_inter.mpr ⟨ut, (symm _ _).mp vt⟩, tf⟩
      rw [empty] at mem
      exact notMem_empty _ mem
  let dest (v : ↑D) : ↑(N u \ F) :=
    ⟨(wit v).choose, mem_sdiff.mpr ⟨(wit v).choose_spec.1, (wit v).choose_spec.2.1⟩⟩
  have inj : Function.Injective dest := by
    intro v w eq
    by_contra ne
    have diff : v.val ≠ w.val := fun e => ne (Subtype.ext e)
    let t := (wit v).choose
    have ut : u ∈ N t := (symm _ _).mp (wit v).choose_spec.1
    have vt : v.val ∈ N t := (wit v).choose_spec.2.2
    have same : t = (wit w).choose := congrArg Subtype.val eq
    have wt : w.val ∈ N t := same ▸ (wit w).choose_spec.2.2
    have sub : {u, v.val, w.val} ⊆ N t ∩ F := by
      intro x h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact mem_inter.mpr ⟨ut, hu⟩
      · exact mem_inter.mpr ⟨vt, (data v).1⟩
      · exact mem_inter.mpr ⟨wt, (data w).1⟩
    have size : ({u, v.val, w.val} : Finset X).card = 3 := by
      simp [Ne.symm (data v).2.1, Ne.symm (data w).2.1, diff]
    have le := card_le_card sub
    rw [size] at le
    have hi := outside t (wit v).choose_spec.2.1
    omega
  have le := Fintype.card_le_of_injective dest inj
  simp only [Fintype.card_coe] at le
  have eq := Finset.card_sdiff_add_card_inter (N u) F
  dsimp [D] at le
  omega

/-- The properties of the graph `N` of `c` around the far points `F` of a point. -/
structure Geometry {X : Type*} [DecidableEq X] (N : X → Finset X) (F : Finset X) : Prop where
  symm : ∀ u v, u ∈ N v ↔ v ∈ N u
  inside : ∀ u ∈ F, (N u ∩ F).card ≤ 3
  outside : ∀ u ∉ F, (N u ∩ F).card ≤ 2
  short : ∀ u ∈ F, ∀ v ∈ F, u = v ∨ v ∈ N u ∨ ∃ w ∈ N u, v ∈ N w
  reaches : ∀ u ∈ F, ∃ v ∈ F, v ∈ N u
  codegree : ∀ u v, u ≠ v → (N u ∩ N v).card ≤ 2
  packed : ∀ u ∈ F, (missing N F u).card + (N u ∩ F).card ≤ 5

variable {X : Type} [Fintype X]

theorem geometry [DecidableEq X] (R : C.Rep X) (x : X) :
    Geometry (fun u => shell R u 3) (shell R x 4) := by
  let G := graph R laws
  let N (u : X) := shell R u 3
  let F := shell R x 4
  have nn (u v) : v ∈ N u ↔ R.L u v = 3 := by simp [N]
  have fm (u) : u ∈ F ↔ R.L x u = 4 := by simp [F]
  have sym (u v) : u ∈ N v ↔ v ∈ N u := by simp only [nn, G.sym v u]
  have ocap (u) (hu : u ∉ F) : (N u ∩ F).card ≤ 2 := outside_cap R x u hu
  have short (y) (hy : y ∈ F) (z) (hz : z ∈ F) := far_short R x y hy z hz
  refine ⟨sym, fun u hu => inside_cap R x u hu, ocap, short, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨z, left, right⟩ :=
      R.wit x u 4 3 (by decide) (by decide) (by rw [(fm _).1 hu]; decide)
    exact ⟨z, (fm _).2 left, (nn _ _).2 ((G.sym _ _).trans right)⟩
  · intro u v ne
    change (N u ∩ N v).card ≤ 2
    by_cases h : (N u ∩ N v).Nonempty
    · obtain ⟨w, hw⟩ := h
      have mid := G.two w u v ne ((G.sym _ _).trans ((nn _ _).1 (mem_inter.mp hw).1))
        ((G.sym _ _).trans ((nn _ _).1 (mem_inter.mp hw).2))
      let colors : Fin 3 → ℕ := ![1, 2, 4]
      have lt (i : Fin 3) : colors i < C.k := by fin_cases i <;> decide
      have cy (i : Fin 3) : C.cyc 3 (colors i) (R.L u v) = true := by
        rcases mid with m | m <;> rw [m] <;> fin_cases i <;> decide
      have got (i : Fin 3) := R.wit u v 3 (colors i) (by decide) (lt i) (cy i)
      let W (i : Fin 3) := (got i).choose
      have left (i) : W i ∈ N u := (nn _ _).2 (got i).choose_spec.1
      have right (i) : R.L (W i) v = colors i := (got i).choose_spec.2
      have unique : Function.Injective colors := by decide
      have inj : Function.Injective W := fun i j eq =>
        unique ((right i).symm.trans ((congrArg (fun z => R.L z v) eq).trans (right j)))
      have dis : Disjoint (N u ∩ N v) (univ.image W) := by
        rw [disjoint_left]
        intro z hz hw
        obtain ⟨i, _, rfl⟩ := mem_image.mp hw
        have q := (G.sym _ _).trans ((nn _ _).1 (mem_inter.mp hz).2)
        have bad := (right i).symm.trans q
        have exc : ∀ j, colors j ≠ 3 := by decide
        exact exc i bad
      have sub : (N u ∩ N v) ∪ (univ.image W) ⊆ N u := by
        intro z hz
        rcases mem_union.mp hz with h | h
        · exact (mem_inter.mp h).1
        · obtain ⟨i, _, rfl⟩ := mem_image.mp h
          exact left i
      have bound := (card_le_card sub).trans (star_le R u)
      rw [card_union_of_disjoint dis, card_image_of_injective _ inj] at bound
      simp only [card_univ, Fintype.card_fin] at bound
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  · intro u hu
    exact (missing_bound N F u hu sym ocap (short u hu)).trans (star_le R u)

/-- A chart of the graph of `c` on the far points of `x`, with `f` vertices and the graph `g`. -/
abbrev Chart (R : C.Rep X) (x : X) (f g : ℕ) :=
  Named (fun u v : ↑(shell R x 4) => decide (R.L u.val v.val = 3)) Set.univ f g

/-- The far points have a chart by a graph of a census. -/
theorem indexed (R : C.Rep X) (x : X) (bank : Bank ℕ) (count : ℕ)
    (coverage : Universal bank count (shell R x 4).card) (someFar : (shell R x 4).Nonempty) :
    ∃ j, j < count ∧ Nonempty (Chart R x (shell R x 4).card (bank.read j)) := by
  classical
  let T := shell R x 4
  let N (z : X) := shell R z 3
  let G := graph R laws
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
      have n := (card_le_card sub).trans (inside_cap R x u.val u.property)
      rw [card_image_of_injective _ iq, card_univ, Fintype.card_fin] at n
      omega
  obtain ⟨u, hu⟩ := someFar
  have z := coverage E axioms univ (by simp [T]) ⟨⟨u, hu⟩⟩
  simpa only [Finset.coe_univ] using z

/-- A point has at least one far point. -/
theorem someFar (R : C.Rep X) (x : X) : (shell R x 4).Nonempty := by
  obtain ⟨y, fy, _⟩ := R.wit x x 4 4 (by decide) (by decide)
    (by rw [(R.eq_zero_iff _ _).2 rfl]; decide)
  exact ⟨y, (mem_shell _ _ _ _).2 fy⟩

end Bounded2997

end Cslib.RelationAlgebra
