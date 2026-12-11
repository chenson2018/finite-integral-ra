/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.BoundedStars
public import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Closed walks of length seven in a graph of degree five on 36 vertices

A graph of degree five on 36 vertices in which the distances from every vertex follow the same
pattern (`Equitable`: one vertex, five at distance one, twenty at distance two, ten at distance
three, with fixed numbers `quota` of neighbours in each class) does not exist
(`impossible`): the number of closed walks of length seven from a vertex is the same for every
vertex and is `6` modulo `7`, while the trace of the seventh power of the adjacency matrix is
`0` modulo `7` because the trace of the adjacency matrix is `0` (`ZMod.trace_pow_card`).

`equitable` derives the pattern from local bounds on the numbers of neighbours of each vertex in
the classes, by counting.

The argument is due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded Finset Matrix

/-- The numbers of neighbours that a vertex of each class has in each class. -/
def quota : Fin 4 → Fin 4 → ℕ := ![![0, 5, 0, 0], ![1, 0, 4, 0], ![0, 1, 3, 1], ![0, 0, 2, 3]]

/-- The number of walks of length `k` modulo `7` to the root from a vertex of class `i`. -/
def ways : ℕ → Fin 4 → ZMod 7
  | 0 => fun i => if i = 0 then 1 else 0
  | k + 1 => fun i => ∑ j, (quota i j : ZMod 7) * ways k j

/-- A partition of the vertices into four classes, the first of which is `x`, such that every
vertex of class `i` has `quota i j` neighbours in class `j`. -/
structure Equitable {X : Type*} [DecidableEq X] (N : X → Finset X) (x : X) where
  /-- The class of a vertex. -/
  grade : X → Fin 4
  zero : ∀ y, grade y = 0 ↔ y = x
  counts : ∀ y j, ((N y).filter fun w => grade w = j).card = quota (grade y) j

theorem not_zero_mod_seven : ¬(36 • (6 : ZMod 7) = 0) := by decide

/-- No loopless graph on 36 vertices is equitable from every vertex. -/
theorem impossible {X : Type*} [Fintype X] [DecidableEq X] (N : X → Finset X)
    (n : Fintype.card X = 36) (loop : ∀ x, x ∉ N x)
    (balanced : ∀ x, Nonempty (Equitable N x)) : False := by
  let A : Matrix X X (ZMod 7) := fun x y => if y ∈ N x then 1 else 0
  have val (x : X) (T : Equitable N x) (k : ℕ) (y : X) : (A ^ k) y x = ways k (T.grade y) := by
    induction k generalizing y with
    | zero => simp [ways, Matrix.one_apply, T.zero]
    | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      change ∑ z, (if z ∈ N y then (1 : ZMod 7) else 0) * (A ^ k) z x = _
      simp only [ite_mul, one_mul, zero_mul, ih, ← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [← Finset.sum_fiberwise' (N y) T.grade (ways k)]
      simp only [sum_const, T.counts, nsmul_eq_mul, ways]
  have diag (x : X) : (A ^ 7) x x = 6 := by
    obtain ⟨T⟩ := balanced x
    rw [val x T 7 x, (T.zero x).2 rfl]
    decide +kernel
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := ZMod.trace_pow_card A
  have nul : A.trace = 0 := by simp [Matrix.trace, Matrix.diag, A, loop]
  rw [nul, zero_pow (by decide)] at h
  change ∑ x, (A ^ 7) x x = 0 at h
  simp only [diag, sum_const, card_univ, n] at h
  exact not_zero_mod_seven h

theorem equal_of_sum {X : Type*} {S : Finset X} {f g : X → ℕ} (le : ∀ v ∈ S, f v ≤ g v)
    (tot : ∑ v ∈ S, g v ≤ ∑ v ∈ S, f v) (v : X) (hv : v ∈ S) : f v = g v := by
  by_contra ne
  exact (not_lt_of_ge tot) (sum_lt_sum le ⟨v, hv, lt_of_le_of_ne (le v hv) ne⟩)

variable {X : Type*} [DecidableEq X]

/-- Paths of length at most two among the points of `F` in a graph of degree five. -/
theorem pair_paths [Fintype X] (N : X → Finset X) (F : Finset X)
    (sym : ∀ u v, u ∈ N v ↔ v ∈ N u) (five : ∀ y, (N y).card = 5)
    (short : ∀ y ∈ F, ∀ z ∈ F, y = z ∨ z ∈ N y ∨ ∃ w ∈ N y, z ∈ N w) :
    F.card * (F.card + 4) ≤
      (∑ y ∈ F, (N y ∩ F).card) + ∑ w, (N w ∩ F).card * (N w ∩ F).card := by
  have localBound (y : X) (hy : y ∈ F) :
      F.card + 4 ≤ (N y ∩ F).card + ∑ w ∈ N y, (N w ∩ F).card := by
    let B (w : X) := (N w ∩ F).erase y
    have cover : F ⊆ ({y} ∪ (N y ∩ F)) ∪ (N y).biUnion B := by
      intro z hz
      rcases short y hy z hz with eq | h | ⟨w, hw, h⟩
      · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr eq.symm))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h, hz⟩))
      · by_cases eq : z = y
        · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr eq))
        · exact mem_union_right _
            (mem_biUnion.mpr ⟨w, hw, mem_erase.mpr ⟨eq, mem_inter.mpr ⟨h, hz⟩⟩⟩)
    have cost (w) (hw : w ∈ N y) : (B w).card + 1 = (N w ∩ F).card :=
      card_erase_add_one (mem_inter.mpr ⟨(sym w y).1 hw, hy⟩)
    have rem := sum_congr (s₁ := N y) rfl cost
    simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Nat.mul_one, five] at rem
    have h := card_le_card cover
    have a := card_union_le ({y} : Finset X) (N y ∩ F)
    have b := card_union_le ({y} ∪ (N y ∩ F)) ((N y).biUnion B)
    have c : ((N y).biUnion B).card ≤ ∑ w ∈ N y, (B w).card := card_biUnion_le
    simp only [card_singleton] at a
    omega
  have swap (y : X) : ∑ w ∈ N y, (N w ∩ F).card =
      ∑ w : X, if w ∈ N y then (N w ∩ F).card else 0 := by
    rw [← sum_filter]
    simp
  have total := sum_le_sum localBound
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at total
  simp_rw [swap] at total
  rw [sum_comm] at total
  have collect (w : X) : (∑ y ∈ F, if w ∈ N y then (N w ∩ F).card else 0) =
      (N w ∩ F).card * (N w ∩ F).card := by
    simp only [sym w _, ← sum_filter]
    simp [filter_mem_eq_inter, inter_comm]
  simpa only [collect, Nat.mul_add] using total

/-- The sizes of the four classes. -/
def size : Fin 4 → ℕ := ![1, 5, 20, 10]

/-- The local bounds on the numbers `r j` of neighbours in the classes `j` of a vertex of class
`i`. -/
def bounds (i : Fin 4) (r : Fin 4 → ℕ) : Prop :=
  r 0 = quota i 0 ∧ quota i 1 ≤ r 1 ∧
  (i = 0 ∨ i = 1 → r 3 = 0) ∧ (i = 2 → 1 ≤ r 3 ∧ r 3 ≤ 2) ∧ (i = 3 → 2 ≤ r 3 ∧ r 3 ≤ 3)

/-- A graph of degree five with classes of the sizes `size` and the local `bounds`, in which two
vertices of the last class are joined by a path of length at most two, is `Equitable`. -/
theorem equitable [Finite X] (N : X → Finset X) (x : X) (g : X → Fin 4) (S : Fin 4 → Finset X)
    (part : ∀ j v, v ∈ S j ↔ g v = j) (zero : ∀ v, g v = 0 ↔ v = x)
    (sz : ∀ j, (S j).card = size j)
    (sym : ∀ v w, v ∈ N w ↔ w ∈ N v) (five : ∀ v, (N v).card = 5)
    (localRows : ∀ v, bounds (g v) (fun j => (N v ∩ S j).card))
    (short : ∀ y ∈ S 3, ∀ z ∈ S 3, y = z ∨ z ∈ N y ∨ ∃ w ∈ N y, z ∈ N w) :
    Nonempty (Equitable N x) := by
  have := Fintype.ofFinite X
  let r (v : X) (j : Fin 4) := (N v ∩ S j).card
  change ∀ v, bounds (g v) (r v) at localRows
  have filter (V : Finset X) (j : Fin 4) : V.filter (fun v => g v = j) = V ∩ S j := by
    ext v
    simp [part]
  have globalSum (j : Fin 4) : ∑ v, r v j = 5 * size j :=
    (sum_in N sym five (S j)).trans (by rw [sz])
  have quotaSum (j : Fin 4) : ∑ v, quota (g v) j = 5 * size j := by
    rw [← sum_fiberwise' univ g (fun i => quota i j)]
    simp only [filter, univ_inter, sum_const, Nat.nsmul_eq_mul, sz]
    revert j
    decide +kernel
  have s₁ (v) : r v 1 = quota (g v) 1 := (equal_of_sum (fun v _ => (localRows v).2.1)
    (by rw [globalSum, quotaSum]) v (mem_univ v)).symm
  have cost (v : X) : r v 3 * r v 3 + (if g v = 2 then 2 else 0) ≤ 3 * r v 3 := by
    obtain ⟨_, _, lo, mid, hi⟩ := localRows v
    by_cases outside : g v = 0 ∨ g v = 1
    · have zero := lo outside
      have ne : g v ≠ 2 := by rcases outside with h | h <;> simp [h]
      simp [zero, ne]
    by_cases two : g v = 2
    · obtain ⟨a, b⟩ := mid two
      rcases (by omega : r v 3 = 1 ∨ r v 3 = 2) with zz | zz <;> simp [two, zz]
    · have three : g v = 3 := by
        have h := (g v).isLt
        omega
      obtain ⟨a, b⟩ := hi three
      rcases (by omega : r v 3 = 2 ∨ r v 3 = 3) with zz | zz <;> simp [two, zz]
  have budget := sum_le_sum (s := univ) (fun v _ => cost v)
  have fees : (∑ v, if g v = 2 then 2 else 0 : ℕ) = 40 := by
    rw [← sum_filter, filter, univ_inter, sum_const, sz]
    decide
  rw [sum_add_distrib, fees, ← mul_sum, globalSum] at budget
  change (∑ v, r v 3 * r v 3) + 40 ≤ 150 at budget
  have visits := pair_paths N (S 3) sym five short
  rw [sz] at visits
  change 10 * (10 + 4) ≤ (∑ v ∈ S 3, r v 3) + ∑ v, r v 3 * r v 3 at visits
  have cap (v) (hv : v ∈ S 3) : r v 3 ≤ 3 := ((localRows v).2.2.2.2 ((part _ _).1 hv)).2
  have full (v) (hv : v ∈ S 3) : r v 3 = 3 := by
    apply equal_of_sum cap _ v hv
    simp only [sum_const, Nat.nsmul_eq_mul, sz]
    change 10 * 3 ≤ _
    omega
  have s₃ (v) : r v 3 = quota (g v) 3 := by
    symm
    apply equal_of_sum (S := univ) _ _ v (mem_univ v)
    · intro w _
      have hs := localRows w
      generalize eq : g w = i at hs ⊢
      fin_cases i
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact (hs.2.2.2.1 rfl).1
      · exact (full _ ((part _ _).2 eq)).ge
    · rw [globalSum, quotaSum]
  refine ⟨⟨g, zero, ?_⟩⟩
  intro v j
  have total := card_eq_sum_card_fiberwise (s := N v) (t := univ) (f := g) (fun _ _ => mem_univ _)
  simp only [filter, five] at total
  change 5 = ∑ j, r v j at total
  have ideal (i : Fin 4) : ∑ j, quota i j = 5 := by
    revert i
    decide
  have eq := ideal (g v)
  simp only [Fin.sum_univ_four] at total eq
  rw [← (localRows v).1, ← s₁, ← s₃] at eq
  rw [filter]
  change r v j = _
  fin_cases j
  · exact (localRows v).1
  · exact s₁ _
  · change r v 2 = quota (g v) 2
    omega
  · exact s₃ _

end Bounded2997

end Cslib.RelationAlgebra
