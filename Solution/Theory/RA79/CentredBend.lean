/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CentredSamples
public import Solution.Theory.RA79.EndDirections

/-! # A red path from a middle sample back to its centre -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I J A : Vertex M} {b : ℕ}

/-- Both legs have the centre's internal direction in the middle support.
Their common endpoint must lie in the leaf alone. -/
theorem Centred.bend (p : Centred I J A b) (all : EndReflection M) {d : ℕ} (r : Red d)
    (ia : EndForces M I.val (A.InternalAt d) (7 - b)) (F : Finset X) :
    ∃ l ∉ F, (∀ x ∈ F, (I.val x ↔ Red (M.L x l)) ∧ (Red (M.L x l) ∨ M.L x l = 7 - b)) ∧
      ∃ a z, Marker I J A b F a ∧ M.L a z = d ∧ M.L z l = d ∧
        ¬ I.val z ∧ ¬ A.val z ∧ J.val z ∧ J.val l := by
  classical
  have h : EndInside I A (7 - b) d := ia.sample p.left
  have n : ¬ A.Inside I d := fun t ↦ h.opposed all (br p.blue) t r
  obtain ⟨E,e⟩ := not_forall.mp n
  obtain ⟨T,t⟩ := ia.pair (From.forceEnd (p.edge.endSymm all p.i p.j) all (br p.blue))
  obtain ⟨l,o,u,a,m,al⟩ := p.sample all (F ∪ E ∪ T)
  obtain ⟨i,j⟩ := t l (fun w ↦ o (by simp [w])) (fun x w ↦ u x (by simp [w]))
  have ne : a ≠ l := fun eq ↦ m.leaf (eq.symm ▸ j)
  have blue := p.blue
  have miss : M.L a l ≠ d := by unfold Blue at blue; unfold Red at r; omega
  obtain ⟨z,az,zl⟩ := redPath M r ne miss
  have iz : ¬ I.val z := fun v ↦ e ⟨a,fun w ↦ m.out (by simp [w]),
    ⟨m.centre,z,v,az⟩,fun x w ↦ m.exactOn x (by simp [w])⟩
  have nz : ¬ A.val z := by
    intro v
    have g := rev r zl
    have f := i.sign r v (g.symm ▸ rr r)
    omega
  exact ⟨l,fun w ↦ o (by simp [w]),fun x w ↦ u x (by simp [w]),a,z,
    m.restrict (by intro x w; simp [w]),az,zl,iz,nz,
    ((p.mid.centre.cover z).resolve_left iz).resolve_right nz,j⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
