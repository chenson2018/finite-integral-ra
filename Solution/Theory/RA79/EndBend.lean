/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndPair

/-! # A red path at two successive returns under end agreement -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.EndReturn
open Deletion
variable {X : Type*} {M : code.Rep X}

/-- Take the common end and first middle simultaneously. The internal
directions at those two samples force a red path between them to pass
through both outer supports and miss the common support. -/
theorem bend {A B C P Q : Vertex M} {b : ℕ}
    (m : EndReturn A B P b 1) (n : EndReturn B C Q (7 - b) 1)
    (all : SeparatedEnds M) (F : Finset X) :
    ∃ v ∉ F, ∃ p ∉ F, ∃ z, M.L v z = 1 ∧ M.L z p = 1 ∧
      A.val p ∧ B.val p ∧ Q.val p ∧ A.val z ∧ C.val z ∧ ¬ B.val z ∧
      (∀ x ∈ F, (B.val x ↔ Red (M.L x v)) ∧ (Red (M.L x v) ∨ M.L x v = b)) ∧
      ∀ x ∈ F, P.val x ↔ Red (M.L x p) := by
  classical
  obtain ⟨U,u⟩ := m.reverse.intoMiddle all
  obtain ⟨V,w⟩ := m.reverse.fromMiddle all
  have mid := n.reverse.intoMiddle all
  rw [bd m.blue] at mid
  obtain ⟨E,e⟩ := (m.intoMiddle all).pair mid
  obtain ⟨G,g⟩ := m.reverse.sharedTest n all
  obtain ⟨l,lo,v,vo,p,po,lv,vp,pl,s,t,h⟩ := m.sample (U ∪ V ∪ E ∪ G ∪ F)
  obtain ⟨bp,qp⟩ := g l (fun i ↦ lo (by simp [i])) p (fun i ↦ po (by simp [i]))
    (flip M m.blue pl) (fun x i ↦ s x (by simp [i]))
    (fun x i ↦ h x (by simp [i]))
  have ap := w p (fun i ↦ po (by simp [i])) (fun x i ↦ h x (by simp [i]))
  have lp := u l (fun i ↦ lo (by simp [i])) (fun x i ↦ s x (by simp [i]))
  obtain ⟨pv,qv⟩ := e v (fun i ↦ vo (by simp [i])) (fun x i ↦ t x (by simp [i]))
  have k := m.blue
  have ne : v ≠ p := by rintro rfl; rw [M.L_self] at vp; omega
  obtain ⟨z,vz,zp⟩ := redPath M m.red ne (by omega)
  have bz : ¬ B.val z := by
    intro j
    have h := rev (.inl rfl) zp
    have := m.secondSign ap bp j (.inr h)
    omega
  have pz : ¬ P.val z := by
    intro j
    obtain ⟨d,r,a⟩ := P.property.allFrom.block v pv
    have := a l lp
    have := a z j
    have := rev (.inl rfl) lv
    unfold Red at r
    omega
  have qz : ¬ Q.val z := by
    intro j
    obtain ⟨d,r,a⟩ := Q.property.allFrom.block z j
    have := a p qp
    have := a v qv
    have := rev m.red vz
    unfold Red at r
    omega
  exact ⟨v,fun i ↦ vo (by simp [i]),p,fun i ↦ po (by simp [i]),z,vz,zp,ap,bp,qp,
    ((m.cover z).resolve_right (not_or.mpr ⟨bz,pz⟩)),
    ((n.cover z).resolve_left bz).resolve_right qz,bz,
    fun x i ↦ t x (by simp [i]),fun x i ↦ h x (by simp [i])⟩

end RACatalog.S0N2.RA79.PageCover.Vertex.EndReturn
