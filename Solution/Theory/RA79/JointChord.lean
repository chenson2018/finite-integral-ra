/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CentredBridge

/-! # A real arrow followed by a missed simultaneous arrow -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {A H P K : Vertex M}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- The exclusive part of H has a point outside K. Take the red path
from the middle representative back to the representative of A.
Its bend avoids A and P by the bridge directions, and K by the
internal direction forced by the mixed triangle. -/
theorem Bridge.exclusive (m : Bridge A H P b d) (blue : Blue b)
    (a : A.EndAt (7 - b)) (k : K.EndAt b) (ka : K.Adj A) (G : Diagram M)
    (s : G.label K A = d) : ∃ z, ¬ A.val z ∧ ¬ P.val z ∧ ¬ K.val z := by
  classical
  have r : Red d := s ▸ (G.red _ _).mp ka
  obtain ⟨T,at',kt,_⟩ := mixedTriangle free blue a k (ka.symm free)
  have eq := (G.labels at' ka (((G.cycSign at' (ka.symm free) (kt.symm free)).trans
    (not_congr (G.reverse (ka.symm free)))).trans not_not)).trans s
  have force := G.forceEdge free (ka.symm free) (kt.symm free) at'
  rw [eq] at force
  have pa := m.second.acrossCover free (rr r) m.cover m.first.adjacent
  have noW : ¬ P.Inside A d := fun h ↦ Inside.opposed free m.first h r
  have noL : ¬ A.Inside P (3 - d) := fun h ↦ Inside.opposed free pa h (rr r)
  obtain ⟨F,f⟩ := (forcesNotOfNotFrom noW).both (P.property.contactTest free A.property)
  obtain ⟨E,e⟩ :=
    (forcesNotOfNotFrom noL).both (force.both (A.property.contactTest free P.property))
  obtain ⟨l,o,_,_,w,u,_,_,wl,t⟩ := m.sample (F ∪ E)
  obtain ⟨nw,aw⟩ := f w (fun h ↦ u (by simp [h])) (fun x h ↦ (t x (by simp [h])).2.2)
  obtain ⟨nl,kl,pl⟩ := e l (fun h ↦ o (by simp [h])) (fun x h ↦ (t x (by simp [h])).1)
  have ne : w ≠ l := by
    rintro rfl
    rw [M.L_self] at wl
    unfold Blue at blue
    omega
  obtain ⟨z,wz,zl⟩ := redPath M r ne (fun h ↦ by unfold Blue at blue; unfold Red at r; omega)
  refine ⟨z,fun h ↦ nw ⟨aw.mpr (m.first.adjacent.symm free),z,h,wz⟩,
    fun h ↦ nl ⟨pl.mpr m.first.adjacent,z,h,rev r zl⟩,fun h ↦ ?_⟩
  have c : K.InternalAt d l := kl
  have := c.sign r h ((rev r zl).symm ▸ rr r)
  have := rev r zl
  unfold Red at r
  omega

include free in
/-- The outer vertices of a real mixed arrow followed by a missed
simultaneous arrow see each other. The contact has a prescribed
internal direction even if it lies on no triangle. -/
theorem Bridge.chord (m : Bridge A H P b d) (blue : Blue b) (a : A.EndAt (7 - b))
    (k : K.EndAt b) (ka : K.Adj A) (G : Diagram M) (s : G.label K A = d) :
    H.Adj K ∧ H.Inside K (3 - d) := by
  classical
  have r : Red d := s ▸ (G.red _ _).mp ka
  have kp : ¬ K.Adj P := by
    intro kp
    have f := G.forceEdge free m.first.adjacent kp (ka.symm free)
    have e := m.first.fixed r ((G.red _ _).mp (ka.symm free)) f
    have := G.reverse ka
    unfold Diagram.arrow at this
    unfold Red at r
    omega
  suffices hk : H.Adj K from ⟨hk,(m.flip free blue r).common free hk (ka.symm free)⟩
  by_contra miss
  obtain ⟨z,az,pz,kz⟩ := m.exclusive free blue a k ka G s
  obtain ⟨F,f⟩ := observe free (Set.toFinite ({H,P} : Set (Vertex M))) K
  obtain ⟨u,o,t⟩ := k (insert z F)
  have obs := f u (fun h ↦ o (by simp [h])) (fun x h ↦ (t x (by simp [h])).1)
  obtain ⟨p,q⟩ := t z (by simp)
  exact m.order u z (mt (obs H (by simp)).mp (fun h ↦ miss (h.symm free)))
    (mt (obs P (by simp)).mp kp) az pz (q.resolve_left (mt p.mpr kz))

end RACatalog.S0N2.RA79.PageCover.Vertex
