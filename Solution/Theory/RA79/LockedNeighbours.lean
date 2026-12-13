/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReversalTriangles

/-! # Low neighbours when one internal direction is forced -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A Q I K : Vertex M} {d : ℕ} {R : X → ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- If two neighbours supply the same internal direction, the edge
between their representatives would have that label in both directions. -/
theorem Locked.independent (h : Locked A d) (i : I.EndAt 4) (k : K.EndAt 4)
    (ia : I.Adj A) (ka : K.Adj A) : ¬ I.Adj K := by
  classical
  intro ik
  obtain ⟨F,f⟩ := h.force I i ia
  obtain ⟨G,g⟩ := I.property.contactTest free K.property
  obtain ⟨x,o,e⟩ := I.property (F ∪ G)
  obtain ⟨ax,p,ap,hp⟩ := f x (fun m ↦ o (by simp [m])) (fun t m ↦ e t (by simp [m]))
  have kx := (g x (fun m ↦ o (by simp [m])) (fun t m ↦ e t (by simp [m]))).mpr ik
  obtain ⟨y,_,⟨ay,q,aq,hq⟩,t⟩ := (h.force K k ka).fromLimit K.property {x}
  have xy := (t x (by simp)).mp kx
  obtain ⟨b,r,u⟩ := A.property.allFrom.block x ax
  obtain ⟨c,s,v⟩ := A.property.allFrom.block y ay
  have := u p ap
  have := u y ay
  have := v q aq
  have := v x ax
  have := rev xy rfl
  have rd' := h.red
  unfold Red at r s rd' xy
  omega

end RACatalog.S0N2.RA79.PageCover.Vertex
