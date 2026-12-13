/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CentredParts

/-! # All sampled returns centred at a fixed end limit have the same sign -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B I J H : Vertex M} {b : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- For two sampled returns with the same centre, either leaf can
replace the other in its cover. -/
theorem Mid.swapLeaf (m : Mid I J A b) (n : Mid I H B b)
    (u : Interpolates I J A b) (v : Interpolates I H B b)
    (blue : Blue b) (h : H.EndAt b) : ∀ y, I.val y ∨ H.val y ∨ A.val y := by
  classical
  intro y
  by_contra! bad
  obtain ⟨F,f⟩ := (forcesNotOfNotFrom (irreflexive free H)).both
    ((forcesNotOfNotFrom (fun e : H.Adj B ↦ (n.disjoint free n).1 (e.symm free))).both
    (forcesNotOfNotFrom (fun e : H.Adj A ↦ (m.disjoint free n).1 (e.symm free))))
  obtain ⟨x,o,t⟩ := h (insert y F)
  obtain ⟨hx,bx,ax⟩ := f x (fun w ↦ o (by simp [w])) (fun z w ↦ (t z (by simp [w])).1)
  obtain ⟨e,k⟩ := t y (by simp)
  have yx := k.resolve_left (mt e.mpr bad.2.1)
  have ex : ∃ z, ¬ I.val z ∧ ¬ B.val z := by
    let : Nonempty X := ⟨y⟩
    by_contra! none
    exact noCofiniteCover M ∅ (fun z _ ↦ or_iff_not_imp_left.mpr (none z))
      I.property.allFrom.block B.property.allFrom.block
  obtain ⟨z,iz,bz⟩ := ex
  obtain ⟨E,g⟩ := (forcesNotOfNotFrom (n.disjoint free m).1).both
    (forcesNotOfNotFrom (n.disjoint free m).2)
  obtain ⟨p,l,⟨xp,_⟩,s⟩ := v x z hx bx iz bz E
  obtain ⟨jp,ap⟩ := g p l s
  obtain ⟨q,_,⟨pq,qy⟩,w⟩ := u p y jp ap bad.1 bad.2.2 {x}
  exact tri blue yx (step M blue xp pq (mt (w x (by simp)).mpr ax)) qy

include free in
theorem Mid.independentLeaves (m : Mid I J A b) (u : Interpolates I J A b) (c : CanCentre I H b)
    (blue : Blue b) (h : H.EndAt b) : ¬ J.Adj H := by
  intro jh
  obtain ⟨B,n,v⟩ := c.interpolate blue
  obtain ⟨G⟩ := diagram free I
  have hi := n.left.symm free
  have ji := m.left.symm free
  have e := G.internal free (m.swapLeaf free n u v blue h) n.left m.right ji jh
  have f := G.forceInternal free m.centre.cover m.left m.right hi (jh.symm free)
  have eq := e.fixed ((G.red _ _).mp ji) ((G.red _ _).mp hi) f
  have s := G.cycSign m.left n.left jh
  have x := G.reverse m.left
  have y := G.reverse n.left
  unfold Diagram.arrow at x y s
  rw [eq] at x
  tauto

variable {G : Diagram M} {s : Prop} {W : Vertex M}

structure CentredArc (G : Diagram M) (s : Prop) (b : ℕ) (I J A : Vertex M) : Prop where
  blue : Blue b
  i : I.EndAt (7 - b)
  j : J.EndAt b
  arc : Arc G s I J
  mid : Mid I J A b
  interp : Interpolates I J A b

namespace CentredArc

include free in
/-- Extend backwards. The new source is the only possible centre
of the new edge, so the same extension can be repeated. -/
theorem before (p : CentredArc G s b I J A) :
    ∃ H B, CentredArc G s (7 - b) H I B ∧ ¬ CanCentre I H b := by
  obtain ⟨H,h,hi⟩ := ((p.mid.hasLink free p.blue p.i p.j).arcs free G s).2
  have hj := hi.chord free p.arc p.blue h p.i p.j
  have no := fun c ↦ p.mid.independentLeaves free p.interp c p.blue h (hj.symm free)
  obtain ⟨B,n,v⟩ := ((oneCentre free p.blue p.i h (hi.edge.symm free)).resolve_left no).interpolate
    (br p.blue)
  exact ⟨H,B,⟨br p.blue,by rwa [bd p.blue],p.i,hi,n,v⟩,no⟩

include free in
theorem chord (p : CentredArc G s b I J A) (q : CentredArc G s (7 - b) J H B) :
    I.Adj H := p.arc.chord free q.arc (br p.blue) p.i q.i q.j

include free in
theorem middles (p : CentredArc G s b I J A) (q : CentredArc G s (7 - b) J H B) :
    A.Adj B :=
  q.mid.covers free (p.mid.disjoint free p.mid).1
    (fun h ↦ p.mid.misses free ((p.chord free q).symm free) (q.arc.edge.symm free) (h.symm free))

include free in
/-- On any triangle containing two successive middles the edge
between them is directed like the original path. -/
theorem middleSign (p : CentredArc G s b I J A) (q : CentredArc G s (7 - b) J H B)
    (aw : A.Adj W) (bw : B.Adj W) : Arc G s A B := by
  have ab := p.middles free q
  have jb := G.internal free q.mid.centre.cover q.arc.edge q.mid.right p.arc.edge (p.chord free q)
  have bj := G.internal free (A := I) (B := A) (C := J)
    (fun x ↦ by have := p.mid.centre.cover x; tauto) (ab.symm free)
    (q.mid.right.symm free) (bw.symm free) (aw.symm free)
  have ne : G.label I J ≠ G.label W B :=
    fun e ↦ Inside.opposed free jb (e.symm ▸ bj) ((G.red _ _).mp p.arc.edge)
  have h := G.cycSign (ab.symm free) bw aw
  have g := G.reverse ab
  have f := G.reverse bw
  have t := p.arc.sign
  have x := (G.red _ _).mp p.arc.edge
  have y := (G.red _ _).mp (bw.symm free)
  refine ⟨ab,?_⟩
  unfold Diagram.arrow at *
  unfold Red at x y
  rw [← t]
  omega

end CentredArc
end RACatalog.S0N2.RA79.PageCover.Vertex
