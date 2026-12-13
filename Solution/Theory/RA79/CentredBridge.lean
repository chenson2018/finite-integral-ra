/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MixedDiamond

/-! # A missed simultaneous edge fixes every centred sign at its endpoint -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {A B C D H K : Vertex M}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

theorem Bridge.holes (n : Bridge A H D b d) (blue : Blue b) : Holes M A.val D.val := by
  intro F
  obtain ⟨x,o,_,_,w,u,_,_,wx,t⟩ := n.sample F
  exact ⟨x,o,w,u,fun r ↦ rb (reverseRed M r) blue wx,
    fun y m ↦ (t y m).1,fun y m ↦ (t y m).2.2⟩

include free in
/-- If A also centres a return on AB, the middle D of the missed
pair AH misses both leaves of the old cover. The blue order then
forces H into contact with the old middle C. -/
theorem Bridge.atCentre (n : Bridge A H D b d) (blue : Blue b) (m : Mid A B C b) :
    ¬ D.Adj B ∧ ¬ D.Adj C ∧ H.Adj C := by
  classical
  have h := n.holes blue
  have da := n.first.adjacent.symm free
  have db := h.excludeOfFree free A.property D.property da m.left B.property m.right
    C.property m.centre.cover
  have dc := h.excludeOfFree free A.property D.property da m.right C.property m.left
    B.property (fun x ↦ by have := m.centre.cover x; tauto)
  refine ⟨db,dc,?_⟩
  obtain ⟨F,f⟩ := observe free (Set.toFinite ({B,C} : Set (Vertex M))) D
  obtain ⟨E,e⟩ := observe free (Set.toFinite ({A,C} : Set (Vertex M))) H
  obtain ⟨_,_,y,o,w,u,_,yw,_,t⟩ := n.sample (F ∪ E)
  have p := f w (fun i ↦ u (by simp [i])) (fun x i ↦ (t x (by simp [i])).2.2)
  have q := e y (fun i ↦ o (by simp [i])) (fun x i ↦ (t x (by simp [i])).2.1)
  apply (q C (by simp)).mp
  by_contra cy
  exact m.order w y (mt (p B (by simp)).mp db) (mt (p C (by simp)).mp dc)
    (fun k ↦ n.miss (((q A (by simp)).mp k).symm free)) cy yw

/-- An arbitrarily accurate internal contact must agree with a
direction forced at all sufficiently accurate realizations. -/
theorem Inside.fixed {e : ℕ} (i : A.Inside C d) (r : Red d) (s : Red e)
    (k : Forces M A.val (C.InternalAt e)) : d = e := by
  obtain ⟨F,f⟩ := k
  obtain ⟨x,o,⟨_,z,cz,xz⟩,t⟩ := i F
  exact xz.symm.trans ((f x o t).sign s cz (xz.symm ▸ r))

include free in
theorem Bridge.centreSign (n : Bridge A H D b d) (blue : Blue b) (a : A.EndAt (7 - b))
    (m : Mid A B C b) (r : Red d) (G : Diagram M) : G.label A B = d := by
  have hc := (n.atCentre free blue m).2.2
  obtain ⟨K,_,ak,bk⟩ := m.openTriangle free blue a
  have ka := ak.symm free
  have eq := G.labels m.left ka ((G.cycSign m.left ak bk).trans
    (not_congr (G.reverse ak)) |>.trans not_not)
  have f := G.forceInternal free m.centre.cover m.left m.right ka (bk.symm free)
  exact eq.trans ((n.common free m.right hc).fixed r ((G.red _ _).mp ka) f).symm

include free in
/-- At a centre, two simultaneous contacts of opposite sign cannot
both be missed by the limiting graph. -/
theorem Mid.jointContact (m : Mid A B C b) (blue : Blue b) (a : A.EndAt (7 - b))
    (p : JointEdge A H b 1) (q : JointEdge A K b 2) : A.Adj H ∨ A.Adj K := by
  by_contra! miss
  obtain ⟨D,u⟩ := p.bridge free blue (.inl rfl) miss.1
  obtain ⟨_,v⟩ := q.bridge free blue (.inr rfl) miss.2
  obtain ⟨G⟩ := diagram free A
  have := u.centreSign free blue a m (.inl rfl) G
  have := v.centreSign free blue a m (.inr rfl) G
  omega

include free in
/-- Whenever a joint pair is adjacent, the sampled sign is the sign
in every diagram. A third vertex of a mixed triangle fixes it. -/
theorem JointEdge.sign (p : JointEdge A H b d) (blue : Blue b) (a : A.EndAt (7 - b))
    (h : H.EndAt b) (r : Red d) (ah : A.Adj H) (G : Diagram M) : G.label A H = d := by
  classical
  obtain ⟨K,ak,hk,_⟩ := mixedTriangle free blue a h ah
  obtain ⟨F,f⟩ := G.forceEdge free ak hk ah
  obtain ⟨E,e⟩ := H.property.contactTest free K.property
  obtain ⟨x,o,y,u,v,t,g⟩ := p (F ∪ E)
  have z : K.InternalAt (G.label A H) x := f x (fun i ↦ o (by simp [i]))
    (fun w i ↦ (t w (by simp [i])).1)
  have ky := (e y (fun i ↦ u (by simp [i])) (fun w i ↦ (g w (by simp [i])).1)).mpr hk
  exact (z.sign ((G.red _ _).mp ah) ky (v.symm ▸ r)).symm.trans v

include free in
/-- Every simultaneous pair of the opposite sign completes a
triangle on the given centred edge. -/
theorem Mid.jointTriangle (m : Mid A B C b) (blue : Blue b) (a : A.EndAt (7 - b))
    (l : B.EndAt b) (h : H.EndAt b) (p : JointEdge A H b d) (r : Red d)
    (G : Diagram M) (diff : G.label A B ≠ d) : A.Adj H ∧ B.Adj H := by
  have ah : A.Adj H := by
    by_contra miss
    obtain ⟨_,n⟩ := p.bridge free blue r miss
    exact diff (n.centreSign free blue a m r G)
  exact ⟨ah,(G.fullLink free blue a l h m.left ah).mpr fun e ↦
    diff ((G.labels m.left ah e).trans (p.sign free blue a h r ah G))⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
