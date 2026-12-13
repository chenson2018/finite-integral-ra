/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ShortEnd

/-! # Extending mixed triangles at a finite end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I H J R A L P Q : Vertex M}
  {b : ℕ} {s : Prop} {G : Diagram M}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- In a finite end, each directed edge on a mixed triangle has a
different neighbour at its source. This neighbour starts another
edge on a mixed triangle, in the original direction. -/
theorem Arc.finitePredecessor (ih : Arc G s I H) (blue : Blue b)
    (sm : Set.Finite {W : Vertex M | W.EndAt b}) (i : I.EndAt b)
    (ai : A.Adj I) (ah : A.Adj H) :
    ∃ P Q L : Vertex M, P.EndAt b ∧ Q.EndAt b ∧ L.EndAt (7 - b) ∧
      I.Adj P ∧ P ≠ H ∧ Arc G s P Q ∧ L.Adj P ∧ L.Adj Q := by
  have r := (G.red _ _).mp ih.edge
  obtain ⟨P,Q,L,p,q,l,u,_,pq,ql,lp,_⟩ := i.finiteContact free G blue sm r
  refine ⟨P,Q,L,p,q,l,u.adjacent,?_,⟨pq.edge,pq.sign.trans ih.sign⟩,lp.edge,ql.edge.symm free⟩
  rintro rfl
  have f := G.forceEdge free ih.edge ah (ai.symm free)
  have d := u.fixed r ((G.red _ _).mp (ai.symm free)) f
  have y := G.cycSign ih.edge (ai.symm free) (ah.symm free)
  unfold Diagram.arrow at y
  rw [d] at y
  exact (iff_not_self y)

namespace ShortEnd

theorem flip (t : ShortEnd G s b I H J R) (hi : H.Adj I) (jh : J.Adj H) :
    ShortEnd G (¬ s) b J H I R := by
  refine ⟨t.blue,t.sm,t.j,t.h,t.i,t.r,fun V v ↦ ?_,t.hj.flip jh,t.ih.flip hi,t.hr,
    t.jr,t.ir,t.ij.symm,t.ne,?_,?_⟩
  · have := t.all V v
    tauto
  · obtain ⟨X,x,xh,xj⟩ := t.right
    exact ⟨X,x,xj,xh⟩
  obtain ⟨X,x,xi,xh⟩ := t.left
  exact ⟨X,x,xh,xi⟩

include free in
/-- A second incoming edge at J, also on a mixed triangle, leaves
no way for J to realize the outgoing sign at its own end. -/
private theorem noSink (t : ShortEnd G s b I H J R) (miss : ¬ I.Adj J)
    (rj : Arc G s R J) (l : L.EndAt (7 - b)) (lj : L.Adj J) (lr : L.Adj R) : False := by
  obtain ⟨B,u,bh,bj⟩ := t.right
  have sides (U : Vertex M) (v : U.EndAt b) (ju : J.Adj U) : U = H ∨ U = R := by
    rcases t.all U v with rfl|rfl|rfl|rfl
    · exact (miss (ju.symm free)).elim
    · exact .inl rfl
    · exact (irreflexive free _ ju).elim
    exact .inr rfl
  have tri (U : Vertex M) (v : U.EndAt b) (ju : J.Adj U) :
      ∃ D, J.Adj D ∧ U.Adj D ∧ (D.EndAt b ∨ D.EndAt (7 - b)) := by
    rcases sides U v ju with rfl|rfl
    · exact ⟨B,bj.symm free,bh.symm free,.inr u⟩
    exact ⟨L,lj.symm free,lr.symm free,.inr l⟩
  obtain ⟨U,v,ju,e⟩ := G.signsOfTriangles free t.blue t.sm tri ((G.red _ _).mp rj.edge)
  have h : G.arrow J U ↔ s := by unfold Diagram.arrow; rw [e]; exact rj.sign
  have k : G.arrow J U ↔ ¬ s := by
    rcases sides U v ju with eq|eq
    · rw [eq]; exact t.hj.reverse
    rw [eq]; exact rj.reverse
  exact iff_not_self (h.symm.trans k)

include free in
theorem closePath (t : ShortEnd G s b I H J R) (miss : ¬ I.Adj J) :
    Arc G s R I ∧ ∃ L : Vertex M, L.EndAt (7 - b) ∧ L.Adj R ∧ L.Adj I := by
  obtain ⟨A,_,ai,ah⟩ := t.left
  obtain ⟨P,Q,L,p,q,l,ip,ne,pq,lp,lq⟩ :=
    t.ih.finitePredecessor free t.blue t.sm t.i ai ah
  have pr : P = R := by
    rcases t.all P p with e|e|e|e
    · exact (irreflexive free I (e ▸ ip)).elim
    · exact (ne e).elim
    · exact (miss (e ▸ ip)).elim
    exact e
  subst P
  rcases t.all Q q with e|e|e|e
  · subst Q
    exact ⟨pq,L,l,lp,lq⟩
  · exact (t.hr (e ▸ pq.edge.symm free)).elim
  · subst Q
    exact (t.noSink free miss pq l lq lp).elim
  exact (irreflexive free R (e ▸ pq.edge)).elim

end ShortEnd
end RACatalog.S0N2.RA79.PageCover.Vertex
