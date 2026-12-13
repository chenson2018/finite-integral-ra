/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FiniteCentre
public import Solution.Theory.RA79.ActiveTargets

/-! # Neighbours at one finite end, even without a mixed edge -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I P Q L : Vertex M} {b d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- Follow a simultaneous mixed pair of prescribed sign by an actual
edge of the same sign. The chord has a prescribed internal contact.
If the first vertex is inactive, the last one can centre the second edge. -/
theorem JointEdge.contact (m : JointEdge I L (7 - b) d) (G : Diagram M)
    (blue : Blue b) (i : I.EndAt b) (l : L.EndAt (7 - b)) (p : P.EndAt b)
    (r : Red d) (lp : Arc G (d = 1) L P) :
    I.Inside P d ∧ (I.Active (7 - b) ∨ ∃ E, Mid P L E (7 - b)) := by
  have i' : I.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  by_cases il : I.Adj L
  · have same := m.sign free (br blue) i' l r il G
    have a : Arc G (d = 1) I L := ⟨il,by unfold Diagram.arrow; rw [same]⟩
    have ip := a.chord free lp blue i l p
    have f := (G.forceEdge free ip lp.edge il).fromLimit I.property
    rw [same] at f
    refine ⟨f,?_⟩
    rcases centreOnTriangle free (br blue) i' p' l il (lp.edge.symm free) ip with c|c
    · obtain ⟨E,t⟩ := c.mid (br blue)
      exact .inl ⟨L,E,l,t⟩
    exact .inr (c.mid (br blue))
  obtain ⟨_,n⟩ := m.bridge free (br blue) r il
  have rev := n.flip free (br blue) r
  rw [bd blue] at rev
  have back : G.label P L = 3 - d := by
    have h := lp.reverse
    have t := (G.red _ _).mp (lp.edge.symm free)
    unfold Diagram.arrow at h
    unfold Red at r t
    omega
  obtain ⟨_,u⟩ := rev.chord free blue l p (lp.edge.symm free) G back
  rw [rd r] at u
  refine ⟨u,.inr ?_⟩
  rcases oneMid free blue l p lp.edge with ⟨_,v⟩|⟨_,v⟩
  · have h := rev.centreSign free blue l v (rr r) G
    have t := lp.sign
    unfold Diagram.arrow at t
    unfold Red at r
    omega
  exact ⟨_,v⟩

include free in
/-- A neighbour P with an internal contact of either prescribed sign
can be found on a mixed triangle P,Q,L, with Q missing I. -/
theorem EndAt.finiteContact (i : I.EndAt b) (G : Diagram M) (blue : Blue b)
    (sm : Set.Finite {W : Vertex M | W.EndAt b}) (r : Red d) :
    ∃ P Q L : Vertex M, P.EndAt b ∧ Q.EndAt b ∧ L.EndAt (7 - b) ∧
      I.Inside P d ∧ ¬ I.Adj Q ∧ Arc G (d = 1) P Q ∧ Arc G (d = 1) Q L ∧
      Arc G (d = 1) L P ∧ (I.Active (7 - b) ∨ ∃ E, Mid P L E (7 - b)) := by
  have i' : I.EndAt (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨L,l,m⟩ := i'.jointEdge (br blue) r
  obtain ⟨⟨P,p,lp⟩,Q,q,ql⟩ := arcsAtFinite free sm G (d = 1) blue l
  have qp := ql.chord free lp blue q l p
  have pq := ql.prev free (qp.symm free) (lp.edge.symm free)
  obtain ⟨u,c⟩ := m.contact free G blue i l p r lp
  refine ⟨P,Q,L,p,q,l,u,?_,pq,ql,lp,c⟩
  intro iq
  have e := u.fixed r ((G.red _ _).mp iq) (G.forceEdge free u.adjacent qp iq)
  have a : Arc G (d = 1) I Q := ⟨iq,by unfold Diagram.arrow; rw [e]⟩
  exact a.join free pq u.adjacent

include free in
theorem EndAt.twoNeighbours (i : I.EndAt b) (blue : Blue b)
    (sm : Set.Finite {W : Vertex M | W.EndAt b}) :
    ∃ P Q : Vertex M, P.EndAt b ∧ Q.EndAt b ∧ I.Adj P ∧ I.Adj Q ∧ Q ≠ P := by
  obtain ⟨G⟩ := diagram free I
  obtain ⟨P,_,_,p,_,_,u,_⟩ := i.finiteContact free G blue sm (.inl rfl)
  obtain ⟨Q,q,iq,ne⟩ := u.extraAtFinite free (.inl rfl) blue sm
  exact ⟨P,Q,p,q,u.adjacent,iq,ne⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
