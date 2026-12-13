/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ShortEnd

/-! # Excluding a diamond at the short end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {G : Diagram M} {s : Prop}
  {I H J R : Vertex M} {b : ℕ} (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
theorem ShortEnd.notDiamond (t : ShortEnd G s b I H J R) : ¬ I.Adj J := by
  intro ij
  have blue := br t.blue
  have liftEnd {W : Vertex M} (w : W.EndAt b) : W.EndAt (7 - (7 - b)) := by
    rwa [bd t.blue]
  have small : Set.Finite {W : Vertex M | W.EndAt (7 - (7 - b))} := by
    rw [bd t.blue]
    exact t.sm
  have descend {U C E : Vertex M} (u : U.EndAt b) (c : C.EndAt (7 - b))
      (m : Mid U C E (7 - b)) :
      ∃ W, W.EndAt b ∧ ¬ U.Adj W ∧ ¬ W.Adj C ∧ E.Inside W (G.label U C) := by
    obtain ⟨W,w,h⟩ := m.finiteCentre free G blue small (liftEnd u) c
    rw [bd t.blue] at w
    exact ⟨W,w,h⟩
  -- Neither of the two universal vertices can centre a mixed edge.
  have noI {C : Vertex M} (c : C.EndAt (7 - b)) : ¬ CanCentre I C (7 - b) := by
    intro p
    obtain ⟨_,m⟩ := p.mid blue
    obtain ⟨W,w,u,v,_⟩ := descend t.i c m
    rcases t.all W w with rfl|rfl|rfl|rfl
    · exact v m.left
    · exact u t.ih.edge
    · exact u ij
    exact u t.ir
  have noJ {C : Vertex M} (c : C.EndAt (7 - b)) : ¬ CanCentre J C (7 - b) := by
    intro p
    obtain ⟨_,m⟩ := p.mid blue
    obtain ⟨W,w,u,v,_⟩ := descend t.j c m
    rcases t.all W w with rfl|rfl|rfl|rfl
    · exact u (ij.symm free)
    · exact u (t.hj.edge.symm free)
    · exact v m.left
    exact u t.jr
  have other {C U : Vertex M} (c : C.EndAt (7 - b)) (u : U.EndAt b) (cu : C.Adj U) :
      ∃ V, V.EndAt b ∧ C.Adj V ∧ U.Adj V := by
    have r := (G.red _ _).mp cu
    obtain ⟨V,v,cv,e⟩ := G.signsAtFiniteEnd free t.blue t.sm c (rr r)
    refine ⟨V,v,cv,(G.fullLink free t.blue c u v cu cv).mpr ?_⟩
    unfold Diagram.arrow
    unfold Red at r
    omega
  have atR {C : Vertex M} (c : C.EndAt (7 - b)) (cr : C.Adj R) :
      (C.Adj I ∨ C.Adj J) ∧ CanCentre R C (7 - b) := by
    obtain ⟨V,v,cv,rv⟩ := other c t.r cr
    have p := centreOnTriangle free blue (liftEnd t.r) (liftEnd v) c
      (cr.symm free) (cv.symm free) rv
    rcases t.all V v with rfl|rfl|rfl|rfl
    · exact ⟨.inl cv,p.resolve_right (noI c)⟩
    · exact (t.hr (rv.symm free)).elim
    · exact ⟨.inr cv,p.resolve_right (noJ c)⟩
    exact (irreflexive free _ rv).elim
  obtain ⟨A,a,ai,ah⟩ := t.left
  have pc := centreOnTriangle free blue (liftEnd t.i) (liftEnd t.h) a
    (ai.symm free) (ah.symm free) t.ih.edge
  obtain ⟨E,m⟩ := (pc.resolve_left (noI a)).mid blue
  obtain ⟨W,w,hw,wa,ew⟩ := descend t.h a m
  have wr : W = R := by
    rcases t.all W w with rfl|rfl|rfl|e
    · exact (hw (t.ih.edge.symm free)).elim
    · exact (wa m.left).elim
    · exact (hw t.hj.edge).elim
    exact e
  subst W
  -- A low avoiding H has to meet R, which therefore sees both signs.
  obtain ⟨C,c,ch⟩ := avoidAt free blue H
  have cr : C.Adj R := by
    by_contra n
    have only {U : Vertex M} (u : U.EndAt b) (cu : C.Adj U) :
        ¬ CanCentre U C (7 - b) := by
      rcases t.all U u with rfl|rfl|rfl|rfl
      · exact noI c
      · exact (ch cu).elim
      · exact noJ c
      exact (n cu).elim
    obtain ⟨U,u,cu,_⟩ := G.signsAtFiniteEnd free t.blue t.sm c (.inl rfl)
    obtain ⟨V,v,cv,uv⟩ := other c u cu
    exact (centreOnTriangle free blue (liftEnd u) (liftEnd v) c
      (cu.symm free) (cv.symm free) uv).elim (only u cu) (only v cv)
  obtain ⟨_,mc⟩ := (atR c cr).2.mid blue
  obtain ⟨D,d,rd,cd⟩ := mc.openTriangle free blue (liftEnd t.r)
  have pick : ∃ B, B.EndAt (7 - b) ∧ Arc G s R B := by
    by_cases eq : G.arrow R C ↔ s
    · exact ⟨C,c,cr.symm free,eq⟩
    have h := G.cycSign (cr.symm free) rd cd
    refine ⟨D,d,rd,?_⟩
    clear * - h eq
    tauto
  obtain ⟨B,l,rb⟩ := pick
  obtain ⟨bi,pb⟩ := atR l (rb.edge.symm free)
  have ji := t.ih.prev free (ij.symm free) (t.hj.edge.symm free)
  have rj := ji.prev free (t.jr.symm free) (t.ir.symm free)
  have bi' := bi.resolve_right (rb.fork rj)
  have ha := t.ih.next free (ah.symm free) (ai.symm free)
  have ba := (rb.next free bi' (t.ir.symm free)).join free
    (ha.next free ai (t.ih.edge.symm free))
  have bh := (m.finiteCentreContact free G ew rb.edge
    (G.labels rb.edge ha.edge (rb.sign.trans ha.sign.symm))).resolve_right ba
  obtain ⟨_,mb⟩ := pb.mid blue
  obtain ⟨V,v,rv,vb,_⟩ := descend t.r l mb
  rcases t.all V v with rfl|rfl|rfl|rfl
  · exact rv (t.ir.symm free)
  · exact vb (bh.symm free)
  · exact rv (t.jr.symm free)
  exact vb rb.edge

end RACatalog.S0N2.RA79.PageCover.Vertex
