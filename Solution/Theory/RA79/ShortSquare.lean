/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ShortEnd
public import Solution.Theory.RA79.ForcedRows

/-! # A four-cycle with all four edges on mixed triangles -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {G : Diagram M} {s : Prop} {b : ℕ}
  {I H J R : Vertex M} (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- The four triangles would give a clique on their four opposite-end vertices. -/
theorem ShortEnd.noSquare (t : ShortEnd G s b I H J R)
    (jr : Arc G s J R) (ri : Arc G s R I)
    (c : ∃ C : Vertex M, C.EndAt (7 - b) ∧ C.Adj J ∧ C.Adj R)
    (d : ∃ D : Vertex M, D.EndAt (7 - b) ∧ D.Adj R ∧ D.Adj I) : False := by
  obtain ⟨A,a,ai,ah⟩ := t.left
  obtain ⟨B,l,bh,bj⟩ := t.right
  obtain ⟨C,c,cj,cr⟩ := c
  obtain ⟨D,d,dr,di⟩ := d
  have ai' := t.ih.prev free ai ah
  have ha := t.ih.next free (ah.symm free) (ai.symm free)
  have bh' := t.hj.prev free bh bj
  have jb := t.hj.next free (bj.symm free) (bh.symm free)
  have cj' := jr.prev free cj cr
  have rc := jr.next free (cr.symm free) (cj.symm free)
  have dr' := ri.prev free dr di
  have id' := ri.next free (di.symm free) (dr.symm free)
  have dual {V : Vertex M} (v : V.EndAt b) : V.EndAt (7 - (7 - b)) := by
    rwa [bd t.blue]
  have blue := br t.blue
  have ab := bh'.chord free ha blue l (dual t.h) a
  have bc := cj'.chord free jb blue c (dual t.j) l
  have cd := dr'.chord free rc blue d (dual t.r) c
  have ad := ai'.chord free id' blue a (dual t.i) d
  -- At a centre the finite descent can only land at its antipode.
  have opposite {P Q U V : Vertex M} (p : P.EndAt b) (u : U.EndAt (7 - b))
      (centre : CanCentre P U (7 - b))
      (only : ∀ W : Vertex M, W.EndAt b → ¬ P.Adj W → ¬ W.Adj U → W = Q)
      (qv : Q.Adj V) (same : G.arrow Q V ↔ G.arrow P U) (vp : ¬ V.Adj P) :
      V.Adj U := by
    obtain ⟨E,m⟩ := centre.mid blue
    have sm : Set.Finite {W : Vertex M | W.EndAt (7 - (7 - b))} := by
      rw [bd t.blue]
      exact t.sm
    obtain ⟨W,w,pw,wu,e⟩ := m.finiteCentre free G blue sm (dual p) u
    rw [bd t.blue] at w
    rw [only W w pw wu] at e
    exact (m.finiteCentreContact free G e qv (G.labels qv m.left same)).resolve_left vp
  have onlyH {U : Vertex M} (hu : H.Adj U) (W : Vertex M) (w : W.EndAt b)
      (hw : ¬ H.Adj W) (wu : ¬ W.Adj U) : W = R := by
    rcases t.all W w with rfl|rfl|rfl|rfl
    · exact (hw (t.ih.edge.symm free)).elim
    · exact (wu hu).elim
    · exact (hw t.hj.edge).elim
    · rfl
  have ac : C.Adj A := by
    rcases centreOnTriangle free blue (dual t.i) (dual t.h) a (ai.symm free)
        (ah.symm free) t.ih.edge with k|k
    · refine opposite t.i a k ?_ (cj.symm free) (cj'.reverse.trans ai'.reverse.symm)
        (rc.fork ri)
      intro W w iw wa
      rcases t.all W w with rfl|rfl|rfl|rfl
      · exact (wa (ai.symm free)).elim
      · exact (iw t.ih.edge).elim
      · rfl
      · exact (iw t.ir).elim
    · exact opposite t.h a k (onlyH ha.edge) rc.edge (rc.sign.trans ha.sign.symm)
        (cj'.join free t.hj)
  have db : D.Adj B := by
    rcases centreOnTriangle free blue (dual t.h) (dual t.j) l (bh.symm free)
        (bj.symm free) t.hj.edge with k|k
    · exact opposite t.h l k (onlyH (bh.symm free)) (dr.symm free)
        (dr'.reverse.trans bh'.reverse.symm) (id'.fork t.ih)
    · refine opposite t.j l k ?_ id'.edge (id'.sign.trans jb.sign.symm)
        (dr'.join free jr)
      intro W w jw wb
      rcases t.all W w with rfl|rfl|rfl|rfl
      · rfl
      · exact (jw (t.hj.edge.symm free)).elim
      · exact (wb (bj.symm free)).elim
      · exact (jw jr.edge).elim
  exact noFourClique free (ab.symm free) (ac.symm free) ad (bc.symm free)
    (db.symm free) (cd.symm free)

end RACatalog.S0N2.RA79.PageCover.Vertex
