/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FourReturns
public import Solution.Theory.RA79.StableRows

/-! # Every representation of 79₈₃ has a red half-graph -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra PageCover Deletion
variable {X : Type*} {M : code.Rep X}

namespace PageCover.Vertex
variable {J K L E : Vertex M} {b : ℕ} {G : Diagram M} {s : Prop}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- Every incoming edge to the start of a centred arc can be
centred at its source. -/
theorem CentredArc.prepend (h : CentredArc G s (7 - b) J K L)
    (blue : Blue b) (e : E.EndAt (7 - b)) (ej : Arc G s E J) :
    ∃ T, CentredArc G s b E J T := by
  have j := h.i
  rw [bd blue] at j
  have ek := ej.chord free h.arc (br blue) e h.i h.j
  have no := fun c ↦ h.mid.independentLeaves free h.interp c (br blue) e (ek.symm free)
  obtain ⟨T,m,t⟩ := ((oneCentre free blue e j ej.edge).resolve_right no).interpolate blue
  exact ⟨T,blue,e,j,ej,m,t⟩

include free in
/-- Maximize a neighbourhood among the predecessors of J. Moving
four steps backwards preserves all its contacts to the tested vertices
and adds the first vertex after the new start. -/
theorem CentredArc.impossible (h : CentredArc G s (7 - b) J K L)
    (blue : Blue b) : False := by
  classical
  let S := {E : Vertex M | E.EndAt (7 - b) ∧ Arc G s E J}
  let T := {F : Vertex M | F.EndAt b ∧ ¬ J.Adj F ∧
    ∃ H R, CentredArc G s (7 - b) F H R}
  obtain ⟨I,U,i,_⟩ := h.before free
  rw [bd blue] at i
  obtain ⟨E,⟨e,ej⟩,maximal⟩ := minimalRowOn free
    (show S.Nonempty from ⟨I,i.i,i.arc⟩) T False
  obtain ⟨R,l⟩ := h.prepend free blue e ej
  obtain ⟨D,Y,t,_⟩ := l.before free
  obtain ⟨C,V,r,_⟩ := t.before free
  rw [bd blue] at r
  obtain ⟨B,Z,q,_⟩ := r.before free
  obtain ⟨A,W,p,_⟩ := q.before free
  rw [bd blue] at p
  have aj := p.shortcut free q r t l
  have bj := (q.four free r t l).2
  have ec := r.arc.prev free ((r.chord free t).symm free) (t.arc.edge.symm free)
  have eb := ec.join free q.arc
  apply maximal A ⟨p.i,aj⟩
  constructor
  · rintro F ⟨⟨f,jf,H,N,g⟩,no⟩
    refine ⟨⟨f,jf,H,N,g⟩,iff_false_intro fun ef ↦ ?_⟩
    obtain ⟨_,v⟩ := g.prepend free blue e (ej.parallel free blue e l.j f ef jf)
    exact no.mp (p.shortcut free q r t v).edge
  intro sub
  have m : B ∈ rowOn T False E :=
    ⟨⟨p.j,fun z ↦ bj (z.symm free),_,_,q⟩,iff_false_intro eb⟩
  exact (sub m).2.mp p.arc.edge

include free in
theorem noCentredArc (h : CentredArc G s b J K L) : False :=
  CentredArc.impossible free (b := 7 - b) (by rwa [bd h.blue]) (br h.blue)

include free in
theorem noSampledCentre (blue : Blue b) (i : J.EndAt (7 - b)) (j : K.EndAt b)
    (c : CanCentre J K b) : False := by
  obtain ⟨G⟩ := diagram free J
  obtain ⟨A,m,t⟩ := c.interpolate blue
  exact noCentredArc free (show CentredArc G (G.arrow J K) b J K A from
    ⟨blue,i,j,⟨m.left,Iff.rfl⟩,m,t⟩)

end PageCover.Vertex

/-- The unsigned red graph of every nonempty representation contains
a half-graph between blue chains. -/
theorem forcedHalfGraph [Nonempty X] (M : code.Rep X) :
    ∃ x y c e, HalfGraph M x y c e := by
  by_contra! free
  obtain ⟨A,B,a,l,ab⟩ := Vertex.mixedEdge free
  rcases Vertex.oneCentre free (.inl rfl : Blue 3) a l ab with h|h
  · exact Vertex.noSampledCentre free (.inl rfl) a l h
  exact Vertex.noSampledCentre free (.inr rfl) l a h

theorem catalogHalfGraph {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    ∃ x y c e, HalfGraph (sound.repOfNetwork sat) x y c e := by
  let : Nonempty X := ⟨root⟩
  exact forcedHalfGraph _

end RACatalog.S0N2.RA79
