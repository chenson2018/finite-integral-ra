/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SixColumns

/-! # The directed six-cycle of colours is impossible -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I U V : Vertex M} {b : ℕ}
  {G : Diagram M} {k : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free finite in
/-- The incoming and outgoing arcs reach the two other colours. -/
private theorem EndNumbering.hit (n : EndNumbering G k) (blue : Blue b)
    (i : I.EndAt (7 - b)) {a : Fin 3} (ne : a ≠ k I) :
    ∃ J : Vertex M, J.EndAt b ∧ k J = a ∧ I.Adj J := by
  obtain ⟨⟨J,j,ij⟩,P,p,pi⟩ := arcsAt free finite G True blue i
  have u := n.advance _ _ (i.either (br blue)) (j.either blue) ij
  have v := n.advance _ _ (p.either blue) (i.either (br blue)) pi
  have cases : ∀ x y z : Fin 3, x ≠ y → y = z + 1 → y + 1 = x ∨ z = x := by decide
  rcases cases _ _ _ ne v with h|h
  · exact ⟨J,j,u.trans h,ij.edge⟩
  exact ⟨P,p,h,pi.edge.symm free⟩

include free finite in
private theorem EndNumbering.hitMinimal (n : EndNumbering G k) (blue : Blue b)
    (i : I.EndAt (7 - b)) (ne : k V ≠ k I) :
    ∃ J : Vertex M, J.EndAt b ∧ k J = k V ∧ I.Adj J ∧ InMinimal b k k J I := by
  obtain ⟨Q,q,e,sub,minQ⟩ := leastRowBelow free k k V i
  obtain ⟨J,j,eq,qj⟩ := n.hit free finite blue q (show k V ≠ k Q by rwa [e])
  exact ⟨J,j,eq,(sub (show J ∈ colourRow b k V Q from ⟨j,eq,qj⟩)).2.2,
    Q,q,e,qj.symm free,minQ.change eq⟩

include free finite in
/-- Start with a minimal column of the third colour. A contact in
a minimal row then works against every minimal column of V's colour. -/
private theorem EndNumbering.forceAt (n : EndNumbering G k) (blue : Blue b)
    (u : U.EndAt (7 - b)) (ne : k V ≠ k U) :
    ∃ J : Vertex M, J.EndAt b ∧ k J = k V ∧ InMinimal b k k J U ∧
      ∀ I : Vertex M, I.EndAt (7 - b) → k I = k U → InMinimal (7 - b) k k I V →
        I.Adj J ∧ ¬ CanCentre I J b := by
  have third : ∀ x y : Fin 3, ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by decide
  obtain ⟨a,au,av⟩ := third (k U) (k V)
  obtain ⟨W,w,r,_⟩ := n.hit free finite blue u au
  obtain ⟨Q,q,e,_,P,p,t,qp,minP⟩ := n.hitMinimal free finite (br blue)
    (by rwa [bd blue] : W.EndAt (7 - (7 - b))) (show k U ≠ k W by rw [r]; exact au.symm)
  rw [bd blue] at p
  obtain ⟨J,j,y,qj,L,l,z,jl,minL⟩ := n.hitMinimal free finite blue q
    (show k V ≠ k Q by rwa [e])
  refine ⟨J,j,y,⟨L,l,z.trans e,jl,minL⟩,?_⟩
  rintro I i x ⟨H,h,s,ih,minH⟩
  rw [bd blue] at h
  have eq := e.trans x.symm
  exact LeastRow.forcePair free finite blue (n.colours _ (br blue)) (n.colours _ blue)
    i q h p eq (by rwa [t,r,s]) ih qp minH (minP.change eq.symm) J j (y.trans s.symm) qj

include free finite in
/-- The two ends rule out both choices of centre for the same edge. -/
theorem noFiniteEnds [Nonempty X] : False := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have blue : Blue 3 := .inl rfl
  obtain ⟨U,u,_⟩ := signedEnd (M := M) (br blue) x (.inl rfl)
  obtain ⟨G⟩ := diagram free U
  obtain ⟨k,n⟩ := endNumbering free finite G
  obtain ⟨⟨V,v,uv⟩,_⟩ := arcsAt free finite G True blue u
  have ne : k V ≠ k U := by
    rw [n.advance _ _ (u.either (br blue)) (v.either blue) uv]
    exact (by decide : ∀ a : Fin 3, a + 1 ≠ a) _
  obtain ⟨J,j,w,y,h⟩ := n.forceAt free finite blue u ne
  obtain ⟨I,i,z,t,r⟩ := n.forceAt free finite (br blue) v ne.symm
  obtain ⟨ij,m⟩ := h I i z t
  exact (oneCentre free blue i j ij).elim m (r J j w y).2

end RACatalog.S0N2.RA79.PageCover.Vertex
