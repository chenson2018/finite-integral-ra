/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ColourTargets

/-! # Period four or six for directed mixed walks on colours -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I K P R : Vertex M} {b : ℕ}
  {G : Diagram M} {s : Prop} {f g : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (links : LinkedEnds M)

/-- A directed walk from I back to its own end in two mixed steps. -/
structure MixedPath₂ (G : Diagram M) (s : Prop) (b : ℕ) (I K : Vertex M) : Prop where
  start : I.EndAt b
  stop : K.EndAt b
  via : ∃ J : Vertex M, J.EndAt (7 - b) ∧ Arc G s I J ∧ Arc G s J K

include free links in
theorem mixedPath₂At (G : Diagram M) (s : Prop) (blue : Blue b) (i : I.EndAt b) :
    ∃ K, MixedPath₂ G s b I K := by
  have i' : I.EndAt (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨⟨J,j,ij⟩,_⟩ := links.arcs free G s (br blue) i'
  obtain ⟨⟨K,k,jk⟩,_⟩ := links.arcs free G s blue j
  exact ⟨K,i,k,J,j,ij,jk⟩

include free in
theorem MixedPath₂.different (t : MixedPath₂ G s b I K) (blue : Blue b)
    (c : EndColours M b f) : f I ≠ f K := by
  obtain ⟨_,j,ij,jk⟩ := t.via
  exact c.2.1 _ _ t.start t.stop (ij.chord free jk blue t.start j t.stop)

include free links in
theorem MixedPath₂.eqIff (t : MixedPath₂ G s b I K) (u : MixedPath₂ G s b P R) (blue : Blue b)
    (c : EndColours M b f) (d : EndColours M (7 - b) g) : f I = f P ↔ f K = f R := by
  obtain ⟨_,j,ij,jk⟩ := t.via
  obtain ⟨_,q,pq,qr⟩ := u.via
  exact (d.targetIff free links c blue j t.start q u.start (ij.flip (ij.edge.symm free))
    (pq.flip (pq.edge.symm free))).symm.trans
    (d.targetIff free links c blue j t.stop q u.stop jk qr)

include free links in
/-- Every directed alternating walk returns to its initial colour after
exactly four mixed edges in the triangle-free case, and six otherwise. -/
theorem MixedPath₂.period (t : MixedPath₂ G s b I K) (u : MixedPath₂ G s b K P)
    (v : MixedPath₂ G s b P R)
    (blue : Blue b) (c : EndColours M b f) (d : EndColours M (7 - b) g) :
    (¬ TriangleAt M b ∧ f I ≠ f K ∧ f P = f I ∧ f R = f K) ∨
    (TriangleAt M b ∧ f I ≠ f K ∧ f K ≠ f P ∧ f P ≠ f I ∧ f R = f I) := by
  have ik := t.different free blue c
  have kp := u.different free blue c
  have pr := v.different free blue c
  have e := v.eqIff free links t blue c d
  by_cases tri : TriangleAt M b
  · have other : ∃ W : Vertex M, W.EndAt b ∧ f W ≠ f I ∧ f W ≠ f K := by
      obtain ⟨A,B,C,a,l,h,ab,bc,ca⟩ := tri
      have x := c.2.1 _ _ a l ab
      have y := c.2.1 _ _ l h bc
      have z := c.2.1 _ _ h a ca
      by_contra! none
      have p := none A a
      have q := none B l
      have r := none C h
      omega
    obtain ⟨W,w,wi,wk⟩ := other
    obtain ⟨Z,z⟩ := mixedPath₂At free links G s blue w
    have wz := z.different free blue c
    have zk := mt (z.eqIff free links t blue c d).mpr wi
    have zp := mt (z.eqIff free links u blue c d).mpr wk
    exact .inr ⟨tri,ik,kp,by omega,by omega⟩
  have i := c.2.2.2 tri I t.start
  have k := c.2.2.2 tri K t.stop
  have p := c.2.2.2 tri P u.stop
  exact .inl ⟨tri,ik,by omega,e.mp (by omega)⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
