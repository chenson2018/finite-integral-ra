/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ColourAlignment

/-! # The target colour depends only on source colour and direction -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I J K P Q R U V : Vertex M} {b : ℕ}
  {G : Diagram M} {s : Prop} {f g : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (links : LinkedEnds M)

include free in
theorem EndColours.eqOfMiss (c : EndColours M b g)
    (i : I.EndAt b) (j : J.EndAt b) (a : I.Active (7 - b) ∨ J.Active (7 - b))
    (n : ¬ I.Adj J) : g I = g J := by
  by_contra h
  rcases a with ai|aj
  · exact n (c.2.2.1 _ _ i j ai h)
  exact n (c.2.2.1 _ _ j i aj (Ne.symm h) |>.symm free)

include free links in
private theorem activeTest (c : EndColours M b g) (blue : Blue b)
    (i : I.EndAt (7 - b)) (j : J.EndAt b) (q : Q.EndAt b) (e : g J ≠ g Q) :
    ∃ U : Vertex M, U.EndAt b ∧ U.Active (7 - b) ∧ (g U = g J ∨ g U = g Q) := by
  by_cases t : TriangleAt M b
  · obtain ⟨A,B,_,a,l,_,aa,al,ab,_⟩ :=
      TriangleAt.transfer free links blue ((sameTriangleStatus free links blue).mp t)
    by_cases h : g A = g J ∨ g A = g Q
    · exact ⟨A,a,aa,h⟩
    have n := c.2.1 _ _ a l ab
    refine ⟨B,l,al,?_⟩
    omega
  obtain ⟨G⟩ := diagram free I
  obtain ⟨A,B,a,l,_,_,h⟩ := activePair free links G blue i
  have x := c.2.2.2 t J j
  have y := c.2.2.2 t Q q
  rcases h with aa|al
  · have z := c.2.2.2 t A a
    exact ⟨A,a,aa,by omega⟩
  have z := c.2.2.2 t B l
  exact ⟨B,l,al,by omega⟩

include free in
private theorem sameAcross (blue : Blue b) (c : EndColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (j : J.EndAt b) (p : P.EndAt (7 - b)) (q : Q.EndAt b)
    (ij : Arc G s I J) (pq : Arc G s P Q) (e : f I = f P)
    (a : I.Active b ∨ P.Active b) (t : J.Active (7 - b) ∨ Q.Active (7 - b)) :
    g J = g Q := by
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have q' : Q.EndAt (7 - (7 - b)) := by rwa [bd blue]
  exact d.eqOfMiss free j q t (fun jq ↦ c.2.1 _ _ i p (targetEdge free (br blue)
    j' q' i p jq (ij.flip (ij.edge.symm free)) (pq.flip (pq.edge.symm free))
    (by rwa [bd blue])) e)

include free links in
/-- An active representative of the colour of J can be reached by going
back two steps from that representative. The first colour is preserved. -/
private theorem replaceTarget (blue : Blue b)
    (c : EndColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (j : J.EndAt b) (p : P.EndAt (7 - b)) (q : Q.EndAt b)
    (u : U.EndAt b) (ij : Arc G s I J) (pq : Arc G s P Q) (e : f I = f P)
    (ai : I.Active b) (nj : ¬ J.Active (7 - b)) (au : U.Active (7 - b)) (ej : g U = g J) :
    g J = g Q := by
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have u' : U.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have d' : EndColours M (7 - (7 - b)) g := by rwa [bd blue]
  obtain ⟨_,K,k,ki⟩ := links.arcs free G s blue i
  obtain ⟨_,R,r,rp⟩ := links.arcs free G s blue p
  obtain ⟨_,V,v,vu⟩ := links.arcs free G s (br blue) u'
  obtain ⟨_,W,w,wv⟩ := links.arcs free G s blue v
  have ak := chordActive free blue j i k (ij.flip (ij.edge.symm free))
    (ki.flip (ki.edge.symm free)) nj
  have iv := sameAcross free (br blue) d' c j' i u' v (ij.flip (ij.edge.symm free))
    (vu.flip (vu.edge.symm free)) ej.symm (.inr au)
    (by rw [bd blue]; exact .inl ai)
  have kw := sameAcross free blue c d i k v w (ki.flip (ki.edge.symm free))
    (wv.flip (wv.edge.symm free)) iv (.inl ai) (.inl ak)
  have kr := sameAcross free blue c d i k p r (ki.flip (ki.edge.symm free))
    (rp.flip (rp.edge.symm free)) e (.inl ai) (.inl ak)
  exact ej.symm.trans (d.eqOfMiss free u q (.inl au)
    (d.twoSteps free blue w v u r p q wv vu rp pq (kw.symm.trans kr)))

include free in
private theorem sourceActive (blue : Blue b) (i : I.EndAt (7 - b)) (j : J.EndAt b)
    (ij : I.Adj J) (nj : ¬ J.Active (7 - b)) : I.Active b := by
  rcases oneMid free blue i j ij with ⟨_,m⟩|⟨_,m⟩
  · exact ⟨_,_,j,m⟩
  exact (nj ⟨_,_,i,m⟩).elim

include free links in
/-- Two mixed arrows in the same direction from the same colour
always reach the same colour. -/
theorem EndColours.sameTarget (c : EndColours M (7 - b) f) (d : EndColours M b g)
    (blue : Blue b) (i : I.EndAt (7 - b)) (j : J.EndAt b) (p : P.EndAt (7 - b))
    (q : Q.EndAt b) (ij : Arc G s I J) (pq : Arc G s P Q) (e : f I = f P) :
    g J = g Q := by
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have q' : Q.EndAt (7 - (7 - b)) := by rwa [bd blue]
  by_cases a : I.Active b ∨ P.Active b
  · by_cases t : J.Active (7 - b) ∨ Q.Active (7 - b)
    · exact sameAcross free blue c d i j p q ij pq e a t
    obtain ⟨nj,nq⟩ := not_or.mp t
    by_contra ne
    obtain ⟨U,u,au,x|x⟩ := activeTest free links d blue i j q ne
    · exact ne (replaceTarget free links blue c d i j p q u ij pq e
        (sourceActive free blue i j ij.edge nj) nj au x)
    exact ne (replaceTarget free links blue c d p q i j u pq ij e.symm
      (sourceActive free blue p q pq.edge nq) nq au x).symm
  obtain ⟨ni,_⟩ := not_or.mp a
  obtain ⟨⟨K,k,jk⟩,_⟩ := links.arcs free G s (br blue) j'
  obtain ⟨⟨R,r,qr⟩,_⟩ := links.arcs free G s (br blue) q'
  have aj := sourceActive free (br blue) j' i (ij.edge.symm free) (by rwa [bd blue])
  have ak := chordActive free (br blue) i j' k ij jk (by rwa [bd blue])
  rw [bd blue] at ak
  have kr := c.eqOfMiss free k r (by rw [bd blue]; exact .inl ak)
    (c.twoSteps free (br blue) i j' k p q' r ij jk pq qr e)
  exact sameAcross free blue c d k j r q (jk.flip (jk.edge.symm free))
    (qr.flip (qr.edge.symm free)) kr (.inl ak) (.inl aj)

include free links in
/-- In either direction, mixed arrows induce a bijection of the colours in use. -/
theorem EndColours.targetIff (c : EndColours M (7 - b) f) (d : EndColours M b g)
    (blue : Blue b) (i : I.EndAt (7 - b)) (j : J.EndAt b) (p : P.EndAt (7 - b))
    (q : Q.EndAt b) (ij : Arc G s I J) (pq : Arc G s P Q) :
    f I = f P ↔ g J = g Q := by
  refine ⟨c.sameTarget free links d blue i j p q ij pq,?_⟩
  have d' : EndColours M (7 - (7 - b)) g := by rwa [bd blue]
  exact d'.sameTarget free links c (br blue) (by rwa [bd blue] : J.EndAt (7 - (7 - b))) i
    (by rwa [bd blue] : Q.EndAt (7 - (7 - b))) p
    (ij.flip (ij.edge.symm free)) (pq.flip (pq.edge.symm free))

include free links in
/-- All mixed edges between a fixed pair of colours point the same way. -/
theorem Diagram.colourAlignment (G : Diagram M) (blue : Blue b)
    (c : EndColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (j : J.EndAt b) (q : Q.EndAt (7 - b)) (h : H.EndAt b)
    (ij : I.Adj J) (qh : Q.Adj H) (qi : f Q = f I) (hj : g H = g J) :
    G.arrow I J ↔ G.arrow Q H := by
  by_contra bad
  let s := G.arrow I J
  have ij' : Arc G s I J := ⟨ij,Iff.rfl⟩
  have hq : Arc G s H Q := by
    have e := G.reverse qh
    refine ⟨qh.symm free,?_⟩
    unfold s
    clear * - bad e
    tauto
  obtain ⟨⟨P,p,qp⟩,_⟩ := links.arcs free G s blue q
  have eq := c.sameTarget free links d blue q p i j qp ij' qi
  exact d.2.1 _ _ h p (hq.chord free qp blue h q p) (hj.trans eq.symm)

end RACatalog.S0N2.RA79.PageCover.Vertex
