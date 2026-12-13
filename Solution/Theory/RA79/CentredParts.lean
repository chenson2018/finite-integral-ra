/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointChord

/-! # Non-neighbours of an available centre at its own end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D I J P K U V T H : Vertex M} {b : ℕ}
  {G : Diagram M} {s : Prop}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (sm : Set.Finite {W : Vertex M | W.EndAt b})
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

/-- Read the arrows in either orientation throughout a diagram. -/
structure Arc (G : Diagram M) (s : Prop) (A B : Vertex M) : Prop where
  edge : A.Adj B
  sign : G.arrow A B ↔ s

namespace Arc
theorem reverse (p : Arc G s A B) : G.arrow B A ↔ ¬ s := by
  have h := G.reverse p.edge
  have e := p.sign
  clear * - h e
  tauto

theorem fork (p : Arc G s A B) (q : Arc G s A C) : ¬ B.Adj C := by
  intro bc
  have h := G.cycSign p.edge q.edge bc
  have e := p.sign.trans q.sign.symm
  clear * - h e
  tauto

include free in
theorem join (p : Arc G s B A) (q : Arc G s C A) : ¬ B.Adj C := by
  intro bc
  have h := G.cycSign (p.edge.symm free) (q.edge.symm free) bc
  have e := p.reverse.trans q.reverse.symm
  clear * - h e
  tauto

include free in
theorem next (p : Arc G s A B) (bc : B.Adj C) (ac : A.Adj C) : Arc G s B C := by
  have h := G.cycSign bc (p.edge.symm free) (ac.symm free)
  have e := p.reverse
  refine ⟨bc,?_⟩
  clear * - h e
  tauto

include free in
theorem prev (p : Arc G s A B) (ca : C.Adj A) (cb : C.Adj B) : Arc G s C A := by
  have h := G.cycSign (ca.symm free) p.edge cb
  have e := G.reverse ca
  have z := p.sign
  refine ⟨ca,?_⟩
  clear * - h e z
  tauto

include free in
theorem chord (p : Arc G s A B) (q : Arc G s B C) (blue : Blue b)
    (a : A.EndAt b) (l : B.EndAt (7 - b)) (c : C.EndAt b) : A.Adj C := by
  apply (G.fullLink free blue l a c (p.edge.symm free) q.edge).mpr
  have h := p.reverse
  have e := q.sign
  clear * - h e
  tauto

include free in
theorem parallel (p : Arc G s A B) (blue : Blue b) (a : A.EndAt (7 - b))
    (l : B.EndAt b) (c : C.EndAt b) (ac : A.Adj C) (bc : ¬ B.Adj C) : Arc G s A C := by
  have h := G.fullLink free blue a l c p.edge ac
  have e := p.sign
  refine ⟨ac,?_⟩
  clear * - h e bc
  tauto

end Arc

include free sm in
theorem arcsAtFinite (G : Diagram M) (s : Prop) (blue : Blue b) (a : A.EndAt (7 - b)) :
    (∃ B, B.EndAt b ∧ Arc G s A B) ∧ (∃ C, C.EndAt b ∧ Arc G s C A) := by
  obtain ⟨B,l,ab,u⟩ := G.signsAtFiniteEnd free blue sm a (.inl rfl)
  obtain ⟨C,c,ac,v⟩ := G.signsAtFiniteEnd free blue sm a (.inr rfl)
  have h : G.arrow A B := u
  have k : ¬ G.arrow A C := by unfold Diagram.arrow; omega
  have i := G.reverse ab
  have j := G.reverse ac
  by_cases t : s
  · exact ⟨⟨B,l,ab,iff_of_true h t⟩,⟨C,c,ac.symm free,iff_of_true (by tauto) t⟩⟩
  exact ⟨⟨C,c,ac,iff_of_false k t⟩,⟨B,l,ab.symm free,iff_of_false (i.mp h) t⟩⟩

/-- I lies on a triangle with two vertices at the indicated end. -/
def HasLink (I : Vertex M) (b : ℕ) :=
  ∃ P Q : Vertex M, P.EndAt b ∧ Q.EndAt b ∧ I.Adj P ∧ I.Adj Q ∧ P.Adj Q

/-- The two mixed signs occur everywhere. This does not specify the
cardinality of either end. -/
def LinkedEnds (M : code.Rep X) :=
  ∀ b, Blue b → ∀ I : Vertex M, I.EndAt (7 - b) → I.HasLink b

include free in
theorem HasLink.arcs (m : I.HasLink b) (G : Diagram M) (s : Prop) :
    (∃ P, P.EndAt b ∧ Arc G s I P) ∧ (∃ Q, Q.EndAt b ∧ Arc G s Q I) := by
  obtain ⟨P,Q,p,q,ip,iq,pq⟩ := m
  have h := G.cycSign ip iq pq
  by_cases e : G.arrow I P ↔ s
  · refine ⟨⟨P,p,ip,e⟩,Q,q,iq.symm free,?_⟩
    exact (G.reverse (iq.symm free)).trans (h.symm.trans e)
  have r := G.reverse (ip.symm free)
  refine ⟨⟨Q,q,iq,?_⟩,P,p,ip.symm free,?_⟩ <;> clear * - h e r <;> tauto

include free in
theorem Mid.hasLink (a : Mid I P A b) (blue : Blue b) (i : I.EndAt (7 - b))
    (p : P.EndAt b) : I.HasLink b := by
  obtain ⟨Q,q,iq,pq⟩ := a.openTriangle free blue i
  exact ⟨P,Q,p,q,a.left,iq,pq⟩

include free sm in
theorem linkAtFinite (blue : Blue b) (i : I.EndAt (7 - b)) : I.HasLink b := by
  obtain ⟨G⟩ := diagram free I
  obtain ⟨⟨P,p,ip⟩,Q,q,qi⟩ := arcsAtFinite free sm G True blue i
  exact ⟨Q,P,q,p,qi.edge.symm free,ip.edge,qi.chord free ip blue q i p⟩

include free finite in
theorem linkedOfFinite : LinkedEnds M :=
  fun _ blue _ i ↦ linkAtFinite free (finite _ blue) blue i

include free in
theorem LinkedEnds.arcs (links : LinkedEnds M) (G : Diagram M) (s : Prop)
    (blue : Blue b) (i : I.EndAt (7 - b)) :
    (∃ P, P.EndAt b ∧ Arc G s I P) ∧ (∃ Q, Q.EndAt b ∧ Arc G s Q I) :=
  (links _ blue I i).arcs free G s

include free in
private theorem afterMiddle (a : Mid I P A b) (n : Mid J I D (7 - b))
    (pj : P.Adj J) : D.Adj A :=
  a.covers free (n.disjoint free n).1 (fun z ↦ n.misses free pj (a.left.symm free) (z.symm free))

include free in
/-- Suppose U → V misses I and I → P has centre I. Every K → U
from the other end misses I and sees P. -/
private theorem incomingMiss (blue : Blue b) (i : I.EndAt (7 - b)) (p : P.EndAt b)
    (u : U.EndAt (7 - b)) (v : V.EndAt (7 - b)) (k : K.EndAt b)
    (ui : ¬ U.Adj I) (vi : ¬ V.Adj I) (uv : Arc G s U V) (ip : Arc G s I P)
    (a : Mid I P A b) (ku : Arc G s K U) : ¬ K.Adj I ∧ K.Adj P ∧ ¬ K.Adj A := by
  have ua := a.sameEnd free blue u ui
  have va := a.sameEnd free blue v vi
  have au := uv.prev free (ua.symm free) (va.symm free)
  have ka := ku.join free au
  suffices ki : ¬ K.Adj I from
    ⟨ki,by_contra fun kp ↦ ka (a.covers free ki kp),ka⟩
  intro ki
  have k' : K.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have x := ku.parallel free (br blue) k' u i ki ui
  have kp := x.chord free ip blue k i p
  have kv : ¬ K.Adj V := by
    intro h
    exact uv.join free (x.parallel free (br blue) k' i v h (fun z ↦ vi (z.symm free)))
      (ku.edge.symm free)
  rcases oneMid free blue i k (ki.symm free) with ⟨C,c⟩|⟨C,c⟩
  · obtain ⟨H,uh,kh,_⟩ := mixedTriangle free blue u k (ku.edge.symm free)
    have t := G.transfer c (ku.edge.symm free) (c.sameEnd free blue u ui)
      (c.sameEnd free blue v vi) uv.edge uh (kh.symm free)
    have h := ku.reverse
    have z := uv.sign
    clear * - h z t
    tauto
  have ca := afterMiddle free a c (kp.symm free)
  have ⟨vc,g⟩ := G.nextSign free (br blue) v c
    (by rwa [bd blue] : Mid I P A (7 - (7 - b))) (kp.symm free) (fun z ↦ kv (z.symm free)) vi
  have vc' : Arc G s V C := ⟨vc,g.trans x.sign⟩
  exact vc'.fork (uv.next free va ua) ca

include free in
private theorem absentFork (uv : Arc G s U V) (ip : Arc G s I P) (ji : Arc G s J I)
    (pj : Arc G s P J) (jv : Arc G s J V) (a : Mid I P A b)
    (ua : U.Adj A) (va : V.Adj A) (ku : Arc G s K U) (tk : Arc G s T K) (ut : U.Adj T)
    (ka : ¬ K.Adj A) (it : I.Adj T) (tv : ¬ T.Adj V) (kv : ¬ K.Adj V)
    (tj : ¬ T.Adj J) (kj : ¬ K.Adj J)
    (e : (∃ E, Mid T K E b) ∨ (∃ E, Mid K T E (7 - b))) : False := by
  have vA := uv.next free va ua
  have step {E : Vertex M} (ve : V.Adj E) (je : J.Adj E)
      (cov : ¬ A.Adj T → ¬ A.Adj K → A.Adj E) :
      I.Adj E ∧ T.Adj A ∧ Arc G s I T := by
    have ev := jv.next free ve je
    have ej := jv.prev free (je.symm free) (ve.symm free)
    have ae := vA.fork ev
    have ep := ej.join free pj
    have ta : T.Adj A := by
      by_contra h
      exact ae (cov (fun r ↦ h (r.symm free)) (fun r ↦ ka (r.symm free)))
    have ie : I.Adj E := by
      by_contra h
      exact ae ((a.covers free (fun r ↦ h (r.symm free)) ep).symm free)
    have sign := G.transfer a ip.edge a.right ta it (ji.edge.symm free) (pj.edge.symm free)
    exact ⟨ie,ta,it,sign.symm.trans ip.sign⟩
  have vt : ¬ V.Adj T := fun r ↦ tv (r.symm free)
  have vk : ¬ V.Adj K := fun r ↦ kv (r.symm free)
  have jt : ¬ J.Adj T := fun r ↦ tj (r.symm free)
  have jk : ¬ J.Adj K := fun r ↦ kj (r.symm free)
  rcases e with ⟨E,m⟩|⟨E,m⟩
  · obtain ⟨ie,_,h⟩ := step (m.covers free vt vk) (m.covers free jt jk) (m.covers free)
    have t := G.transfer m tk.edge m.right ie (it.symm free) (ut.symm free) (ku.edge.symm free)
    have w := h.reverse
    have z := tk.sign
    clear * - w z t
    tauto
  have je := m.covers free jk jt
  obtain ⟨ie,ta,h⟩ := step (m.covers free vk vt) je (fun x y ↦ m.covers free y x)
  have t := G.transfer m it ie je (ji.edge.symm free) a.right (ta.symm free)
  have w := ji.reverse
  have z := h.sign
  clear * - w z t
  tauto

include free in
/-- If K only has outgoing mixed arrows, take an incoming simultaneous
arrow. The middle of this missed pair completes two incompatible triangles. -/
private theorem missed (blue : Blue b) (i : I.EndAt (7 - b))
    (u : U.EndAt (7 - b)) (v : V.EndAt (7 - b)) (j : J.EndAt b) (k : K.EndAt b)
    (h : H.EndAt b) (ui : ¬ U.Adj I) (uv : Arc G s U V)
    (ji : Arc G s J I) (jv : Arc G s J V) (ku : Arc G s K U) (uh : Arc G s U H)
    (kj : ¬ K.Adj J) (kv : ¬ K.Adj V)
    (none : ¬ ∃ T, T.EndAt (7 - b) ∧ Arc G s T K) : False := by
  have k' : K.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have uk := ku.edge.symm free
  have r := (G.red _ _).mp uk
  obtain ⟨T,t,p⟩ := k'.jointEdge (br blue) r
  have kt : ¬ K.Adj T := by
    intro e
    have z := p.sign free (br blue) k' t r e G
    exact none ⟨T,t,e.symm free,(G.reverse (e.symm free)).trans
      ((not_congr ((show G.arrow K T ↔ G.arrow U K by unfold Diagram.arrow; rw [z]).trans
        ku.reverse)).trans not_not)⟩
  obtain ⟨Z,m⟩ := p.bridge free (br blue) r kt
  obtain ⟨tu,w⟩ := m.chord free (br blue) k' u uk G rfl
  have ut {W : Vertex M} (uw : U.Adj W) (tw : T.Adj W) : Arc G s U T := by
    have z := w.fixed (rr r) ((G.red _ _).mp (show T.Adj W from tw))
      (G.forceEdge free tu (uw.symm free) tw)
    have q := G.cycSign tu tw uw
    have l := ku.reverse
    have e := G.reverse tu
    have g := (G.red _ _).mp tw
    refine ⟨tu.symm free,?_⟩
    clear * - z q l e r g
    unfold Diagram.arrow at *
    unfold Red at r g
    have rel : G.label T W = 1 ↔ ¬ G.label U K = 1 := by omega
    tauto
  have tv : ¬ T.Adj V := fun z ↦ (ut uv.edge z).fork uv z
  have tj : ¬ T.Adj J := by
    intro z
    have e := jv.parallel free (br blue) (by rwa [bd blue] : J.EndAt (7 - (7 - b)))
      v t (z.symm free) (fun q ↦ tv (q.symm free))
    have f := m.flip free (br blue) r
    rw [bd blue] at f
    have sign : G.label J T = 3 - G.label U K := by
      have x := G.labels e.edge ku.edge (e.sign.trans ku.sign.symm)
      have y := ku.reverse
      have q := ku.sign
      have a := (G.red _ _).mp ku.edge
      unfold Diagram.arrow at y q
      unfold Red at r a
      have rel := q.trans (not_not.symm.trans (not_congr y.symm))
      clear * - rel a r x
      omega
    exact kj (f.chord free blue t j e.edge G sign).1
  have jz := m.covers free (fun x ↦ kj (x.symm free)) (fun x ↦ tj (x.symm free))
  have vz := m.covers free (fun x ↦ kv (x.symm free)) (fun x ↦ tv (x.symm free))
  have zj := jv.prev free (jz.symm free) (vz.symm free)
  obtain ⟨E,c⟩ := (oneMid free blue u k uk).resolve_right (by
    rintro ⟨D,d⟩
    obtain ⟨W,l,kw,uw⟩ := d.openTriangle free (br blue) k'
    exact none ⟨W,l,ku.prev free (kw.symm free) (uw.symm free)⟩)
  have ie := c.sameEnd free blue i (fun x ↦ ui (x.symm free))
  have je := c.covers free (jv.join free uv) (fun x ↦ kj (x.symm free))
  have ej := ji.prev free (je.symm free) (ie.symm free)
  have te : ¬ T.Adj E := by
    intro e
    have z := G.transfer c uk c.right e (tu.symm free) uh.edge
      ((ku.chord free uh blue k u h).symm free)
    have y := (ut c.right e).sign
    have q := ku.reverse
    clear * - z y q
    tauto
  exact ej.join free zj (m.covers free (c.disjoint free c).1 (fun x ↦ te (x.symm free)))

include free in
private theorem noConsecutive (lu : U.HasLink b) (blue : Blue b) (i : I.EndAt (7 - b))
    (u : U.EndAt (7 - b)) (v : V.EndAt (7 - b)) (p : P.EndAt b) (j : J.EndAt b)
    (ui : ¬ U.Adj I) (vi : ¬ V.Adj I) (uv : Arc G s U V) (ip : Arc G s I P)
    (ji : Arc G s J I) (a : Mid I P A b) (n : Mid J I D (7 - b)) : False := by
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have jp := ji.chord free ip blue j i p
  have pj := ji.prev free (jp.symm free) (ip.edge.symm free)
  have da := afterMiddle free a n pj.edge
  have ua := a.sameEnd free blue u ui
  have va := a.sameEnd free blue v vi
  have ju : ¬ J.Adj U := by
    intro h
    have e := ji.parallel free (br blue) j' i u h (fun z ↦ ui (z.symm free))
    exact (incomingMiss free blue i p u v j ui vi uv ip a e).1 ji.edge
  have ud := n.covers free (fun z ↦ ju (z.symm free)) ui
  have ud' := (uv.prev free (ua.symm free) (va.symm free)).next free ud (da.symm free)
  have vd := uv.fork ud'
  have jv : J.Adj V := by
    by_contra h
    exact vd (n.covers free (fun r ↦ h (r.symm free)) vi)
  have jv' := ji.parallel free (br blue) j' i v jv (fun z ↦ vi (z.symm free))
  obtain ⟨⟨H,h,uh⟩,K,k,ku⟩ := lu.arcs free G s
  obtain ⟨_,kp,ka⟩ := incomingMiss free blue i p u v k ui vi uv ip a ku
  have kj : ¬ K.Adj J := by
    intro z
    have jk := pj.next free (z.symm free) (kp.symm free)
    have hk := ku.chord free uh blue k u h
    have hj := (ku.prev free (hk.symm free) (uh.edge.symm free)).join free jk
    have hd := n.sameEnd free (br blue) (by rwa [bd blue] : H.EndAt (7 - (7 - b))) hj
    exact uh.fork ud' hd
  have kv : ¬ K.Adj V := by
    intro z
    have vk := uv.next free (z.symm free) (ku.edge.symm free)
    exact kj ((jv'.chord free vk blue j v k).symm free)
  have k' : K.EndAt (7 - (7 - b)) := by rwa [bd blue]
  by_cases existsT : ∃ T, T.EndAt (7 - b) ∧ Arc G s T K
  · obtain ⟨T,t,tk⟩ := existsT
    have tu := tk.chord free ku (br blue) t k' u
    have ut := tk.prev free (tu.symm free) (ku.edge.symm free)
    have tv := ut.fork uv
    have td := ut.fork ud'
    have tj : ¬ T.Adj J := by
      intro z
      have tj := tk.parallel free blue t k j z kj
      exact tv (tj.chord free jv' (br blue) t j' v)
    have ti : T.Adj I := by_contra fun h ↦ td (n.covers free tj h)
    exact absentFork free uv ip ji pj jv' a ua va ku tk ut.edge ka (ti.symm free) tv kv tj kj
      (oneMid free blue t k tk.edge)
  exact missed free blue i u v j k h ui uv ji jv' ku uh kj kv existsT

include free in
private theorem align (lu : U.HasLink b) (lv : V.HasLink b) (blue : Blue b) (i : I.EndAt (7 - b))
    (u : U.EndAt (7 - b)) (v : V.EndAt (7 - b)) (p : P.EndAt b) (j : J.EndAt b)
    (ui : ¬ U.Adj I) (vi : ¬ V.Adj I) (uv : U.Adj V) (ip : Arc G s I P)
    (ji : Arc G s J I) (a : Mid I P A b) (n : Mid J I D (7 - b)) : False := by
  by_cases eq : G.arrow U V ↔ s
  · exact noConsecutive free lu blue i u v p j ui vi ⟨uv,eq⟩ ip ji a n
  have opp : G.arrow V U ↔ s := by
    have e := G.reverse uv
    clear * - e eq
    tauto
  exact noConsecutive free lv blue i v u p j vi ui ⟨uv.symm free,opp⟩ ip ji a n

include free in
/-- If I is the centre on even one mixed edge, the non-neighbours
of I lying on triangles with two opposite vertices are independent. -/
theorem Mid.independentAtLinks (a : Mid I P A b) (lu : U.HasLink b) (lv : V.HasLink b)
    (blue : Blue b)
    (i : I.EndAt (7 - b)) (p : P.EndAt b) (u : U.EndAt (7 - b)) (v : V.EndAt (7 - b))
    (ui : ¬ U.Adj I) (vi : ¬ V.Adj I) : ¬ U.Adj V := by
  intro uv
  obtain ⟨G⟩ := diagram free I
  have ip : Arc G (G.arrow I P) I P := ⟨a.left,Iff.rfl⟩
  obtain ⟨J,j,ji⟩ := ((a.hasLink free blue i p).arcs free G (G.arrow I P)).2
  have jp := ji.chord free ip blue j i p
  have no : ∀ T, ¬ Mid J I T (7 - b) := fun _ ↦
    align free lu lv blue i u v p j ui vi uv ip ji a
  obtain ⟨D,n⟩ := (oneMid free blue i j (ji.edge.symm free)).resolve_right
    (fun ⟨_,h⟩ ↦ no _ h)
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  rcases centreOnTriangle free (br blue) j' p' i ji.edge (a.left.symm free) jp with h|h
  · obtain ⟨_,r⟩ := h.mid (br blue)
    exact no _ r
  obtain ⟨_,r⟩ := h.mid (br blue)
  have ij : Arc G (¬ G.arrow I P) I J := ⟨n.left,ji.reverse⟩
  have pi : Arc G (¬ G.arrow I P) P I := ⟨r.left,ip.reverse⟩
  exact align free lu lv blue i u v j p ui vi uv ij pi n r

include free sm in
theorem Mid.independentOutside (a : Mid I P A b) (blue : Blue b)
    (i : I.EndAt (7 - b)) (p : P.EndAt b) (u : U.EndAt (7 - b)) (v : V.EndAt (7 - b))
    (ui : ¬ U.Adj I) (vi : ¬ V.Adj I) : ¬ U.Adj V :=
  a.independentAtLinks free (linkAtFinite free sm blue u) (linkAtFinite free sm blue v)
    blue i p u v ui vi

include free finite in
theorem arcsAt (G : Diagram M) (s : Prop) (blue : Blue b) (a : A.EndAt (7 - b)) :
    (∃ B, B.EndAt b ∧ Arc G s A B) ∧ (∃ C, C.EndAt b ∧ Arc G s C A) :=
  arcsAtFinite free (finite _ blue) G s blue a

end RACatalog.S0N2.RA79.PageCover.Vertex
