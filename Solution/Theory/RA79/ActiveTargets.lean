/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CentredParts

/-! # Comparing the targets of parallel mixed arrows -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B D I J P Q H S U V : Vertex M} {b : ℕ}
  {G : Diagram M} {s : Prop}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (links : LinkedEnds M)

def Active (I : Vertex M) (b : ℕ) :=
  ∃ J A, J.EndAt b ∧ Mid I J A b

include free links in
theorem Active.outside (h : I.Active b) (blue : Blue b) (i : I.EndAt (7 - b))
    (u : U.EndAt (7 - b)) (v : V.EndAt (7 - b)) (ui : ¬ U.Adj I) (vi : ¬ V.Adj I) :
    ¬ U.Adj V := by
  obtain ⟨_,_,j,m⟩ := h
  exact m.independentAtLinks free (links _ blue U u) (links _ blue V v) blue i j u v ui vi

include free in
theorem Arc.parallelIn (p : Arc G s B A) (blue : Blue b) (a : A.EndAt (7 - b))
    (l : B.EndAt b) (c : V.EndAt b) (ac : A.Adj V) (bc : ¬ B.Adj V) : Arc G s V A := by
  have h := G.fullLink free blue a l c (p.edge.symm free) ac
  have e := p.reverse
  have f := G.reverse ac
  refine ⟨ac.symm free,?_⟩
  clear * - h e f bc
  tauto

include free in
private theorem successive (blue : Blue b) (h : H.EndAt b)
    (a : Mid I P A b) (t : Mid P Q B (7 - b)) (qi : Q.Adj I)
    (hi : ¬ H.Adj I) (hp : ¬ H.Adj P) (ip : Arc G s I P) :
    Arc G s H A ∧ H.Adj B ∧ A.Adj B := by
  obtain ⟨ha,e⟩ := G.nextSign free blue h a t qi hi hp
  have aq : ¬ A.Adj Q := fun r ↦ a.misses free qi (t.left.symm free) (r.symm free)
  exact ⟨⟨ha,e.trans ip.sign⟩,t.sameEnd free (br blue) (by rwa [bd blue] :
    H.EndAt (7 - (7 - b))) hp,t.covers free (a.disjoint free a).1 aq⟩

include free in
private theorem noCross (blue : Blue b) (_i : I.EndAt (7 - b)) (u : U.EndAt (7 - b))
    (p : P.EndAt b) (h : H.EndAt b) (ui : Arc G s U I) (ip : Arc G s I P)
    (uh : Arc G s U H) (ph : ¬ P.Adj H) : ¬ U.Adj P ∧ ¬ H.Adj I := by
  have hi := fun z : H.Adj I ↦ ui.fork uh (z.symm free)
  refine ⟨fun up ↦ ?_,hi⟩
  have e := uh.parallel free blue u h p up (fun z ↦ ph (z.symm free))
  exact (ui.next free ip.edge up).join free e (ui.edge.symm free)

include free in
private theorem secondTarget (blue : Blue b) (i : I.EndAt (7 - b)) (u : U.EndAt (7 - b))
    (q : Q.EndAt (7 - b)) (p : P.EndAt b) (h : H.EndAt b) (ui : Arc G s U I)
    (ip : Arc G s I P) (uh : Arc G s U H) (ph : ¬ P.Adj H) (pq : Arc G s P Q) :
    (∃ C, Mid Q P C b) ∧ (∀ T, ¬ Mid P Q T (7 - b)) := by
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have qi := (ip.chord free pq (br blue) i p' q).symm free
  have uq := ui.join free (ip.prev free qi (pq.edge.symm free))
  obtain ⟨up,hi⟩ := noCross free blue i u p h ui ip uh ph
  have no (A B) (a : Mid I P A b) (t : Mid P Q B (7 - b)) : False := by
    obtain ⟨ha,hb,ab⟩ := successive free blue h a t qi hi (fun z ↦ ph (z.symm free)) ip
    exact ha.fork (uh.next free hb (t.covers free up uq)) ab
  have qp : ∃ C, Mid Q P C b := by
    rcases centreOnTriangle free blue q i p (pq.edge.symm free) ip.edge qi with c|c
    · exact c.mid blue
    obtain ⟨_,a⟩ := c.mid blue
    exact (oneMid free blue q p (pq.edge.symm free)).resolve_right (fun ⟨_,t⟩ ↦ no _ _ a t)
  obtain ⟨C,m⟩ := qp
  have hq : ¬ H.Adj Q := by
    intro z
    have x := pq.parallelIn free blue q p h (z.symm free) ph
    exact uq (uh.chord free x (br blue) u (by rwa [bd blue] :
      H.EndAt (7 - (7 - b))) q)
  have npi : ∀ T, ¬ Mid P I T (7 - b) := by
    intro T t
    have ⟨hc,e⟩ := G.nextSign free blue h m t (qi.symm free) hq
      (fun z ↦ ph (z.symm free))
    have uc := m.sameEnd free blue u uq
    have z := (uh.next free hc uc).sign
    have w := pq.reverse
    clear * - e z w
    tauto
  obtain ⟨A,a⟩ := (oneMid free blue i p ip.edge).resolve_right (fun ⟨_,t⟩ ↦ npi _ t)
  exact ⟨⟨C,m⟩,fun _ t ↦ no _ _ a t⟩

include free in
private theorem split (p : Arc G s P Q) (blue : Blue b) (q : Q.EndAt (7 - b))
    (i : I.EndAt (7 - b)) (_u : U.EndAt (7 - b)) (l : P.EndAt b)
    (ip : Arc G s I P) (ui : Arc G s U I) :
    Q.Adj I ∧ ¬ U.Adj Q := by
  have l' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have qi := (ip.chord free p (br blue) i l' q).symm free
  exact ⟨qi,ui.join free (ip.prev free qi (p.edge.symm free))⟩

include free in
private theorem forkMiss (p : Arc G s P Q) (blue : Blue b) (q : Q.EndAt (7 - b))
    (u : U.EndAt (7 - b)) (l : P.EndAt b) (h : H.EndAt b) (uh : Arc G s U H)
    (ph : ¬ P.Adj H) (uq : ¬ U.Adj Q) : ¬ H.Adj Q := by
  intro hq
  have z := p.parallelIn free blue q l h (hq.symm free) ph
  exact uq (uh.chord free z (br blue) u (by rwa [bd blue] :
    H.EndAt (7 - (7 - b))) q)

include free in
/-- For two parallel mixed edges whose targets miss, every simultaneous
continuation of the second edge is an actual edge. Both ends may be infinite. -/
theorem targetContinuation (blue : Blue b) (i : I.EndAt (7 - b)) (u : U.EndAt (7 - b))
    (p : P.EndAt b) (h : H.EndAt b) (q : Q.EndAt (7 - b)) (ui : Arc G s U I)
    (ip : Arc G s I P) (uh : Arc G s U H) (ph : ¬ P.Adj H)
    (joint : JointEdge P Q (7 - b) (G.label I P)) : Arc G s P Q := by
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have r := (G.red _ _).mp ip.edge
  by_cases pq : P.Adj Q
  · have e := joint.sign free (br blue) p' q r pq G
    exact ⟨pq,by unfold Diagram.arrow; rw [e]; exact ip.sign⟩
  obtain ⟨E,m⟩ := joint.bridge free (br blue) r pq
  obtain ⟨qi,w⟩ := m.chord free (br blue) p' i ip.edge G rfl
  have back {W : Vertex M} (iw : I.Adj W) (qw : Q.Adj W) : Arc G s Q I := by
    have z := w.fixed (rr r) ((G.red _ _).mp qw) (G.forceEdge free qi (iw.symm free) qw)
    have t := G.cycSign qi qw iw
    have e := ip.sign
    refine ⟨qi,?_⟩
    unfold Diagram.arrow at t e ⊢
    unfold Red at r
    have y : G.label I P = 1 ↔ ¬ G.label Q W = 1 := by omega
    exact t.trans (y.symm.trans e)
  have uq : ¬ U.Adj Q := by
    intro x
    exact ui.join free (back (ui.edge.symm free) (x.symm free)) x
  have hq : ¬ H.Adj Q := by
    intro x
    by_cases e : G.arrow H Q ↔ s
    · have h' : H.EndAt (7 - (7 - b)) := by rwa [bd blue]
      exact uq (uh.chord free ⟨x,e⟩ (br blue) u h' q)
    have t := (G.red _ _).mp x
    have g := ip.sign
    have eq : G.label H Q = 3 - G.label I P := by
      have ne : ¬ (G.arrow H Q ↔ G.arrow I P) := fun a ↦ e (a.trans g)
      unfold Diagram.arrow at ne
      unfold Red at r t
      omega
    have rev := m.flip free (br blue) r
    rw [bd blue] at rev
    exact ph (rev.chord free blue q h x G eq).1
  obtain ⟨D,a⟩ := (oneMid free blue i p ip.edge).resolve_right (by
    rintro ⟨_,c⟩
    have z := m.centreSign free (br blue) p' c r G
    have e := G.reverse ip.edge
    unfold Diagram.arrow at e
    rw [z] at e
    exact iff_not_self e)
  have qd : ¬ Q.Adj D := by
    intro x
    obtain ⟨_,it,pt,_⟩ := mixedTriangle free blue i p ip.edge
    have z := G.transfer a ip.edge a.right x (qi.symm free) it (pt.symm free)
    have y := (back a.right x).reverse
    have e := ip.sign
    clear * - z y e
    tauto
  obtain ⟨up,hi⟩ := noCross free blue i u p h ui ip uh ph
  have ue := m.covers free up uq
  have he := m.covers free (fun x ↦ ph (x.symm free)) hq
  have hd := a.covers free hi (fun x ↦ ph (x.symm free))
  have de := m.covers free (a.disjoint free a).1 (fun x ↦ qd (x.symm free))
  have ep := G.internal free (A := I) (B := D) (C := P)
    (fun x ↦ by have := a.centre.cover x; tauto)
    (de.symm free) (m.first.adjacent.symm free) he hd
  rw [G.labels he ip.edge ((uh.next free he ue).sign.trans ip.sign.symm)] at ep
  exact (Inside.opposed free m.first ep r).elim

include free in
private theorem noSecond (blue : Blue b) (i : I.EndAt (7 - b)) (u : U.EndAt (7 - b))
    (p : P.EndAt b) (h : H.EndAt b) (ui : Arc G s U I) (ip : Arc G s I P)
    (uh : Arc G s U H) (ph : ¬ P.Adj H) : ¬ P.Active (7 - b) := by
  rintro ⟨R,T,r,t⟩
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  by_cases dir : G.arrow P R ↔ s
  · exact (secondTarget free blue i u r p h ui ip uh ph ⟨t.left,dir⟩).2 T t
  obtain ⟨Q,q,pq0,rq0⟩ := t.openTriangle free (br blue) p'
  have pq : Arc G s P Q := by
    have e := G.cycSign t.left pq0 rq0
    refine ⟨pq0,?_⟩
    clear * - e dir
    tauto
  obtain ⟨⟨C,m⟩,_⟩ := secondTarget free blue i u q p h ui ip uh ph pq
  have uq := (split free pq blue q i u p ip ui).2
  have hq := forkMiss free pq blue q u p h uh ph uq
  have rq := (G.fullLink free (br blue) p' r q t.left pq.edge).mpr
    (fun eq ↦ dir (eq.trans pq.sign))
  have ⟨hc,e⟩ := G.nextSign free blue h m t rq hq (fun z ↦ ph (z.symm free))
  have uc := m.sameEnd free blue u uq
  have z := (uh.next free hc uc).sign
  have w := pq.reverse
  clear * - e z w
  tauto

include free in
private theorem firstTarget (blue : Blue b) (i : I.EndAt (7 - b)) (u : U.EndAt (7 - b))
    (q : Q.EndAt (7 - b)) (p : P.EndAt b) (h : H.EndAt b) (r : S.EndAt (7 - b))
    (ui : Arc G s U I) (ip : Arc G s I P) (uh : Arc G s U H) (ph : ¬ P.Adj H)
    (pq : Arc G s P Q) (hs : Arc G s H S) :
    (∃ F, Mid S H F b) ∧ (∀ T, ¬ Mid H S T (7 - b)) ∧ (∃ D, Mid U H D b) := by
  have h' : H.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have us := uh.chord free hs (br blue) u h' r
  have su := uh.prev free (us.symm free) (hs.edge.symm free)
  have up := (noCross free blue i u p h ui ip uh ph).1
  have uq := (split free pq blue q i u p ip ui).2
  have hq := forkMiss free pq blue q u p h uh ph uq
  have ps : ¬ P.Adj S := by
    intro z
    have e := hs.parallelIn free blue r h p (z.symm free) (fun w ↦ ph (w.symm free))
    have is := ip.chord free e (br blue) i (by rwa [bd blue] :
      P.EndAt (7 - (7 - b))) r
    exact (ip.prev free (is.symm free) (e.edge.symm free)).join free ui (us.symm free)
  have no (D T) (d : Mid U H D b) (t : Mid H S T (7 - b)) : False := by
    have pd := (successive free blue p d t su.edge (fun z ↦ up (z.symm free)) ph uh).1
    exact pq.fork pd (d.sameEnd free blue q (fun z ↦ uq (z.symm free)))
  have sh : ∃ F, Mid S H F b := by
    rcases centreOnTriangle free blue r u h (hs.edge.symm free) uh.edge su.edge with c|c
    · exact c.mid blue
    obtain ⟨_,d⟩ := c.mid blue
    exact (oneMid free blue r h (hs.edge.symm free)).resolve_right (fun ⟨_,t⟩ ↦ no _ _ d t)
  obtain ⟨F,f⟩ := sh
  have nhu : ∀ T, ¬ Mid H U T (7 - b) := by
    intro T t
    have sh' : Arc G (¬ s) S H := ⟨f.left,hs.reverse⟩
    obtain ⟨pf,pt,ft⟩ := successive free blue p f t us ps ph sh'
    have qt := t.covers free (fun z ↦ hq (z.symm free)) (fun z ↦ uq (z.symm free))
    have z := (pq.prev free (pt.symm free) (qt.symm free)).sign
    have w := G.cycSign pf.edge pt ft
    have g := G.reverse pt
    have v := pf.sign
    clear * - z w g v
    tauto
  obtain ⟨D,d⟩ := (oneMid free blue u h uh.edge).resolve_right (fun ⟨_,t⟩ ↦ nhu _ t)
  exact ⟨⟨F,f⟩,fun _ t ↦ no _ _ d t,⟨D,d⟩⟩

include free in
private theorem noFirst (blue : Blue b) (i : I.EndAt (7 - b)) (u : U.EndAt (7 - b))
    (p : P.EndAt b) (h : H.EndAt b) (ui : Arc G s U I) (ip : Arc G s I P)
    (uh : Arc G s U H) (ph : ¬ P.Adj H) : ¬ H.Active (7 - b) := by
  rintro ⟨R,T,r,t⟩
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have h' : H.EndAt (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨Q,q,joint⟩ := p'.jointEdge (br blue) ((G.red _ _).mp ip.edge)
  have pq := targetContinuation free blue i u p h q ui ip uh ph joint
  by_cases dir : G.arrow H R ↔ s
  · exact (firstTarget free blue i u q p h r ui ip uh ph pq ⟨t.left,dir⟩).2.1 T t
  obtain ⟨W,w,hw0,rw0⟩ := t.openTriangle free (br blue) h'
  have hw : Arc G s H W := by
    have e := G.cycSign t.left hw0 rw0
    refine ⟨hw0,?_⟩
    clear * - e dir
    tauto
  obtain ⟨⟨F,f⟩,_,⟨D,d⟩⟩ := firstTarget free blue i u q p h w ui ip uh ph pq hw
  have uq := (split free pq blue q i u p ip ui).2
  have hq := forkMiss free pq blue q u p h uh ph uq
  have rh : Arc G s R H := by
    have z := G.reverse t.left
    refine ⟨t.left.symm free,?_⟩
    clear * - z dir
    tauto
  have pw : ¬ P.Adj W := by
    intro z
    have e := hw.parallelIn free blue w h p (z.symm free) (fun a ↦ ph (a.symm free))
    have iw := ip.chord free e (br blue) i p' w
    have uw := uh.chord free hw (br blue) u h' w
    exact (ip.prev free (iw.symm free) (e.edge.symm free)).join free ui (uw.symm free)
  have rw := rh.chord free hw (br blue) r h' w
  have wh : Arc G (¬ s) W H := ⟨f.left,hw.reverse⟩
  obtain ⟨pf,pt,ft⟩ := successive free blue p f t rw pw ph wh
  have fp : Arc G s F P := ⟨pf.edge.symm free,pf.reverse.trans not_not⟩
  obtain ⟨up,hi⟩ := noCross free blue i u p h ui ip uh ph
  have iw : I.Adj W := by
    by_contra n
    exact ip.join free fp (f.covers free n (fun z ↦ hi (z.symm free)))
  obtain ⟨⟨C,c⟩,_⟩ := secondTarget free blue i u q p h ui ip uh ph pq
  have uc := c.covers free uq up
  have hc := c.covers free hq (fun z ↦ ph (z.symm free))
  have wq : W.Adj Q := by
    by_contra n
    exact hw.fork (uh.next free hc uc) (c.covers free n (fun z ↦ pw (z.symm free)))
  have qi := (split free pq blue q i u p ip ui).1
  have qi' := ip.prev free qi (pq.edge.symm free)
  have wq' := qi'.prev free wq (iw.symm free)
  have rq : ¬ R.Adj Q := by
    intro z
    have rd := d.sameEnd free blue r (rh.join free uh)
    have qd := d.sameEnd free blue q (fun e ↦ uq (e.symm free))
    have rq' : Arc G s R Q :=
      ⟨z,(G.transfer d rh.edge rd qd z rw (hw.edge.symm free)).symm.trans rh.sign⟩
    exact rq'.join free wq' rw
  have qt := t.covers free (fun z ↦ hq (z.symm free)) (fun z ↦ rq (z.symm free))
  have z := (pq.prev free (pt.symm free) (qt.symm free)).sign
  have a := G.cycSign pf.edge pt ft
  have g := G.reverse pt
  have v := pf.sign
  clear * - z a g v
  tauto

include free in
/-- If adjacent vertices point to nonadjacent targets, neither target
can be a centre on any mixed edge. -/
theorem inactiveTargets (blue : Blue b) (i : I.EndAt (7 - b)) (u : U.EndAt (7 - b))
    (p : P.EndAt b) (h : H.EndAt b) (ui : U.Adj I) (ip : Arc G s I P)
    (uh : Arc G s U H) (ph : ¬ P.Adj H) :
    ¬ P.Active (7 - b) ∧ ¬ H.Active (7 - b) := by
  by_cases e : G.arrow U I ↔ s
  · exact ⟨noSecond free blue i u p h ⟨ui,e⟩ ip uh ph,
      noFirst free blue i u p h ⟨ui,e⟩ ip uh ph⟩
  have iu : Arc G s I U := by
    have z := G.reverse ui
    refine ⟨ui.symm free,?_⟩
    clear * - e z
    tauto
  have hp := fun z : H.Adj P ↦ ph (z.symm free)
  exact ⟨noFirst free blue u i h p iu uh ip hp,
    noSecond free blue u i h p iu uh ip hp⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
