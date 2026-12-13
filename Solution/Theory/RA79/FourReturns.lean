/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReturnBend

/-! # Four consecutive centred returns control the outer contacts -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D E W U V T Z : Vertex M} {b : ℕ}
  {G : Diagram M} {s : Prop}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

/-- Bend of a red path across a hole at the final return. -/
private structure ReturnBend (G : Diagram M) (b : ℕ) (D E T Z : Vertex M)
    : Prop extends CentredArc G (G.arrow D E) b D E T where
  noThree : ∀ P : Vertex M, T.Adj P → D.Adj P → ¬ Z.Adj P
  zi : ¬ Z.Adj D
  za : ¬ Z.Adj T
  zj : Z.Adj E
  inside : Z.Inside E (G.label D E)
  first : ∀ P : Vertex M, T.Adj P → Z.Adj P →
    T.Inside P (G.label D E) ∧ Z.Inside P (3 - G.label D E)
  second : ∀ P : Vertex M, Z.Adj P → D.Adj P →
    Z.Inside P (G.label D E) ∧ D.Inside P (3 - G.label D E)

include free in
private theorem blueComparison (p : CentredArc G s (7 - b) A B W)
    (t : ReturnBend G b D E T Z)
    (be : ¬ B.Adj E) (bt : ¬ B.Adj T) (wt : ¬ W.Adj T)
    (wz : W.Adj D → ¬ Z.Adj W) : W.Adj D ∧ A.Adj T ∧ Z.Adj A := by
  classical
  have blue := t.blue
  have revB {x y : X} (e : M.L x y = 7 - b) : M.L y x = b :=
    (flip M (br blue) e).trans (bd blue)
  obtain ⟨f,o,_,_⟩ := G.sample {A,B,W,D,E,T,Z}
  have l := o B (by simp)
  have h := o Z (by simp)
  have bb := mt (l B (by simp)).mp (irreflexive free B)
  have wb := mt (l W (by simp)).mp (fun e ↦ (p.mid.disjoint free p.mid).1 (e.symm free))
  have eb := mt (l E (by simp)).mp be
  have tb := mt (l T (by simp)).mp bt
  have dz := mt (h D (by simp)).mp t.zi
  have tz := mt (h T (by simp)).mp t.za
  have ex : ∃ z, ¬ A.val z ∧ ¬ W.val z := by
    let : Nonempty X := ⟨f B⟩
    by_contra! none
    exact noCofiniteCover M ∅ (fun z _ ↦ or_iff_not_imp_left.mpr (none z))
      A.property.allFrom.block W.property.allFrom.block
  obtain ⟨z,a,w⟩ := ex
  obtain ⟨F,g⟩ := observe free (Set.toFinite ({T,D} : Set (Vertex M))) W
  obtain ⟨x,r,⟨bx,_⟩,e⟩ := p.interp _ _ bb wb a w F
  have testW := g x r e
  have tx := mt (testW T (by simp)).mp wt
  obtain ⟨L,u⟩ := observe free (Set.toFinite ({T,E,A,B,W} : Set (Vertex M))) T
  obtain ⟨y,v,⟨by',yz⟩,q⟩ := t.interp _ _ eb tb dz tz (insert x L)
  have obs := u y (fun h ↦ v (by simp [h])) (fun x h ↦ q x (by simp [h]))
  have wy := mt (obs W (by simp)).mp (fun e ↦ wt (e.symm free))
  have byn := mt (obs B (by simp)).mp (fun e ↦ bt (e.symm free))
  have wd : W.Adj D := by
    by_contra no
    exact t.mid.order y x (mt (obs E (by simp)).mp (t.mid.disjoint free t.mid).1)
      (mt (obs T (by simp)).mp (irreflexive free T)) (mt (testW D (by simp)).mp no) tx
      (step M blue (revB bx) by' (mt (q x (by simp)).mpr tx))
  have at' : A.Adj T := by
    by_contra no
    obtain ⟨w,_,⟨bw,wy'⟩,_⟩ := p.interp _ _ bb wb
      (mt (obs A (by simp)).mp (fun e ↦ no (e.symm free))) wy ∅
    exact tri blue by' (revB wy') (revB bw)
  refine ⟨wd,at',by_contra fun az ↦ ?_⟩
  exact p.mid.order y (f Z) byn wy (mt (h A (by simp)).mp az)
    (mt (h W (by simp)).mp (wz wd)) (flip M blue yz)

include free in
private theorem fourComparison (p : CentredArc G (G.arrow D E) (7 - b) A B W)
    (q : CentredArc G (G.arrow D E) b B C U)
    (r : CentredArc G (G.arrow D E) (7 - b) C D V)
    (t : ReturnBend G b D E T Z) (cz : ¬ Z.Adj C) :
    W.Adj D ∧ ¬ A.Adj E := by
  have blue := t.blue
  have last : CentredArc G (G.arrow D E) b D E T :=
    ⟨blue,t.i,t.j,⟨t.mid.left,Iff.rfl⟩,t.mid,t.interp⟩
  have q' : CentredArc G (G.arrow D E) (7 - (7 - b)) B C U := by rwa [bd blue]
  have last' : CentredArc G (G.arrow D E) (7 - (7 - b)) D E T := by rwa [bd blue]
  have ca := p.arc.prev free ((p.chord free q').symm free) (q.arc.edge.symm free)
  have ec := r.arc.prev free ((r.chord free last').symm free) (last.arc.edge.symm free)
  have db := q.arc.prev free ((q.chord free r).symm free) (r.arc.edge.symm free)
  have be := db.fork last.arc
  have ct := t.mid.misses free r.arc.edge (ec.edge.symm free)
  have vt := r.middles free last'
  have uv := q.middles free r
  have zv := (r.mid.covers free cz t.zi)
  have red := (G.red _ _).mp t.mid.left
  have bz : Z.Adj B := by
    by_contra no
    have zu := q.mid.covers free no cz
    have arc := q.middleSign free r (zu.symm free) (zv.symm free)
    have f := G.forceEdge free zv uv zu
    have eq := (t.first V (vt.symm free) zv).2.fixed (rr red) ((G.red _ _).mp zu) f
    have e := G.labels zu t.mid.left (arc.prev free zu zv).sign
    unfold Red at red
    omega
  have bt : ¬ B.Adj T := fun h ↦ t.noThree B (h.symm free) db.edge bz
  have tu := q.mid.covers free (fun h ↦ bt (h.symm free)) (fun h ↦ ct (h.symm free))
  have ut := tu.symm free
  have wt : ¬ W.Adj T := by
    intro wt
    have wu := p.middleSign free q' wt ut
    have uV := q.middleSign free r ut vt
    exact wu.join free (uV.prev free tu (vt.symm free)) wt
  obtain ⟨wd,at',za⟩ := blueComparison free p t be bt wt (by
    intro wd zw
    have f := G.forceInternal free p.mid.centre.cover db.edge (wd.symm free)
      r.arc.edge (q.arc.edge.symm free)
    have e := (t.second W zw (wd.symm free)).2.fixed (rr red) ((G.red _ _).mp r.arc.edge) f
    rw [G.labels r.arc.edge t.mid.left r.arc.sign] at e
    unfold Red at red
    omega)
  refine ⟨wd,fun ae ↦ ?_⟩
  have a := G.internal free t.mid.centre.cover ae at' ca.edge (ec.edge.symm free)
  rw [G.labels ca.edge t.mid.left ca.sign] at a
  exact Inside.opposed free a (t.first A (at'.symm free) za).1 red

include free in
/-- In a directed alternating path of four centred returns, the first
middle sees the fourth vertex and the two outer vertices miss. -/
theorem CentredArc.four (p : CentredArc G s (7 - b) A B W)
    (q : CentredArc G s b B C U) (r : CentredArc G s (7 - b) C D V)
    (last : CentredArc G s b D E T) : W.Adj D ∧ ¬ A.Adj E := by
  obtain rfl : G.arrow D E = s := propext last.arc.sign
  have blue := last.blue
  obtain ⟨Z,f,zi,za,zj,h,u,v⟩ := last.mid.returnBend free G blue last.i last.j
  have t : ReturnBend G b D E T Z := ⟨last,f,zi,za,zj,h,u,v⟩
  have c := r.i
  rw [bd blue] at c
  have ec := r.arc.prev free
    ((r.arc.chord free last.arc blue c last.i last.j).symm free) (last.arc.edge.symm free)
  apply fourComparison free p q r t
  intro zc
  have f := G.forceEdge free t.zj (ec.edge.symm free) zc
  have eq := t.inside.fixed ((G.red _ _).mp last.arc.edge) ((G.red _ _).mp zc) f
  have ze : Arc G (G.arrow D E) Z C := ⟨zc,by unfold Diagram.arrow; rw [eq]⟩
  exact ec.join free ze (t.zj.symm free)

variable {F L : Vertex M}

include free in
/-- Five centred steps give a mixed edge of the same sign. -/
theorem CentredArc.shortcut (p : CentredArc G s b A B W)
    (q : CentredArc G s (7 - b) B C U) (r : CentredArc G s b C D V)
    (t : CentredArc G s (7 - b) D E T) (l : CentredArc G s b E F L) :
    Arc G s A F := by
  obtain ⟨ue,bf⟩ := q.four free r t l
  have fd := t.arc.prev free ((t.arc.chord free l.arc l.blue
    (by have h := t.i; rwa [bd l.blue] at h) l.i l.j).symm free) (l.arc.edge.symm free)
  have cf := r.arc.join free fd
  have fu := q.mid.covers free (fun h ↦ bf (h.symm free)) (fun h ↦ cf (h.symm free))
  apply p.arc.parallel free p.blue p.i p.j l.j _ bf
  by_contra no
  have fw := p.mid.covers free (fun h ↦ no (h.symm free)) (fun h ↦ bf (h.symm free))
  have wu := p.middleSign free q (fw.symm free) (fu.symm free)
  exact (wu.next free (fu.symm free) (fw.symm free)).join free l.arc ue

end RACatalog.S0N2.RA79.PageCover.Vertex
