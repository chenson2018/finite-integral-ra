/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MotionMiddles
public import Solution.Theory.RA79.CentredBend
public import Solution.Theory.RA79.CentredCompare

/-! # Four successive centred edges under end agreement -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.Motion
open Deletion
variable {X : Type*} {M : code.Rep X} {G : EndDiagram M} {b d : ℕ}
  {A B C D E W U V T : Vertex M}
  (p : Motion G d (7 - b) A B W) (q : Motion G d b B C U)
  (r : Motion G d (7 - b) C D V) (t : Motion G d b D E T) (all : EndReflection M)
include p q r t all

/-- At a marker of the last middle, membership in the first middle
would give incompatible signs towards a marker of the second. -/
private theorem outside (bt : ¬ T.Adj B) (tv : t.p.Test V.val) :
    t.p.Test (fun y ↦ ¬ W.val y) := by
  have k := t.p.blue
  have q' : Motion G d (7 - (7 - b)) B C U := by rwa [bd k]
  have t' : Motion G d (7 - (7 - b)) D E T := by rwa [bd k]
  have ct := t.p.misses all r.p.i (r.dir.reverse all).edge (r.turn t' all).edge
  apply (((t.p.avoids bt).pair (t.p.avoids ct)).pair tv).mono
  rintro y ⟨⟨by',cy⟩,vy⟩ wy
  have uy := ((q.p.mid.centre.cover y).resolve_left by').resolve_left cy
  have s : q.p.Test (fun w ↦ M.L y w = 3 - d) := by
    have v := p.secondSign q' all y wy uy
    unfold Centred.Test at v ⊢
    rwa [bd k] at v
  obtain ⟨F,f⟩ := s.pair (q.firstSign r all y uy vy)
  obtain ⟨u,m⟩ := q.p.marker all F
  obtain ⟨e,g⟩ := f u m
  omega

private theorem compareFour (L : Finset X) :
    W.Adj D ∧ T.Adj A ∧ ∃ a ∉ L, A.InternalAt d a ∧
      ∀ x ∈ L, T.val x ↔ Red (M.L x a) := by
  classical
  have k := t.p.blue
  have red := t.dir.red
  have t' : Motion G d (7 - (7 - b)) D E T := by rwa [bd k]
  have db := q.turn r all
  have ec := r.turn t' all
  have be := db.fork t.dir
  have tv : t.p.Test V.val := by
    have v := (r.middles t' all).2
    unfold Centred.Test at v ⊢
    rwa [bd k] at v
  have optional : EndForces M D.val (fun l ↦ W.Adj D → W.InternalAt d l) (7 - b) := by
    by_cases wd : W.Adj D
    · have u := G.forceInternal all (br k) t.p.left p.p.j r.p.i p.p.mid.centre.cover
        db.edge wd r.p.edge (q.dir.reverse all).edge
      rw [r.dir.sign] at u
      obtain ⟨F,h⟩ := u
      exact ⟨F,fun l o f _ ↦ h l o f⟩
    exact ⟨∅,fun _ _ _ h ↦ (wd h).elim⟩
  obtain ⟨F,f⟩ := (From.forceEnd r.p.edge all (br k)).pair
    ((From.forceEnd (db.reverse all).edge all (br k)).pair optional)
  obtain ⟨H,h⟩ := tv.pair ((t.p.observes all p.p.j (q.p.back all)).pair
    (t.p.observes all p.p.i (p.p.back all)))
  obtain ⟨l,o,s,a,z,m,az,zl,dz,tz,ez,el⟩ := t.p.bend all red (r.force t' all) (L ∪ F ∪ H)
  obtain ⟨cl,bl,w⟩ := f l (fun x ↦ o (by simp [x])) (fun x y ↦ s x (by simp [y]))
  obtain ⟨va,ba,aa⟩ := h a (m.restrict Finset.subset_union_right)
  have cz : ¬ C.val z := fun u ↦ From.independentIntersection ec.edge C.property z l
    ⟨ez,u⟩ ⟨el,cl⟩ (zl.symm ▸ red)
  have vz := ((r.p.mid.centre.cover z).resolve_left cz).resolve_left dz
  have bz : B.val z := by
    by_contra no
    have uz := ((q.p.mid.centre.cover z).resolve_left no).resolve_left cz
    obtain ⟨P,g⟩ := q.secondSign r all z uz vz
    obtain ⟨v,n⟩ := r.p.marker all (insert z (insert a P))
    have av := (n.exactOn a (by simp)).mp va
    have zv := (n.exactOn z (by simp)).mp vz
    have := (cyc red az av zv).2
    have := g v (n.restrict (by intro x hx; simp [hx]))
    omega
  have bt : ¬ T.Adj B := by
    intro tb
    have i : B.InternalAt d z := ⟨bz,l,bl,zl⟩
    have := i.sign red (ba.mpr tb) (reverseRed M (az.symm ▸ red))
    have := rev red az
    omega
  have wz : W.Adj D → ¬ W.val z := by
    intro wd wz
    have := (w wd).sign red wz (reverseRed M (zl.symm ▸ red))
    have := rev red zl
    omega
  have tw := p.outside q r t all bt tv
  have wt : ¬ W.Adj D → p.p.Test (fun w ↦ ¬ T.val w) := by
    intro no
    have q' : Motion G d (7 - (7 - b)) B C U := by rwa [bd k]
    have wc := p.p.misses all q.p.j (p.chord q' all) q.p.edge
    apply ((p.middles q' all).1.pair
      ((p.p.avoids wc).pair (p.p.avoids no))).mono
    rintro x ⟨ux,cx,dx⟩ tx
    have vx := ((r.p.mid.centre.cover x).resolve_left cx).resolve_left dx
    obtain ⟨P,g⟩ := (q.secondSign r all x ux vx).pair (r.firstSign t' all x vx tx)
    obtain ⟨v,n⟩ := r.p.marker all P
    obtain ⟨e,f⟩ := g v n
    omega
  obtain ⟨wd,ta,za⟩ := p.p.compare t.p all be bt (q.p.back all (br k)) wt tw dz tz wz
  have n := m.restrict (show L ⊆ L ∪ F ∪ H by intro x hx; simp [hx])
  exact ⟨wd,ta,a,n.out,⟨aa.mpr ta,z,za,az⟩,n.exactOn⟩

theorem four : W.Adj D ∧ ¬ A.Adj E := by
  obtain ⟨wd,ta,_⟩ := p.compareFour q r t all ∅
  refine ⟨wd,fun ae ↦ ?_⟩
  have k := t.p.blue
  have t' : Motion G d (7 - (7 - b)) D E T := by rwa [bd k]
  have q' : Motion G d (7 - (7 - b)) B C U := by rwa [bd k]
  have ca := p.turn q' all
  have ec := r.turn t' all
  have i := G.internal all (br p.p.blue) p.p.left t.p.j r.p.i t.p.mid.centre.cover
    ae ta ca.edge (ec.reverse all).edge
  rw [ca.sign] at i
  exact i.opposed all (br p.p.blue) (fun L ↦ (p.compareFour q r t all L).2.2) t.dir.red

end RACatalog.S0N2.RA79.PageCover.Vertex.Motion
