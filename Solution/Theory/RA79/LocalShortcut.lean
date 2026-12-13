/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LocalMotion

/-! # Five signed local returns preserve the direction of the shortcut -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.LocalMotion
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D E F P Q R T V : Vertex M} {b d : ℕ}
  (nr : ¬ ManyRootExtension M) (nm : ¬ EndPattern M)
  (p : LocalMotion d b A B P) (q : LocalMotion d (7 - b) B C Q)

include nr nm p q

omit nm in
theorem turnArrow {x y z : Probe M} (a : x.Node A (7 - b)) (c : z.Node C (7 - b))
    (ab : (Probe.table nr).Arrow d x y) (bc : (Probe.table nr).Arrow d y z) :
    (Probe.table nr).Arrow d z x := by
  have ac := a.sees c (p.chord q)
  have ca := Probe.reflect a.reflecting c.toExtreme.fresh ac
  have u := (Probe.cycle bc.hit ab.flip.hit ca).2.trans bc.fwd
  have v := (Probe.cycle ab.hit ac bc.hit).1.trans (congrArg (3 - ·) ab.fwd)
  exact ⟨ab.red,u,v⟩

theorem shortcut (r : LocalMotion d b C D R) (t : LocalMotion d (7 - b) D E T)
    (v : LocalMotion d b E F V) (f : ReflectsAt M F.val b) :
    EndFrom M A.val F.val (7 - b) ∧ LocalSign A F d ∧
    ¬ EndFrom M B.val F.val b ∧ ¬ EndFrom M E.val B.val (7 - b) := by
  obtain ⟨z,l⟩ := Probe.Node.choose v.p.right v.p.blue f
  obtain ⟨e,_,i,w,ef⟩ := v.turn nr l
  obtain ⟨h,_,j,u,de⟩ := t.turn nr i
  rw [bd p.p.blue] at j
  obtain ⟨c,_,k,s,cd⟩ := r.turn nr j
  obtain ⟨y,_,m,n,bc⟩ := q.turn nr k
  rw [bd p.p.blue] at m
  obtain ⟨x,_,a,g,ab⟩ := p.turn nr m
  have ca := p.turnArrow nr q a k ab bc
  have ec := r.turnArrow nr t k i cd de
  have r' : LocalMotion d (7 - (7 - b)) C D R := by rwa [bd p.p.blue]
  have v' : LocalMotion d (7 - (7 - b)) E F V := by rwa [bd p.p.blue]
  have db := q.turnArrow nr r' (by rwa [bd p.p.blue]) (by rwa [bd p.p.blue]) bc cd
  have fd := t.turnArrow nr v' (by rwa [bd p.p.blue]) (by rwa [bd p.p.blue]) de ef
  obtain ⟨af,bf⟩ := g.shortcut n s u w ab bc cd de ef ca db ec fd
  have hit := a.toExtreme.fromHit l.toExtreme.tests af
  have fb : ¬ EndFrom M F.val B.val b :=
    fun r ↦ bf (Probe.reflect l.reflecting m.toExtreme.fresh (l.sees m r))
  exact ⟨hit,p.parallel nr nm v.p.right hit fb,fun r ↦ bf (m.sees l r),
    fun r ↦ ec.join bc (i.sees m r)⟩

end RACatalog.S0N2.RA79.PageCover.Vertex.LocalMotion
