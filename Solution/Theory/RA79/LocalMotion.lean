/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LocalSign
public import Solution.Theory.RA79.LocalMaximum

/-! # Prepending signed local centres and detecting chords -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Vertex
variable {X : Type*} {M : code.Rep X} {I J K H A B : Vertex M} {d b c : ℕ}

/-- Between reflecting ends even one extreme hit fixes every pair
of independent extreme representatives. -/
theorem Probe.Node.sees {s t : Probe M} (x : s.Node I b) (y : t.Node J c)
    (u : EndFrom M I.val J.val b) : Red (s.L t) :=
  reflect y.reflecting x.toExtreme.fresh (x.toExtreme.tests.hit.mpr
    (y.toExtreme.tests.force y.toExtreme.fresh (x.back u)))

namespace Vertex

structure LocalMotion (d b : ℕ) (I J A : Vertex M) : Prop where
  p : LocalCentre I J A b
  sign : LocalSign I J d

namespace LocalMotion
variable (m : LocalMotion d b I J A) (nr : ¬ ManyRootExtension M) (nm : ¬ EndPattern M)

include m in
theorem chord (n : LocalMotion d (7 - b) J K B) :
    EndFrom M I.val K.val (7 - b) := by
  by_contra h
  have t := n.sign.parallel n.p (m.sign.reverse m.p.ends m.p.left m.p.right)
    (by rw [bd m.p.blue]; exact m.p.ends.2.sample m.p.right) h m.p.left
  omega

include m nr nm

theorem parallel (h : H.EndAt b) (ih : EndFrom M I.val H.val (7 - b))
    (hj : ¬ EndFrom M H.val J.val b) : LocalSign I H d := by
  have e := acrossOfHit m.p.blue (fun h ↦ nm (.inl h)) h ih
  obtain ⟨t,s⟩ := LocalSign.across e nr nm m.p.blue m.p.left h
  rwa [m.sign.parallel m.p s ih hj h]

theorem prepend (h : H.EndAt b) (hi : EndFrom M H.val I.val b) (s : LocalSign H I d) :
    ∃ C, LocalMotion d (7 - b) H I C := by
  have e := acrossOfHit (br m.p.blue) (fun h ↦ nm (.inl h)) m.p.left
    (by rw [bd m.p.blue]; exact hi : EndFrom M H.val I.val (7 - (7 - b)))
  have f := e.reverse (br m.p.blue)
  rw [bd m.p.blue] at f
  have h' : H.EndAt (7 - (7 - b)) := by rwa [bd m.p.blue]
  obtain ⟨C,t|t⟩ := e.choose nr nm (br m.p.blue) h' m.p.left
  · exact ⟨C,t,s⟩
  rw [bd m.p.blue] at t
  have n := t.independent m.p nr
  have := m.sign.parallel m.p (s.reverse e h' m.p.left) (f.1.sample m.p.left)
    (fun v ↦ n v.fromSupport) h
  omega

theorem prev (p : LocalCentre H I B (7 - b)) (hj : Forces M H.val J.val) :
    LocalMotion d (7 - b) H I B := by
  obtain ⟨e,f⟩ := LocalSign.choose (p.ends.2.sample p.right).fromSupport (p.shared nr nm)
  obtain ⟨s,x⟩ := Probe.Extreme.choose p.left
  obtain ⟨t,y⟩ := Probe.Extreme.choose m.p.left
  obtain ⟨u,z⟩ := Probe.Extreme.choose m.p.right
  have a := f.arrow nr p.ends x y
  have l := m.sign.arrow nr m.p.ends y z
  have v := Probe.cycle a.hit (x.hit z.tests (hj.atEnd _)) l.hit
  have eq := a.fwd.symm.trans (v.2.symm.trans l.fwd)
  exact ⟨p,eq ▸ f⟩

theorem before : ∃ H B, LocalMotion d (7 - b) H I B := by
  obtain ⟨H,B,p,_,hj⟩ := m.p.before nr nm
  exact ⟨H,B,m.prev nr nm p hj⟩

omit nm in
theorem turn {t : Probe M} (y : t.Node J b) :
    ∃ s u : Probe M, s.Node I (7 - b) ∧ (Probe.table nr).Turn b s t u ∧
      (Probe.table nr).Arrow d s t := by
  obtain ⟨s,u,x,h⟩ := Probe.turn nr m.p y
  exact ⟨s,u,x,h,m.sign.arrow nr m.p.ends x.toExtreme y.toExtreme⟩

end LocalMotion
end Vertex
end RACatalog.S0N2.RA79.PageCover
