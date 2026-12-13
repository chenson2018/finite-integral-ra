/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LocalChain
public import Solution.Theory.RA79.EndSingle

/-! # Red signs at two leaves of a local centre -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.LocalCentre
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C H : Vertex M} {b : ℕ}

theorem parallelAt (p : LocalCentre A B C b) (hb : ¬ EndForces M H.val B.val b)
    {x u v : X} (bx : B.val x) (cx : C.val x) (hx : H.val x) (ext : External M A.val x)
    (bu : B.val u) (hv : H.val v) (xu : Red (M.L x u)) (xv : Red (M.L x v)) :
    M.L x u = M.L x v := by
  classical
  obtain ⟨w,nw,bw,r,avoid⟩ := p.mid.splitExternal bx cx ext
  refine (sameAtBlock bx bu bw xu r).trans ?_
  by_contra ne
  apply hb
  refine ⟨{x,w,v},fun y _ t ↦ ?_⟩
  by_contra by'
  have xy := (t x (by simp)).1.mp hx
  have vy := (t v (by simp)).1.mp hv
  by_cases cy : C.val y
  · have g := (cyc xv rfl xy vy).1
    apply avoid y _ cy
    unfold Red at r xv
    omega
  have hw := (t w (by simp)).1.mpr ((t w (by simp)).2.resolve_right
    (p.mid.order y w by' cy nw (avoid _ rfl)))
  exact ne (sameAtBlock hx hw hv r xv)

theorem parallel (p : LocalCentre A B C b) (ah : EndFrom M A.val H.val (7 - b))
    (hb : ¬ EndForces M H.val B.val b) {u u' v v' : X}
    (au : A.val u) (bu : B.val u) (av : A.val v) (hv : H.val v)
    (au' : A.val u') (av' : A.val v') (r : Red (M.L u u')) (s : Red (M.L v v')) :
    M.L u u' = M.L v v' := by
  classical
  have small := A.property.finiteExceptions
  obtain ⟨x,o,⟨hx,bx,cx⟩,t,_⟩ := (ah.meet (p.ends.1.pair p.inner))
    (insert u (insert u' (insert v (insert v' small.toFinset))))
  have ext : External M A.val x := by
    by_contra n
    exact o (by simp [n])
  have xu := reverseRed M ((t u (by simp)).mp au)
  have xv := reverseRed M ((t v (by simp)).mp av)
  have e := p.parallelAt hb bx cx hx ext bu hv xu xv
  exact (cyc xu rfl (reverseRed M ((t u' (by simp)).mp au')) r).2.trans
    (e.trans (cyc xv rfl (reverseRed M ((t v' (by simp)).mp av')) s).2.symm)

end RACatalog.S0N2.RA79.PageCover.Vertex.LocalCentre
