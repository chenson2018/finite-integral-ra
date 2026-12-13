/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CentredSamples

/-! # Blue comparisons across four centred returns -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B D E W T : Vertex M} {b : ℕ}

theorem Centred.compare (p : Centred A B W (7 - b)) (t : Centred D E T b)
    (all : EndReflection M) (be : ¬ B.Adj E) (bt : ¬ T.Adj B)
    (back : ReflectsAt M B.val (7 - b))
    (wt : ¬ W.Adj D → p.Test (fun w ↦ ¬ T.val w)) (tw : t.Test (fun y ↦ ¬ W.val y))
    {z : X} (dz : ¬ D.val z) (tz : ¬ T.val z) (wz : W.Adj D → ¬ W.val z) :
    W.Adj D ∧ T.Adj A ∧ A.val z := by
  classical
  have blue := t.blue
  have revB {x y : X} (e : M.L x y = 7 - b) : M.L y x = b :=
    (flip M (br blue) e).trans (bd blue)
  have test (Q : Vertex M) : EndForces M B.val (fun x ↦ Q.val x ↔ Q.Adj B) (7 - b) :=
    all.test p.blue fun v ↦ (back v).fromLimit Q.property
  obtain ⟨u,_,⟨h,i,j,k⟩,_⟩ := ((test B).pair ((test W).pair
    ((test E).pair (test T)))).sample p.right ∅
  have bu := mt h.mp (noSelf B)
  have wu := mt i.mp (p.miss all)
  have eu := mt j.mp (fun e : E.Adj B ↦ be (e.endSymm all t.j p.j))
  have tu := mt k.mp bt
  have wd : W.Adj D := by
    by_contra no
    obtain ⟨F,f⟩ := (wt no).pair (p.avoids no)
    obtain ⟨x,m⟩ := p.marker all (insert u F)
    obtain ⟨tx,dx⟩ := f x (m.restrict (Finset.subset_insert _ _))
    have xu := revB (m.up u (by simp) bu wu)
    obtain ⟨y,n⟩ := t.marker all {u,x}
    have uy := n.up u (by simp) eu tu
    obtain ⟨_,r⟩ := t.ret
    exact r.order n.leaf n.self dx tx
      (step M blue xu uy (mt (n.exactOn x (by simp)).mpr tx))
  obtain ⟨G,g⟩ := tw.pair (t.avoids bt)
  have ta : T.Adj A := by
    intro L
    obtain ⟨y,n⟩ := t.marker all (G ∪ L)
    obtain ⟨wy,by'⟩ := g y (n.restrict Finset.subset_union_left)
    have m := n.restrict Finset.subset_union_right
    exact ⟨y,m.out,(p.mid.centre.cover y).resolve_right (not_or.mpr ⟨by',wy⟩),m.exactOn⟩
  obtain ⟨y,n⟩ := t.marker all (insert z G)
  obtain ⟨wy,by'⟩ := g y (n.restrict (Finset.subset_insert _ _))
  have yz := n.down z (by simp) dz tz
  obtain ⟨_,r⟩ := p.ret
  exact ⟨wd,ta,by_contra fun az ↦ r.order by' wy az (wz wd) (flip M blue yz)⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
