/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MotionBefore
public import Solution.Theory.RA79.MarkerContacts

/-! # The signs at a point shared by successive middle supports -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {G : EndDiagram M} {b d : ℕ}
  {I J K A B C : Vertex M}

theorem Centred.covers (p : Centred I J A b) (all : EndAgreement M)
    (h : K.IsEnd) (ki : ¬ K.Adj I) (kj : ¬ K.Adj J) : A.Adj K := by
  obtain ⟨c,k,e⟩ := h
  have f : EndForces M K.val A.val c := by
    obtain ⟨F,s⟩ := (I.property.testExtreme all k K.val).pair (J.property.testExtreme all k K.val)
    refine ⟨F,fun z o t ↦ ?_⟩
    obtain ⟨i,j⟩ := s z o t
    exact ((p.mid.centre.cover z).resolve_left
      (fun u ↦ ki ((show I.Adj K from i.mp u).endSymm all.reflect p.i (e.isEnd k)))).resolve_left
      (fun u ↦ kj ((show J.Adj K from j.mp u).endSymm all.reflect p.j (e.isEnd k)))
  exact ((f.sample e).force all).fromLimit A.property

theorem Centred.misses (p : Centred I J A b) (all : EndReflection M)
    (h : K.IsEnd) (ik : I.Adj K) (jk : J.Adj K) : ¬ A.Adj K := by
  obtain ⟨_,k,e⟩ := h
  intro ak
  obtain ⟨x,_,⟨i,j,a⟩,_⟩ := ((From.forceEnd ik all k).pair
    ((From.forceEnd jk all k).pair (From.forceEnd ak all k))).sample e ∅
  exact p.mid.noThree x i j a

namespace Motion
variable (p : Motion G d b I J A) (q : Motion G d (7 - b) J K B) (all : EndReflection M)
include p q all

theorem turn : Directed G d K I :=
  p.dir.prev all q.p.j ((p.chord q all).endSymm all p.p.i q.p.j)
    (q.dir.reverse all).edge

theorem force : EndForces M J.val (B.InternalAt d) b := by
  have v := G.forceInternal all p.p.blue p.p.right q.p.j p.p.i q.p.mid.centre.cover
    q.p.edge q.p.contact p.p.edge (p.chord q all)
  rwa [p.dir.sign] at v

theorem middles : p.p.Test B.val ∧ q.p.Test A.val := by
  have no := p.p.misses all q.p.j (p.chord q all) q.p.edge
  have t : p.p.Test B.val := by
    obtain ⟨F,f⟩ := p.p.avoids no
    exact ⟨F,fun w m ↦ ((q.p.mid.centre.cover w).resolve_left m.leaf).resolve_left
      (f w m)⟩
  have bi := q.p.misses all p.p.i (p.dir.reverse all).edge (p.turn q all).edge
  exact ⟨t,p.p.nextMarker q.p all no bi (p.chord q all)⟩

/-- The shared point need not itself represent a limit. The wrong sign
at a second middle would force an internal witness in J, contradicting
the fixed internal sign at J in the other direction. -/
theorem secondSign (x : X) (ax : A.val x) (bx : B.val x) :
    q.p.Test (fun w ↦ M.L x w = 3 - d) := by
  classical
  have red := p.dir.red
  have i : EndInside J B b d := (p.force q all).sample p.p.right
  have n : ¬ B.Inside J d := fun h ↦ i.opposed all p.p.blue h red
  obtain ⟨F,f⟩ := not_forall.mp n
  obtain ⟨E,e⟩ := (p.middles q all).2
  have s := I.property.finiteExceptions
  refine ⟨insert x (F ∪ E ∪ s.toFinset),fun w m ↦ ?_⟩
  have aw := e w (m.restrict (by intro u h; simp [h]))
  have r := (m.exactOn x (by simp)).mp bx
  have ext : External M I.val w := by
    by_contra bad
    exact m.out (by simp [bad])
  by_contra bad
  have xw : M.L x w = d := by unfold Red at r red; omega
  obtain ⟨y,iy,wy⟩ := ext d red
  have jy : J.val y := by
    refine ((p.p.mid.centre.cover y).resolve_left iy).resolve_right fun ay ↦ ?_
    obtain ⟨u,v,t⟩ := A.property.allFrom.block w aw
    have := t x ax
    have := t y ay
    have := rev red xw
    unfold Red at red v
    omega
  have l := m.restrict (show F ⊆ insert x (F ∪ E ∪ s.toFinset) by intro u h; simp [h])
  exact f ⟨w,l.out,⟨l.centre,y,jy,wy⟩,l.exactOn⟩

theorem firstSign (x : X) (ax : A.val x) (bx : B.val x) :
    p.p.Test (fun w ↦ M.L x w = d) := by
  classical
  obtain ⟨F,f⟩ := (p.middles q all).1
  obtain ⟨E,e⟩ := p.secondSign q all x ax bx
  refine ⟨insert x F,fun w m ↦ ?_⟩
  have bw := f w (m.restrict (Finset.subset_insert _ _))
  obtain ⟨y,h⟩ := q.p.marker all (insert w E)
  have xy := e y (h.restrict (Finset.subset_insert _ _))
  have wy := (h.exactOn w (by simp)).mp bw
  have xw := (m.exactOn x (by simp)).mp ax
  exact (cyc (rr p.dir.red) xy xw (reverseRed M wy)).1.trans (rd p.dir.red)

end Motion
end RACatalog.S0N2.RA79.PageCover.Vertex
