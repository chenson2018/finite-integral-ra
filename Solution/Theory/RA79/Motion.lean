/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CentredSamples
public import Solution.Theory.RA79.EndSingle
public import Solution.Theory.RA79.EndOpen

/-! # Directed edges and consecutive centres under end agreement -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C I J K H : Vertex M} {b d : ℕ}
  {G : EndDiagram M}

/-- An edge of ends with the indicated red label. -/
structure Directed (G : EndDiagram M) (d : ℕ) (A B : Vertex M) : Prop where
  i : A.IsEnd
  j : B.IsEnd
  edge : A.Adj B
  sign : G.label A B = d

namespace Directed

theorem red (p : Directed G d A B) : Red d :=
  p.sign ▸ (G.red p.i p.j).mp p.edge

theorem reverse (p : Directed G d A B) (all : EndReflection M) : Directed G (3 - d) B A := by
  have ba := p.edge.endSymm all p.i p.j
  have r := p.red
  have s := (G.red p.j p.i).mp ba
  have t := G.reverse p.i p.j p.edge
  refine ⟨p.j,p.i,ba,?_⟩
  unfold EndDiagram.arrow at t
  rw [p.sign] at t
  unfold Red at r s
  omega

theorem fork (p : Directed G d A B) (q : Directed G d A C) : ¬ B.Adj C := by
  intro bc
  have t := G.cycSign p.i p.j q.j p.edge q.edge bc
  unfold EndDiagram.arrow at t
  rw [p.sign,q.sign] at t
  exact iff_not_self t

theorem join (p : Directed G d B A) (q : Directed G d C A) (all : EndReflection M) :
    ¬ B.Adj C :=
  (p.reverse all).fork (q.reverse all)

theorem next (p : Directed G d A B) (c : C.IsEnd) (bc : B.Adj C) (ac : A.Adj C) :
    Directed G d B C :=
  ⟨p.j,c,bc,(G.triangle p.i p.j c p.edge ac bc).1.trans p.sign⟩

theorem prev (p : Directed G d A B) (all : EndReflection M) (c : C.IsEnd)
    (ca : C.Adj A) (cb : C.Adj B) : Directed G d C A :=
  ⟨c,p.i,ca,(G.triangle p.i p.j c p.edge (ca.endSymm all c p.i)
    (cb.endSymm all c p.j)).2.trans p.sign⟩

end Directed

theorem Adj.mixedTriangle (ab : A.Adj B) (all : EndReflection M) (k : Blue b)
    (a : A.EndAt (7 - b)) (e : B.EndAt b) :
    ∃ D : Vertex M, D.IsEnd ∧ A.Adj D ∧ B.Adj D := by
  obtain ⟨C,d,r,m|m⟩ := ab.chooseCentre all k a e
  · obtain ⟨D,h,u,v⟩ := r.openTriangle m all
    exact ⟨D,h.isEnd k,u,v⟩
  obtain ⟨D,h,u,v⟩ := r.reverse.openTriangle m all
  exact ⟨D,h.isEnd (br k),v,u⟩

/-- A directed edge centred at its source. -/
structure Motion (G : EndDiagram M) (d b : ℕ) (I J A : Vertex M) : Prop where
  p : Centred I J A b
  dir : Directed G d I J

namespace Motion

theorem parallel (m : Motion G d b I J A) (all : EndReflection M) (h : H.EndAt b)
    (ih : I.Adj H) (jh : ¬ J.Adj H) : Directed G d I H := by
  have k := m.p.blue
  have t := G.singleCentre all m.p.mid k m.p.left m.p.right h ih jh
    (m.p.edge.mixedTriangle all k m.p.left m.p.right)
    (ih.mixedTriangle all k m.p.left h)
  have r := m.dir.red
  have s := (G.red m.p.i (h.isEnd k)).mp ih
  refine ⟨m.p.i,h.isEnd k,ih,?_⟩
  unfold EndDiagram.arrow at t
  rw [m.dir.sign] at t
  unfold Red at r s
  omega

theorem chord (m : Motion G d b I J A) (n : Motion G d (7 - b) J K B)
    (all : EndReflection M) : I.Adj K := by
  by_contra ik
  have u := m.dir.reverse all
  have v := n.parallel all m.p.left u.edge (fun ki ↦ ik (ki.endSymm all n.p.j m.p.i))
  have h := u.sign.symm.trans v.sign
  have r := m.dir.red
  unfold Red at r
  omega

end Motion
end RACatalog.S0N2.RA79.PageCover.Vertex
