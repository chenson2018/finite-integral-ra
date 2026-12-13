/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MotionFour
public import Solution.Theory.RA79.MotionShortcut
public import Solution.Theory.RA79.MaximalEnd

/-! # Excluding a directed sequence of centres by maximizing an end neighbourhood -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.Motion
open Deletion
variable {X : Type*} {M : code.Rep X} {G : EndDiagram M} {b d : ℕ} {J K L : Vertex M}

/-- The predecessors of J are exactly the ends of the required colour meeting
both J and K. Four backward steps preserve every tested contact and add one. -/
theorem impossible (h : Motion G d b J K L) (all : EndReflection M) : False := by
  classical
  let c := 7 - b
  have blue : Blue c := br h.p.blue
  have h' : Motion G d (7-c) J K L := by unfold c; rwa [bd h.p.blue]
  let S := {E : Vertex M | E.EndAt (7-c) ∧ Directed G d E J}
  let T := {F : Vertex M | F.EndAt c ∧ ¬ J.Adj F ∧ ∃ H R, Motion G d (7-c) F H R}
  have shape (E : Vertex M) : E ∈ S ↔ E.EndAt (7-c) ∧ E.Adj J ∧ E.Adj K := by
    constructor
    · rintro ⟨e,ej⟩
      obtain ⟨_,m⟩ := h'.prepend all blue e ej
      exact ⟨e,ej.edge,m.chord h' all⟩
    rintro ⟨e,ej,ek⟩
    exact ⟨e,h.dir.prev all (e.isEnd (br blue)) ej ek⟩
  obtain ⟨I,U,i⟩ := h.before all
  obtain ⟨E,⟨e,ej⟩,maximal⟩ := maximalEndRow shape ⟨I,i.p.left,i.dir⟩ T
  obtain ⟨R,l⟩ := h'.prepend all blue e ej
  obtain ⟨D,Y,t⟩ := l.before all
  obtain ⟨C,V,r⟩ := t.before all
  rw [bd blue] at r
  obtain ⟨B,Z,q⟩ := r.before all
  obtain ⟨A,W,p⟩ := q.before all
  rw [bd blue] at p
  have aj := p.shortcut q r t l all (q.four r t l all) (p.secondSign q all)
  have bj := (q.four r t l all).2
  have ec := r.dir.prev all t.p.j ((r.chord t all).endSymm all r.p.i t.p.j)
    (t.p.edge.endSymm all t.p.i t.p.j)
  have eb := ec.join q.dir all
  have inc : ∀ F ∈ T, E.Adj F → A.Adj F := by
    rintro F ⟨f,jf,H,N,g⟩ ef
    obtain ⟨_,v⟩ := g.prepend all blue e (l.parallel all f ef jf)
    exact (p.shortcut q r t v all (q.four r t v all) (p.secondSign q all)).edge
  have m : B ∈ T := ⟨p.p.right,fun z ↦ bj (z.endSymm all l.p.j p.p.j),_,_,q⟩
  exact eb (maximal A ⟨p.p.left,aj⟩ inc B m p.p.edge)

end RACatalog.S0N2.RA79.PageCover.Vertex.Motion
