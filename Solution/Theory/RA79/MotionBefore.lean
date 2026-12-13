/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CentredSwap
public import Solution.Theory.RA79.Motion

/-! # Extending a path of centred edges backwards -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.Motion
open Deletion
variable {X : Type*} {M : code.Rep X} {G : EndDiagram M} {b d : ℕ}
  {I J A E : Vertex M}

theorem prepend (h : Motion G d (7 - b) I J A) (all : EndReflection M) (k : Blue b)
    (e : E.EndAt (7 - b)) (ej : Directed G d E I) : ∃ T, Motion G d b E I T := by
  have i := h.p.left
  rw [bd k] at i
  obtain ⟨T,l,r,m|m⟩ := ej.edge.chooseCentre all k e i
  · exact ⟨T,⟨m,l,r⟩,ej⟩
  have v : Centred I E T (7 - b) := ⟨m,_,r.reverse⟩
  have n := h.p.independent v all G
  have t := h.parallel all e (ej.reverse all).edge n
  have s := (ej.reverse all).sign.symm.trans t.sign
  have := ej.red
  unfold Red at *
  omega

theorem before (h : Motion G d b I J A) (all : EndReflection M) :
    ∃ H B, Motion G d (7 - b) H I B := by
  obtain ⟨_,r⟩ := h.p.ret
  obtain ⟨H,e,i,j⟩ := r.openTriangle h.p.mid all
  have he := e.isEnd h.p.blue
  have hi := h.dir.prev all he (i.endSymm all h.p.i he) (j.endSymm all h.p.j he)
  have k := h.p.blue
  have u : Motion G d (7 - (7 - b)) I J A := by rwa [bd k]
  obtain ⟨B,q⟩ := u.prepend all (br k) (by rwa [bd k]) hi
  exact ⟨H,B,q⟩

end RACatalog.S0N2.RA79.PageCover.Vertex.Motion
