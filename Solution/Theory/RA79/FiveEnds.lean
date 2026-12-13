/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ShortNormal
public import Solution.Theory.RA79.ShortDiamond
public import Solution.Theory.RA79.ShortSquare
public import Solution.Theory.RA79.ShortPath

/-! # At least five distinct limits at each end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
theorem ShortEnd.impossible {G : Diagram M} {s : Prop} {I H J R : Vertex M}
    (t : ShortEnd G s b I H J R) : False := by
  have miss := t.notDiamond free
  obtain ⟨ri,d⟩ := t.closePath free miss
  have u := t.flip (t.ih.edge.symm free) (t.hj.edge.symm free)
  obtain ⟨rj,C,c,cr,cj⟩ := u.closePath free (fun e ↦ miss (e.symm free))
  exact t.noSquare free ⟨t.jr,rj.reverse.trans not_not⟩ ri ⟨C,c,cj,cr⟩ d

def FiveAt (M : code.Rep X) (b : ℕ) :=
  ∃ I H J R V : Vertex M, I.EndAt b ∧ H.EndAt b ∧ J.EndAt b ∧ R.EndAt b ∧ V.EndAt b ∧
    I ≠ H ∧ I ≠ J ∧ I ≠ R ∧ H ≠ J ∧ H ≠ R ∧ J ≠ R ∧ V ≠ I ∧ V ≠ H ∧ V ≠ J ∧ V ≠ R

include free in
/-- The opposite end may have any cardinality. -/
theorem fiveAtEachEnd [Nonempty X] (blue : Blue b) : FiveAt M b := by
  classical
  by_contra no
  have few (I H J R : Vertex M) (i : I.EndAt b) (h : H.EndAt b) (j : J.EndAt b)
      (r : R.EndAt b) (ih : I ≠ H) (ij : I ≠ J) (ir : I ≠ R) (hj : H ≠ J)
      (hr : H ≠ R) (jr : J ≠ R) (V : Vertex M) (v : V.EndAt b) :
      V = I ∨ V = H ∨ V = J ∨ V = R := by
    by_contra! miss
    exact no ⟨I,H,J,R,V,i,h,j,r,v,ih,ij,ir,hj,hr,jr,miss⟩
  obtain ⟨I,H,J,R,i,h,j,r,ih,ij,ir,hj,hr,jr⟩ := fourAtEachEnd free blue
  have sm : Set.Finite {W : Vertex M | W.EndAt b} :=
    (Set.toFinite ({I,H,J,R} : Set (Vertex M))).subset (few I H J R i h j r ih ij ir hj hr jr)
  obtain ⟨_,_,_,_,_,_,t⟩ := shortNormal free blue sm few
  exact t.impossible free

end RACatalog.S0N2.RA79.PageCover.Vertex
