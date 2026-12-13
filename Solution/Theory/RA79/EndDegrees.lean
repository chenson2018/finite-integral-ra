/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleCentre

/-! # Lower bounds for the two finite sets of end limits -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C H K : Vertex M} {b : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free finite in
theorem sameNeighbour (blue : Blue b) (a : A.EndAt (7 - b)) :
    ∃ H : Vertex M, H.EndAt (7 - b) ∧ A.Adj H := by
  obtain ⟨G⟩ := diagram free A
  obtain ⟨B,l,ab,_⟩ := G.bothSigns free finite blue a (.inl rfl)
  rcases oneMid free blue a l ab with ⟨_,m⟩|⟨_,m⟩
  · obtain ⟨H,h,ah,_⟩ := privateAtFinite free (br blue) (finite _ (br blue)) m.right
    exact ⟨H,h,ah⟩
  obtain ⟨H,h,_,ah⟩ := m.triangleAtLeaf free (br blue) (finite _ (br blue))
  exact ⟨H,h,ah⟩

include free finite in
/-- Every end limit has a neighbour at its own end, and another
distinct limit there sharing an opposite neighbour with it. -/
theorem threeLimits (blue : Blue b) (a : A.EndAt (7 - b)) :
    ∃ H K B : Vertex M, H.EndAt (7 - b) ∧ K.EndAt (7 - b) ∧ B.EndAt b ∧
      A.Adj H ∧ A.Adj B ∧ ¬ H.Adj B ∧ K.Adj B ∧ K ≠ A ∧ K ≠ H ∧ A ≠ H := by
  obtain ⟨H,h,ah⟩ := sameNeighbour free finite blue a
  obtain ⟨B,l,ab,hb⟩ := privateAtFinite free blue (finite _ blue) ah
  obtain ⟨G⟩ := diagram free A
  have l' : B.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have sign := (G.red _ _).mp (ab.symm free)
  obtain ⟨K,k,bk,eq⟩ := G.bothSigns free finite (br blue) l' (rr sign)
  refine ⟨H,K,B,h,k,l,ah,ab,hb,bk.symm free,?_,fun e ↦ hb (e ▸ bk.symm free),
    fun e ↦ irreflexive free H (e ▸ ah)⟩
  rintro rfl
  unfold Red at sign
  omega

end RACatalog.S0N2.RA79.PageCover.Vertex
