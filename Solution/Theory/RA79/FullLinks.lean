/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PairedAnchors

/-! # Every opposite link is complete bipartite even for infinite ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B H : Vertex M} {b : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free in
/-- Two opposite arrows at A force an edge in its opposite link.
An empty link would propagate a forced centre to both edges of
a triangle, contradicting the paired return argument. -/
theorem EmptyLink.uniform (empty : A.EmptyLink b) (blue : Blue b) (a : A.EndAt (7 - b))
    (l : B.EndAt b) (h : H.EndAt b) (ab : A.Adj B) (ah : A.Adj H) (G : Diagram M) :
    G.arrow A B ↔ G.arrow A H := by
  by_contra diff
  obtain ⟨C,m⟩ := empty.middle free blue a l ab
  obtain ⟨L,j,bl,al⟩ := m.openTriangle free (br blue)
    (by rwa [bd blue] : B.EndAt (7 - (7 - b)))
  rcases centreOnTriangle free blue a j l ab (bl.symm free) al with k|k
  · obtain ⟨_,v⟩ := k.mid blue
    exact empty.propagateOpposite free blue a l ab h ah G diff a v
  obtain ⟨_,v⟩ := k.mid blue
  exact empty.propagateOpposite free blue a l ab h ah G diff j v

include free finite in
theorem noEmptyLink (blue : Blue b) (a : A.EndAt (7 - b)) (empty : A.EmptyLink b) : False := by
  obtain ⟨G⟩ := diagram free A
  obtain ⟨B,l,ab,u⟩ := G.bothSigns free finite blue a (.inr rfl)
  obtain ⟨H,h,ah,v⟩ := G.bothSigns free finite blue a (.inl rfl)
  have t := empty.uniform free blue a l h ab ah G
  unfold Diagram.arrow at t
  omega

include free in
theorem Diagram.fullLink (G : Diagram M) (blue : Blue b) (a : A.EndAt (7 - b))
    (l : B.EndAt b) (h : H.EndAt b) (ab : A.Adj B) (ah : A.Adj H) :
    B.Adj H ↔ ¬ (G.arrow A B ↔ G.arrow A H) := by
  rcases G.linkAlternatives free blue a with all|⟨none,_⟩
  · exact all B H l h ab ah
  exact iff_of_false (none B H l h ab ah)
    (not_not.mpr (EmptyLink.uniform free none blue a l h ab ah G))

include free finite in
theorem triangleAtBoth (blue : Blue b) (a : A.EndAt (7 - b))
    (l : B.EndAt b) (ab : A.Adj B) :
    (∃ H : Vertex M, H.EndAt b ∧ A.Adj H ∧ B.Adj H) ∧
    (∃ K : Vertex M, K.EndAt (7 - b) ∧ A.Adj K ∧ B.Adj K) := by
  obtain ⟨G⟩ := diagram free A
  have one {A B : Vertex M} {b} (blue : Blue b) (a : A.EndAt (7 - b))
      (l : B.EndAt b) (ab : A.Adj B) : ∃ H : Vertex M, H.EndAt b ∧ A.Adj H ∧ B.Adj H := by
    have r := (G.red _ _).mp ab
    obtain ⟨H,h,ah,e⟩ := G.bothSigns free finite blue a (rr r)
    refine ⟨H,h,ah,(G.fullLink free blue a l h ab ah).mpr ?_⟩
    unfold Diagram.arrow
    unfold Red at r
    omega
  obtain ⟨K,k,bk,ak⟩ := one (br blue) (by rwa [bd blue] : B.EndAt (7 - (7 - b))) a (ab.symm free)
  exact ⟨one blue a l ab,K,k,ak,bk⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
