/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndSetup

/-! # Avoiding finitely many neighbouring supports -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X}

/-- A single point avoids all neighbours of I in a prescribed finite family. -/
theorem thinOn (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (I : Vertex M) (S : Finset (Vertex M)) :
    ∃ x, ∀ J ∈ S, I.Adj J → ¬ J.val x := by
  classical
  let T := S.filter I.Adj
  choose F inside test using fun j : ↥T ↦
    From.positiveTest (Adj.symm free (Finset.mem_filter.mp j.property).2) free
  obtain ⟨x,_,miss⟩ := I.property.clearPoint (Finset.univ.biUnion F)
  have : Nonempty X := ⟨x⟩
  refine ⟨x,fun J m a h ↦ ?_⟩
  let j : ↥T := ⟨J,Finset.mem_filter.mpr ⟨m,a⟩⟩
  obtain ⟨y,n⟩ := J.property.both.2
  obtain ⟨t,k,r,_⟩ := test j x y h n
  exact miss t (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,k⟩)
    (inside j t k) (reverseRed M r)

end RACatalog.S0N2.RA79.PageCover.Vertex
