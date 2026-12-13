/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PairedBridges
public import Solution.Theory.RA79.AnchorSquare

/-! # Reversing bridges and testing adjacency to their middles -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C T : Vertex M} {b d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
theorem Bridge.flip (m : Bridge A B C b d) (blue : Blue b) (r : Red d) :
    Bridge B A C (7 - b) (3 - d) := by
  refine ⟨fun h ↦ m.miss (h.symm free),fun x ↦ or_left_comm.mp (m.cover x),
    m.second,by rw [rd r]; exact m.first,?_,?_⟩
  · intro u v au cu bv cv e
    exact m.order v u bv cv au cu ((RA79.flip M (br blue) e).trans (bd blue))
  intro F
  obtain ⟨l,o,h,k,w,j,q,hw,wl,t⟩ := m.sample F
  exact ⟨h,k,l,o,w,j,rev r q,RA79.flip M blue wl,RA79.flip M blue hw,
    fun x z ↦ ⟨(t x z).2.1,(t x z).1,(t x z).2.2⟩⟩

include free in
theorem Bridge.covers (m : Bridge A B C b d) (ta : ¬ T.Adj A) (tb : ¬ T.Adj B) :
    T.Adj C := by
  classical
  obtain ⟨x,_,h,_⟩ :=
    (observe free (Set.toFinite ({A,B,C} : Set (Vertex M))) T).fromLimit T.property ∅
  exact (h C (by simp)).mp (((m.cover x).resolve_left
    (mt (h A (by simp)).mp ta)).resolve_left (mt (h B (by simp)).mp tb))

include free in
theorem Bridge.noThree (m : Bridge A B C b d) (r : Red d) (ta : T.Adj A) (tb : T.Adj B) :
    ¬ T.Adj C := by
  classical
  obtain ⟨x,_,h,_⟩ :=
    (observe free (Set.toFinite ({A,B,C} : Set (Vertex M))) T).fromLimit T.property ∅
  exact mt (h C (by simp)).mpr (m.first.conflict m.second r
    ((h A (by simp)).mpr ta) ((h B (by simp)).mpr tb))

end RACatalog.S0N2.RA79.PageCover.Vertex
