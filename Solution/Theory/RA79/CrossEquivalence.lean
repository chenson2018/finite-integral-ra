/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossMarks
import Mathlib.Tactic.TFAE

/-!
# Five descriptions of a red crossing

For probes at opposite ends, joint separation makes the two ordered
comparisons agree on whether the crossing is red. This conclusion
does not prescribe the signs of red comparisons.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {H L : Ultrafilter X}

/-- A rectangle gives a red comparison in the indicated sampling order. -/
theorem Rectangle.ordered (r : Rectangle M H L) : Red (first M H L) := by
  obtain ⟨_,m,_,n,f⟩ := eventually_prod_iff.mp r
  obtain ⟨_,u,x⟩ := ((read M H L).and m).exists
  obtain ⟨_,e,y⟩ := (u.and n).exists
  exact e ▸ f x y

/-- The five equivalent conditions of `high_triangles/rectangle/reciprocity.md`. -/
theorem JointSeparation.equivalences (sep : JointSeparation M b) (k : Blue b)
    (h : AtEnd M b H) (l : AtEnd M (7 - b) L) :
    List.TFAE [
      JointRed M H L,
      Red (first M H L) ∨ Red (first M L H),
      Red (first M H L) ∧ Red (first M L H),
      ∃ W, Escapes W ∧ first M H W = b ∧ first M L W = 7 - b,
      Rectangle M H L] := by
  have : Nonempty X := ⟨(read M H L).exists.choose⟩
  tfae_have 1 → 4 := sep H L h l
  tfae_have 4 → 3 := by
    rintro ⟨_,_,p,q⟩
    exact betweenHits k h l p q
  tfae_have 3 → 2 := fun r ↦ Or.inl r.1
  tfae_have 2 → 1 := by
    rintro (r|r)
    · exact ⟨_,r,separate M H L⟩
    exact JointRed.symm ⟨_,r,separate M L H⟩
  tfae_have 4 → 5 := by
    rintro ⟨_,_,p,q⟩
    exact redRectangle k h l p q
  tfae_have 5 → 1 := fun r ↦ ⟨_,r.ordered,separate M H L⟩
  tfae_finish

end RACatalog.S0N2.RA79.PairSamples
