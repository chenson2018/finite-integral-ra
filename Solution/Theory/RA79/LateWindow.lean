/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Conditional
public import Solution.Theory.RA79.SampleRules

/-!
# Windows at retained middles

The ordered comparison from a parent supplies one ordinary bound.
The joint comparison to the target at the opposite end supplies the other.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {P T U V : Ultrafilter X} {b d : ℕ}

/-- In particular this applies to the actual target and middle of
`Conditional.late`, where the parent is the point `pure x`. -/
theorem lateWindow (k : Blue b) (a : AtEnd M (7 - b) U)
    (p : first M P V = b) (j : Joint M V U b) : Window M V b := by
  obtain ⟨x,h⟩ := (read M P V).exists
  rw [p] at h
  exact ⟨upperBound k a j,x,h.mono fun _ e ↦ flip M k e⟩

theorem firstPurePure (M : code.Rep X) (x y : X) :
    first M (pure x) (pure y) = M.L x y :=
  firstPureOfEventually (show ∀ᶠ z in (pure y : Ultrafilter X), M.L x z = M.L x y from rfl)

/-- With the first point fixed, a generic choice of the second point
preserves the ordered comparison. -/
theorem firstPureLate {x : X} (h : first M (pure x) T = d) :
    ∀ᶠ t in T, first M (pure x) (pure t) = d := by
  have u : ∀ᶠ t in T, M.L x t = first M (pure x) T := read M (pure x) T
  exact u.mono fun t e ↦ (firstPurePure M x t).trans (e.trans h)

end RACatalog.S0N2.RA79.PairSamples
