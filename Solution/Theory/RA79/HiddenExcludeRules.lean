/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HiddenPartnerRules

/-!
# Independent late samples for the hidden pair exclusion

A point sampled last from B can be required to have B's row on all
the columns chosen so far and to receive the prescribed comparisons
from two earlier points. Witnesses using the last point are guarded
by the actual comparison.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.HiddenRules
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {P B Z : Ultrafilter X} {b d : ℕ}

theorem lateRow (M : code.Rep X) (B : Ultrafilter X) (F : List (Ultrafilter X)) :
    ∀ᶠ z in B, ∀ T ∈ F, first M (pure z) T = first M B T := by
  classical
  have t : ∀ᶠ z in B, ∀ T ∈ F.toFinset, first M (pure z) T = first M B T :=
    (eventually_all_finset _).mpr fun T _ ↦ (read M B T).mono fun _ h ↦ firstPureOfEventually h
  simpa only [List.mem_toFinset] using t

theorem incoming (M : code.Rep X) (B : Ultrafilter X) (x : X) :
    ∀ᶠ z in B, first M (pure x) (pure z) = first M (pure x) B :=
  firstPureLate rfl

theorem lateTriangle (e : first M P Z = first M P B) (T : Ultrafilter X) :
    code.cyc (first M P B) (first M Z T) (first M P T) = true :=
  e ▸ triangle M P Z T

/-- A row with opposite red legs is needed unless the earlier point
sends the first leg's sign to the later point. -/
theorem guarded (k : Blue b) (r : Red d) (f : Escapes B)
    (e : first M P Z = first M P B) :
    ∃ R, first M P B ≠ d → ∀ T,
      code.cyc d (first M R T) (first M P T) = true ∧
      code.cyc (3 - d) (first M R T) (first M Z T) = true := by
  obtain ⟨R,w⟩ := orderedWitnessRow M P Z (a := d) (b := 3 - d)
    (by rcases r with rfl|rfl <;> decide) (by rcases r with rfl|rfl <;> decide)
  refine ⟨R,fun ne ↦ w ?_⟩
  rw [e]
  rcases mark_cases M P k f with t|t|t
  · have h : first M P B = 3 - d := by unfold Red at r t; omega
    rw [h]
    rcases r with rfl|rfl <;> decide
  all_goals rw [t]; rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide

end RACatalog.S0N2.RA79.PairSamples.HiddenRules
