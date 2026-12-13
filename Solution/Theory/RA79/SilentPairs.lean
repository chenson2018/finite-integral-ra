/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PairSamples

/-! # The ordered comparison of a probe with itself is never red -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter
variable {X : Type*} {M : code.Rep X} {b a : ℕ} {H L W K : Ultrafilter X}

theorem noSelf (M : code.Rep X) (H : Ultrafilter X) : ¬ Red (first M H H) := by
  have t := triangle M H H H
  rintro (e|e) <;> rw [e] at t <;> contradiction

end RACatalog.S0N2.RA79.PairSamples
