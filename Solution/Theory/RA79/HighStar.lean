/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Solution.Theory.RA79.Extremes

/-! # Ultrafilters at one end of the blue order -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter
variable {X : Type*} {M : code.Rep X} {b : ℕ}

def AtEnd (M : code.Rep X) (b : ℕ) (Q : Ultrafilter X) : Prop :=
  ∀ E : Finset X, ∀ᶠ x in Q, Extreme M E b x

end RACatalog.S0N2.RA79.PairSamples
