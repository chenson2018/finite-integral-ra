/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MixedSamples
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # A pair of opposite probes with a separator -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}

structure SeparatedPair (M : code.Rep X) (b : ℕ) where
  H : Ultrafilter X
  L : Ultrafilter X
  W : Ultrafilter X
  hi : AtEnd M b H
  lo : AtEnd M (7 - b) L
  mid : Escapes W
  left : first M H W = b
  right : first M L W = 7 - b

end RACatalog.S0N2.RA79.PairSamples
