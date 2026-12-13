/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedSamples

/-! # Probes beyond every finite test -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Filter
variable {X : Type*} {M : code.Rep X} {x y m p u : Probe M} {b : ℕ}

namespace Probe

namespace Reciprocal

def Far (x : Probe M) (b : ℕ) :=
  ∀ F : Finset X, ∀ᶠ i in U X, ∀ t ∈ F, Red (M.L t (x.val i)) ∨ M.L t (x.val i) = b

end Reciprocal
end Probe

end RACatalog.S0N2.RA79.PageCover
