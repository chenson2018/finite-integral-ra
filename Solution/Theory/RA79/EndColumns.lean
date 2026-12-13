/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedSamples

/-! # Reading a signed column at a fixed point -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter PageCover PageCover.Probe
variable {X : Type*} {M : code.Rep X} {a b : ℕ}

namespace EndColumn
noncomputable section
variable {s t : Probe M}

def atPoint (M : code.Rep X) (x : X) : Probe M := ⟨fun _ ↦ x⟩

def col (s : Probe M) (x : X) := (atPoint M x).L s

theorem read (s : Probe M) (x : X) :
    ∀ᶠ i in U X, M.L x (s.val i) = col s x :=
  (labels (atPoint M x) s).exists.choose_spec

end
end EndColumn
end RACatalog.S0N2.RA79
