/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonPoint
import Mathlib.Tactic.FinCases

/-!
# Probes missing an entire side of a six-cycle
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {H L : Fin 3 → Ultrafilter X}

def Outside (M : code.Rep X) (b : ℕ) (H L : Fin 3 → Ultrafilter X) :=
  (∃ P, AtEnd M b P ∧ ∀ i, first M P (L i) = 7 - b) ∨
  (∃ Q, AtEnd M (7 - b) Q ∧ ∀ i, first M Q (H i) = b)

theorem forbidHigh (none : ¬ Outside M b H L) {P : Ultrafilter X} (p : AtEnd M b P)
    (u : first M P (L 0) = 7 - b) (v : first M P (L 1) = 7 - b)
    (w : first M P (L 2) = 7 - b) : False := by
  refine none (.inl ⟨P,p,?_⟩)
  intro i
  fin_cases i <;> assumption

theorem forbidLow (none : ¬ Outside M b H L) {Q : Ultrafilter X} (q : AtEnd M (7 - b) Q)
    (u : first M Q (H 0) = b) (v : first M Q (H 1) = b)
    (w : first M Q (H 2) = b) : False := by
  refine none (.inr ⟨Q,q,?_⟩)
  intro i
  fin_cases i <;> assumption

end RACatalog.S0N2.RA79.PairSamples.Hexagon
