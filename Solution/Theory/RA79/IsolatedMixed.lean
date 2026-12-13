/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IsolatedThreeRules

/-!
# Mixed witnesses with a free second endpoint

When the two requested legs have different colours the ordered label of
the endpoints need not be fixed. In particular the first endpoint can
itself be the marginal of an earlier witness.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion Hexagon.Frame
variable {X : Type*} {b : ℕ} {Q : Ultrafilter X}

theorem mixedDemand (M : code.Rep X) (k : Blue b) (P : Ultrafilter X)
    (free : Escapes Q) (a c : Fin 4) (ok : ∀ i, Checks.legal i c a = true) :
    ∃ W, Joint M P W (label b 1 a) ∧ Joint M Q W (label b 1 c) := by
  have bounds := rangeFirst free M P
  have h : Red (first M P Q) ∨ Blue (first M P Q) := by unfold Red Blue; omega
  obtain ⟨i,e⟩ := label_range k (.inl rfl : Red 1) _ h
  exact demand k i a c (orderedJoint e) (ok i)

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
