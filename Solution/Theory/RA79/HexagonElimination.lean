/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonDeletion

/-!
# No ordinary edge survives the five-coordinate profile test

The normalized labels are positive red, negative red, forward blue and
reverse blue in that order. The two matching assumptions allow a separate
witnessing probe for each recorded label.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon

theorem noProfiles {X : Type*} (Seen : X → Fin 5 → Fin 4 → Prop)
    (Edge : X → Fin 4 → X → Prop) (existsEdge : ∃ x d y, Edge x d y)
    (demands : ∀ x d y, Edge x d y → ∀ a b, Checks.legal d b a = true →
      ∃ z, Edge x a z ∧ Edge y b z)
    (matchesLeft : ∀ x d y, Edge x d y → ∀ i a, Seen x i a →
      ∃ b, Seen y i b ∧ Checks.legal d b a = true)
    (matchesRight : ∀ x d y, Edge x d y → ∀ i b, Seen y i b →
      ∃ a, Seen x i a ∧ Checks.legal d b a = true)
    (profiles : ∀ x, ∃ t, ∀ i a, Seen x i a ↔ profile t i a) : False := by
  have h : Viable Seen Edge := ⟨matchesLeft,matchesRight,demands⟩
  obtain ⟨_,v,x,d,y,e⟩ := h.project profiles existsEdge
  exact emptyProfiles v x d y e

end RACatalog.S0N2.RA79.PairSamples.Hexagon
