/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossPartners
public import Solution.Theory.RA79.OrderedRetained

/-!
# Clauses for a probe without a reciprocal partner
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L P Q : Ultrafilter X}

namespace Rules

theorem rejectPartners (h : AtEnd M b H) (n : ¬ HasPartner M b H) (l : AtEnd M (7 - b) L)
    (x : first M H L ≠ 7 - b) (y : first M L H ≠ b) : False :=
  n ⟨L,l,(l.colour H).resolve_right x,(h.colour L).resolve_right y⟩

theorem rejectSeparator (k : Blue b) (h : AtEnd M b H) (n : ¬ HasPartner M b H)
    (l : AtEnd M (7 - b) L) (P : Ultrafilter X)
    (x : first M H P = b) (y : first M L P = 7 - b) : False :=
  n ⟨L,l,betweenHits k h l x y⟩

theorem rejectNegative (r : Red d) {i : ℕ} (f : Red i → i = d)
    (x : i = 3 - d) : False :=
  neqR r ((f (x.symm ▸ rr r)).symm.trans x)

theorem sameWitness (k : Blue b) (r : Red d) (P : Ultrafilter X) (h : AtEnd M b Q) :
    ∃ R, first M P Q ≠ d → first M P Q ≠ 3 - d → ∀ T,
      code.cyc d (first M R T) (first M P T) = true ∧
      code.cyc d (first M R T) (first M Q T) = true := by
  obtain ⟨R,g⟩ := orderedWitnessRow M P Q (a := d) (b := d)
    (by rcases r with rfl|rfl <;> decide) (by rcases r with rfl|rfl <;> decide)
  refine ⟨R,fun x y ↦ g ?_⟩
  rw [(h.colour P).resolve_left (fun t ↦ splitRed r t x y)]
  rcases r with rfl|rfl <;> rcases k with rfl|rfl <;> decide

theorem oppositeWitness (k : Blue b) (r : Red d) (P : Ultrafilter X) (h : AtEnd M b Q) :
    ∃ R, first M P Q ≠ d → ∀ T,
      code.cyc d (first M R T) (first M P T) = true ∧
      code.cyc (3 - d) (first M R T) (first M Q T) = true := by
  obtain ⟨R,g⟩ := orderedWitnessRow M P Q (a := d) (b := 3 - d)
    (by rcases r with rfl|rfl <;> decide) (by rcases r with rfl|rfl <;> decide)
  refine ⟨R,fun x ↦ g ?_⟩
  rcases h.colour P with t|t
  · have e : first M P Q = 3 - d := by unfold Red at r t; omega
    rw [e]
    rcases r with rfl|rfl <;> decide
  rw [t]
  rcases r with rfl|rfl <;> rcases k with rfl|rfl <;> decide

end Rules

theorem Joint.blueRedWitness (j : Joint M P Q b) (k : Blue b) (r : Red d) :
    ∃ R, ∀ T, code.cyc b (first M R T) (first M P T) = true ∧
      code.cyc d (first M R T) (first M Q T) = true := by
  apply j.witnessRowOfLegal
  · rcases k with rfl|rfl <;> decide
  · rcases r with rfl|rfl <;> decide
  rcases r with rfl|rfl <;> rcases k with rfl|rfl <;> decide

end RACatalog.S0N2.RA79.PairSamples
