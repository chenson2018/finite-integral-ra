/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonOrdered
public import Solution.Theory.RA79.PathWidth

/-! # Ordered signs around an induced six-cycle -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d e : ℕ} {H L : Fin 3 → Ultrafilter X}

namespace CrossingGraph

/-- Shift the low indices so the missing chord at Hᵢ goes to Lᵢ₊₁. -/
theorem HasSix.hexagon (six : HasSix M b) (k : Blue b) :
    ∃ H L, Hexagon M b H L := by
  obtain ⟨f,g,edges⟩ := six
  choose P p using fun i ↦ inhabited (f i)
  choose Q q using fun i ↦ inhabited (g i)
  refine ⟨P,(fun j ↦ Q (j + 2)),fun i ↦ (p i).1,fun j ↦ (q _).1,?_⟩
  intro i j
  rw [← adj_iff k (p i) (q (j + 2)),edges]
  exact (by decide : ∀ i j : Fin 3, (i ≠ j + 2) ↔ j ≠ i + 1) i j

end CrossingGraph

namespace Hexagon

theorem signs (c : Hexagon M b H L) (k : Blue b) :
    ∃ d, Red d ∧ Signs M H L d := by
  have r := (c.diagonal 0).redFirst k (c.high 0) (c.low 0)
  exact ⟨_,r,c.oriented k r rfl⟩

end Hexagon
end RACatalog.S0N2.RA79.PairSamples
