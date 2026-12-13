/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonBase

/-!
# Changing the starting point, traversal and representatives of the cycle
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L : Fin 3 → Ultrafilter X}

theorem reflect (c : Hexagon M b H L) :
    Hexagon M b (fun i ↦ H (-i)) (fun i ↦ L (-i - 1)) := by
  refine ⟨fun i ↦ c.high _,fun i ↦ c.low _,?_⟩
  intro i j
  rw [c.edges]
  exact (by decide : ∀ i j : Fin 3, (-j - 1 ≠ -i + 1) ↔ j ≠ i + 1) i j

namespace Signs

theorem rotate (s : Signs M H L d) (t : Fin 3) :
    Signs M (fun i ↦ H (t + i)) (fun i ↦ L (t + i)) d := by
  refine ⟨fun i ↦ s.hl _,fun i ↦ s.lh _,fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [← add_assoc]; exact s.forward _
  rw [← add_assoc]; exact s.back _

theorem swap (s : Signs M H L d) : Signs M L (fun i ↦ H (i + 1)) d :=
  ⟨s.forward,s.back,fun i ↦ s.hl (i + 1),fun i ↦ s.lh (i + 1)⟩

theorem reflect (s : Signs M H L d) (r : Red d) :
    Signs M (fun i ↦ H (-i)) (fun i ↦ L (-i - 1)) (3 - d) := by
  refine ⟨fun i ↦ ?_,fun i ↦ ?_,fun i ↦ ?_,fun i ↦ ?_⟩
  · simpa only [sub_add_cancel] using s.back (-i - 1)
  · rw [rd r]
    simpa only [sub_add_cancel] using s.forward (-i - 1)
  · rw [show -(i + 1) = -i - 1 from (by decide : ∀ j : Fin 3, -(j + 1) = -j - 1) i]
    exact s.lh _
  rw [rd r,show -(i + 1) = -i - 1 from (by decide : ∀ j : Fin 3, -(j + 1) = -j - 1) i]
  exact s.hl _

end Signs

end RACatalog.S0N2.RA79.PairSamples.Hexagon
