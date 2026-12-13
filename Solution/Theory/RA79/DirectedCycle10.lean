/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DirectedTenTypes
public import Solution.Theory.RA79.DirectedTenEnd

/-!
# The directed ten-cycle

One of the two orientations qualifies for the point type test.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.DirectedPattern
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ}

theorem cycle10 (sep : JointSeparation M b) (k : Blue b) (r : Red d)
    {p : Fin 10 → Ultrafilter X} (a : DirectedPattern M b d 10 true p) : False := by
  have : Nonempty X := ⟨(read M (p 0) (p 0)).exists.choose⟩
  by_cases h : first M (p 0) (p 8) = d → first M (p 0) (p 2) = 3 - d
  · exact (a.tenTypes sep k r h).impossible k r
  have rev := a.reverseTen k r
  refine PentagonLabels.impossible (M := M) ?_ k (rr r)
  apply rev.tenTypes sep k (rr r)
  intro e
  exact (h fun _ ↦ e).elim

end RACatalog.S0N2.RA79.PairSamples.DirectedPattern
