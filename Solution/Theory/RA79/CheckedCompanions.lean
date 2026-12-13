/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DoubleMissConflict
public import Solution.Theory.RA79.HitConflict
public import Solution.Theory.RA79.SignConflict
public import Solution.Theory.RA79.MismatchConflict
public import Solution.Theory.RA79.CrossPartners

/-!
# Opposite companions, with no separation assumption

Every end probe sends an ordered red comparison to the other end.
If one signed companion is missed, every companion with the opposite
sign gets that sign in the ordered comparison.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L N W V : Ultrafilter X}

theorem mismatch_checked (M : code.Rep X) : MismatchRule M := by
  intro b d H N V k r h c e
  apply (h.colour N).resolve_right
  exact mismatchConflict k (rr r) h (by rwa [rd r] : Conditional M H N V b (3 - (3 - d))) e

theorem CompanionTests.checked (M : code.Rep X) : CompanionTests M where
  doubleMiss k r h c u f g := by
    by_contra! no
    exact doubleMissConflict k r h c u f ((h.colour _).resolve_left no.1) g
      ((h.colour _).resolve_left no.2)
  hit k r h c u f g t := hitConflict k r h c u f g t
  mismatch := mismatch_checked M

theorem sign_checked (k : Blue b) (r : Red d) (h : AtEnd M b H)
    (c : Conditional M H L W b d) (u : Conditional M H N V b (3 - d))
    (f : first M H L = 7 - b) (g : first M H N = d) : False := by
  apply signConflict k r h c u f g
  intro A B C D p q a z
  rcases (CompanionTests.checked M).either (br k) r c.mixed.lo p q with t|t
  · exact rb t k a
  exact rb t k z

end RACatalog.S0N2.RA79.PairSamples
