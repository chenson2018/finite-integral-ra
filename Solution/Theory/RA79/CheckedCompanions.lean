/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Reciprocity
public import Solution.Theory.RA79.DoubleMissConflict
public import Solution.Theory.RA79.HitConflict
public import Solution.Theory.RA79.SignConflict
public import Solution.Theory.RA79.MismatchConflict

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

theorem opposite_checked (M : code.Rep X) : OppositeSign M := by
  intro b d H L W N V k r h c u f
  have t := ((CompanionTests.checked M).either k r h c u).resolve_left fun s ↦ rb s (br k) f
  have n : first M H N ≠ d := sign_checked k r h c u f
  unfold Red at r t
  omega

theorem AtEnd.outgoing (h : AtEnd M b H) (k : Blue b) :
    ∃ L, AtEnd M (7 - b) L ∧ Red (first M H L) :=
  (CompanionTests.checked M).outgoing k h

/-- One sign has no missed companions, even if opposite signs are
realized by the same target probe. -/
theorem AtEnd.allHit (h : AtEnd M b H) (k : Blue b) :
    ∃ d, Red d ∧ ∀ L W, Conditional M H L W b d → Red (first M H L) := by
  by_cases a : ∀ L W, Conditional M H L W b 1 → Red (first M H L)
  · exact ⟨1,Or.inl rfl,a⟩
  push Not at a
  obtain ⟨L,W,c,n⟩ := a
  exact ⟨2,Or.inr rfl,fun _ _ u ↦ ((CompanionTests.checked M).either k
    (Or.inl rfl) h c u).resolve_left n⟩

end RACatalog.S0N2.RA79.PairSamples
