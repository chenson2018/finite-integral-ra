/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CheckedCompanions
public import Solution.Theory.RA79.CrossTurns
public import Solution.Theory.RA79.SingleSignConflict
public import Solution.Theory.RA79.UnpairedPathPositive
public import Solution.Theory.RA79.UnpairedPathNegative
public import Solution.Theory.RA79.PartnerConflict0
public import Solution.Theory.RA79.PartnerConflict1
public import Solution.Theory.RA79.PartnerConflict2
public import Solution.Theory.RA79.PairedConflict

/-!
# Tests forcing a reciprocal partner

The two path tests split on the sign sent by the last low probe Q
to its high partner. Their separator supplies the red comparison.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Deletion

theorem PartnerTests.checked {X : Type*} (M : code.Rep X) : PartnerTests M where
  toCompanionTests := CompanionTests.checked M
  toTurnTests := TurnTests.checked M
  singleSign := singleSignConflict
  unpairedPath k r a h l nh nl sh sl c miss s t ak ka := by
    have red := (t.hits k).2
    exact Rules.splitRed r red
      (unpairedPathPositive k r a h l nh nl sh sl s t ak ka)
      (unpairedPathNegative k r a h l nh nl sh sl c miss s t ak ka)
  partner₀ := partnerConflict0
  partner₁ := partnerConflict1
  partner₂ := partnerConflict2
  paired := pairedConflict

end RACatalog.S0N2.RA79.PairSamples
