/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CheckedCompanions
public import Solution.Theory.RA79.HiddenPartners0
public import Solution.Theory.RA79.HiddenPartners1
public import Solution.Theory.RA79.HiddenExclude

/-!
# Detecting jointly red pairs by ordered sampling

The second partner test uses pairing and separation on additional endpoints.
With those hypotheses available, all fields needed for `HiddenTests.detect`
follow from the checked companion, partner and exclusion proofs.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples

theorem HiddenTests.checked {X : Type*} {M : code.Rep X}
    (tests : PartnerTests M) (sep : ReciprocalSeparation M) : HiddenTests M where
  toPartnerTests := tests
  sign := sign_checked
  partners₀ := hiddenPartners₀
  partners₁ := hiddenPartners₁ tests sep
  exclude := hiddenExclude

end RACatalog.S0N2.RA79.PairSamples
