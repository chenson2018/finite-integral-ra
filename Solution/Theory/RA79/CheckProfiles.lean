/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Data.Set.Basic
public import Solution.Theory.RA79.CheckLabels

/-!
# Necessary comparison tests for the profiles of ordinary points

Coordinates can be whole classes of free probes or single fixed probes.
For each coordinate record every label seen there.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Checks

abbrev Profile (I : Type*) := I → Set Label

def matched (u : Profile I) (d : Label) (v : Profile I) : Prop :=
  ∀ i, (∀ a ∈ u i, ∃ b ∈ v i, legal d b a = true) ∧
    (∀ b ∈ v i, ∃ a ∈ u i, legal d b a = true)

abbrev Links (I : Type*) := Profile I → Label → Profile I → Prop

end RACatalog.S0N2.RA79.Checks
