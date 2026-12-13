/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedFourRealize
public import Solution.Theory.RA79.UnsignedFourCoverage

/-! # No four supports at both ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover Four
variable {X : Type*} {M : code.Rep X}

theorem noFour (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4)
    [Fintype (Index M 3)] [Fintype (Index M 4)]
    (high : Fintype.card (Index M 3) = 4) (low : Fintype.card (Index M 4) = 4) : False := by
  obtain ⟨s,t,num,canonical⟩ := normalizedFour h l high low
  let H := fun i ↦ side (.inl rfl) s (pick (s i))
  let K := fun i ↦ side (.inr rfl) t (pick (s i))
  let F := fun i ↦ side (.inl rfl) s (pick (t i))
  let L := fun i ↦ side (.inr rfl) t (pick (t i))
  have fit := feasible h l s t
  apply Cases.reject H canonical (arr s t) _ fit
  refine Cases.included _ H K F L (arrHi s t) (arrLo s t)
    (fun i ↦ s.symm_apply_eq.mpr (num i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fit
  · exact s.symm.injective.comp
      ((injects (.inr rfl) l (.inl rfl) (.inr rfl)).comp t.injective)
  · exact t.symm.injective.comp
      ((injects (.inl rfl) h (.inr rfl) (.inl rfl)).comp s.injective)
  · exact t.symm.injective.comp
      ((injects (.inl rfl) h (.inr rfl) (.inr rfl)).comp s.injective)
  · exact t.symm.injective.comp
      ((injects (.inr rfl) l (.inr rfl) (.inl rfl)).comp t.injective)
  · exact t.symm.injective.comp
      ((injects (.inr rfl) l (.inr rfl) (.inr rfl)).comp t.injective)
  · exact fun i e ↦ aimNeSelf (.inr rfl) (.inl rfl) _ (t.symm_apply_eq.mp e)
  · exact fun i e ↦ aimNeSelf (.inr rfl) (.inr rfl) _ (t.symm_apply_eq.mp e)
  intro i j e
  simpa only [L,side,t.symm_apply_eq] using pair (.inr rfl) l _ _ (t.injective.ne e)

end RACatalog.S0N2.RA79.UnsignedEnd
