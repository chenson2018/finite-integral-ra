/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SampleRules
public import Solution.Theory.RA79.Conditional

/-!
# Middles with one possible end

A conditional choice at an arbitrary parent gives a free middle with an
ordinary bound on one side. The middle can only reach the end of the target.
The mark rules need a guard only when testing towards that end.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {P Q T W : Ultrafilter X} {b c d : ℕ}

theorem notAtEndOfBound (k : Blue b) (bound : ∃ p, ∀ᶠ w in W, M.L w p = b) :
    ¬ AtEnd M b W := by
  obtain ⟨p,h⟩ := bound
  intro far
  obtain ⟨w,e,f⟩ := (h.and (far {p})).exists
  have t := f p (Finset.mem_singleton_self _)
  rw [flip M k e] at t
  unfold Red at t
  unfold Blue at k
  omega

/-- If no ordinary point bounds a free sample towards an end, every finite
test for that end succeeds. Freeness excludes the identity label. -/
theorem Escapes.boundOfNotEnd (free : Escapes W) (k : Blue b) (miss : ¬ AtEnd M b W) :
    ∃ p, ∀ᶠ w in W, M.L w p = b := by
  by_contra none
  apply miss
  intro F
  apply (eventually_all_finset F).mpr
  intro x _
  have t : ∀ᶠ w in W, M.L x w = first M (pure x) W := read M (pure x) W
  have ne : first M (pure x) W ≠ 7 - b := by
    intro e
    rw [e] at t
    exact none ⟨x,t.mono fun _ h ↦ (flip M (br k) h).trans (bd k)⟩
  have range := rangeFirst free M (pure x)
  apply t.mono
  intro w h
  rw [h]
  unfold Red
  unfold Blue at k
  omega

/-- The parameter is the end of the chosen target, the only possible end
of this middle. -/
structure RiskWindow (M : code.Rep X) (W : Ultrafilter X) (b : ℕ) : Prop where
  blue : Blue b
  free : Escapes W
  below : ∃ p, ∀ᶠ w in W, M.L w p = 7 - b

/-- Only the joint blue side from the middle to the target is needed. -/
theorem Joint.risk (j : Joint M W Q c) (k : Blue c) (q : AtEnd M (7 - c) Q) :
    RiskWindow M W (7 - c) :=
  ⟨br k,j.escapesLeft k q,by rw [bd k]; exact upperBound k q j⟩

theorem Mixed.risk (m : Mixed M P Q W c d) (k : Blue c) : RiskWindow M W (7 - c) :=
  m.wl.risk k m.lo

theorem Conditional.risk (m : Conditional M P Q W c d) (k : Blue c) :
    RiskWindow M W (7 - c) :=
  m.mixed.risk k

theorem RiskWindow.notOther (a : RiskWindow M W b) : ¬ AtEnd M (7 - b) W :=
  notAtEndOfBound (br a.blue) a.below

theorem RiskWindow.window (a : RiskWindow M W b) (miss : ¬ AtEnd M b W) :
    Window M W b :=
  ⟨a.free.boundOfNotEnd a.blue miss,a.below⟩

theorem RiskWindow.bound (a : RiskWindow M W b) (k : Blue c)
    (guard : c = b → ¬ AtEnd M b W) : ∃ p, ∀ᶠ w in W, M.L w p = c := by
  by_cases e : c = b
  · rw [e]
    exact (a.window (guard e)).above
  have h := a.blue
  rw [show c = 7 - b by unfold Blue at k h; omega]
  exact a.below

/-- For a target with a possible end, the hypothesis `q` is its positive
end test. The guard on the middle applies only at that same end. -/
theorem RiskWindow.mark (a : RiskWindow M W b) (k : Blue c) (r : Red d)
    (q : AtEnd M c Q) (p : first M P W = d) (u : first M P Q = d)
    (guard : c = b → ¬ AtEnd M b W) : first M Q W = 7 - c :=
  aboveFirst k (a.bound k guard) q (p.symm ▸ r) (p.trans u.symm)

/-- The child version uses the companion's sampling order in `Mixed.below`.
The companion already has its end test. -/
theorem RiskWindow.child (a : RiskWindow M W b) (k : Blue c) (m : Mixed M P Q T c d)
    (p : first M P W = d) (guard : 7 - c = b → ¬ AtEnd M b W) :
    first M Q W = c :=
  m.below W (a.bound (br k) guard) p

/-- When the same-end guard fails, the comparison goes the other way.
Use `orderedJoint u` for the ordered rule or `m.hl` for a child. -/
theorem AtEnd.farMark (far : AtEnd M b W) (r : Red d)
    (p : first M P W = d) (j : Joint M P Q d) : first M Q W = b := by
  apply (far.colour Q).resolve_left
  intro red
  have h := j.after W
  rw [p] at h
  rcases red with e|e <;> rw [e] at h <;> rcases r with rfl|rfl <;> contradiction

end RACatalog.S0N2.RA79.PairSamples
