/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PairSamples
public import Solution.Theory.RA79.CheckLabels

/-!
# Witness rows for joint and ordered samples

The legs of a witness request point from the two sampled endpoints to the
witness. Its marginal gives one row that works against all later columns.
For an ordered pair the triangle need only be supplied when the observed
label allows the request.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {P Q : Ultrafilter X} {a b d : ℕ}

/-- Sample any column last on each of the two witness legs. -/
theorem Joint.witnessRow (h : Joint M P Q d) (ha : a < code.k) (hb : b < code.k)
    (ok : code.cyc a (code.conv b) d = true) :
    ∃ R : Ultrafilter X, ∀ T : Ultrafilter X,
      code.cyc a (first M R T) (first M P T) = true ∧
      code.cyc b (first M R T) (first M Q T) = true := by
  obtain ⟨R, p, q⟩ := h.witness ha hb ok
  exact ⟨R, fun T ↦ ⟨p.after T, q.after T⟩⟩

/-- The same request with the arguments in the order used by the triangle test. -/
theorem Joint.witnessRowOfLegal (h : Joint M P Q d) (ha : a < code.k) (hb : b < code.k)
    (ok : code.cyc d b a = true) :
    ∃ R : Ultrafilter X, ∀ T : Ultrafilter X,
      code.cyc a (first M R T) (first M P T) = true ∧
      code.cyc b (first M R T) (first M Q T) = true := by
  have hd : d < code.k := by
    obtain ⟨D, _, _, e⟩ := h
    obtain ⟨u, hu⟩ := e.exists
    exact hu ▸ M.lt u.1 u.2
  exact h.witnessRow ha hb (sound.lawful.cyc_right hd hb ha ok)

/-- All four requests for red legs on a joint blue side are legal. -/
theorem Joint.redWitnessRow (h : Joint M P Q d) (blue : Blue d) (ra : Red a) (rb : Red b) :
    ∃ R : Ultrafilter X, ∀ T : Ultrafilter X,
      code.cyc a (first M R T) (first M P T) = true ∧
      code.cyc b (first M R T) (first M Q T) = true := by
  apply h.witnessRowOfLegal
  · rcases ra with rfl | rfl <;> decide
  · rcases rb with rfl | rfl <;> decide
  · rcases blue with rfl | rfl <;> rcases ra with rfl | rfl <;>
      rcases rb with rfl | rfl <;> decide

/-- Allocate a row even when the request is disabled by the ordered comparison. -/
theorem orderedWitnessRow (M : code.Rep X) (P Q : Ultrafilter X)
    (ha : a < code.k) (hb : b < code.k) :
    ∃ R : Ultrafilter X, code.cyc (first M P Q) b a = true → ∀ T : Ultrafilter X,
      code.cyc a (first M R T) (first M P T) = true ∧
      code.cyc b (first M R T) (first M Q T) = true := by
  by_cases ok : code.cyc (first M P Q) b a = true
  · obtain ⟨R, w⟩ := (separate M P Q).witnessRowOfLegal ha hb ok
    exact ⟨R, fun _ ↦ w⟩
  exact ⟨P, fun h ↦ (ok h).elim⟩

/-- In the checker alphabet a request for labels a,b on an edge d has
guard `legal d b a`. The marginal can be chosen before testing d. -/
theorem guardedWitnessRow (M : code.Rep X) (P Q : Ultrafilter X) (a b : Checks.Label) :
    ∃ R : Ultrafilter X, ∀ d : Checks.Label, first M P Q = Checks.atom d →
      Checks.legal d b a = true → ∀ T : Ultrafilter X,
        code.cyc (Checks.atom a) (first M R T) (first M P T) = true ∧
        code.cyc (Checks.atom b) (first M R T) (first M Q T) = true := by
  obtain ⟨R, w⟩ := orderedWitnessRow M P Q (Checks.bound a) (Checks.bound b)
  refine ⟨R, fun d e ok ↦ w ?_⟩
  rwa [e, Checks.table]

/-- On any finite list of columns an ordinary point realizes the whole row. -/
theorem realizeSampleRow (M : code.Rep X) (R : Ultrafilter X) (F : Finset (Ultrafilter X)) :
    ∃ x : X, ∀ T ∈ F, ∀ᶠ y in T, M.L x y = first M R T := by
  exact ((eventually_all_finset F).mpr fun T _ ↦ read M R T).exists

end RACatalog.S0N2.RA79.PairSamples
