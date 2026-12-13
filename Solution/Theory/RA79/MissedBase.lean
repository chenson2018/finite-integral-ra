/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FourLimit
public import Solution.Theory.RA79.ColourDomains

/-! # Initial colour domains on ordered samples -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe.Exclusion
open Filter Domain
variable {X : Type*} {M : code.Rep X} {x y m : Probe M} {b : ℕ}
  (t : MissedTable x y m b) {s r : Probe M}

theorem avgHolds {f : Finset X → Fin 5} {d : ℕ} (p : ∀ᶠ i in U X, holds d (f i)) :
    holds d (avg f) := by
  obtain ⟨_,a,c⟩ := (p.and (avg_eventually f)).exists
  rwa [← c]

theorem outerLow (w : Finset X → Finset X → X) :
    holds 23 (avg fun i ↦ avg fun j ↦ avg fun k ↦ t.col (w i j) (x.val k)) := by
  refine avgHolds (Eventually.of_forall fun i ↦ avgHolds (Eventually.of_forall fun j ↦ ?_))
  apply avgHolds
  apply (t.low (w i j)).mono
  rintro k (h|h)
  · exact (show ∀ d : Fin 5, Red d.val → holds 23 d by unfold Red; decide +kernel)
      _ ((t.red _ _).mpr h)
  rw [t.four h]
  decide +kernel

theorem outerHigh (w : Finset X → Finset X → X) :
    holds 15 (avg fun i ↦ avg fun j ↦ avg fun k ↦ t.col (w i j) (y.val k)) := by
  refine avgHolds (Eventually.of_forall fun i ↦ avgHolds (Eventually.of_forall fun j ↦ ?_))
  apply avgHolds
  apply (t.high (w i j)).mono
  rintro k (h|h)
  · exact (show ∀ d : Fin 5, Red d.val → holds 15 d by unfold Red; decide +kernel)
      _ ((t.red _ _).mpr h)
  rw [t.three h]
  decide +kernel

theorem base6 (p : Red (s.L r)) :
    holds 6 (avg fun i ↦ avg fun j ↦ t.col (s.val i) (r.val j)) := by
  refine avgHolds ((labels s r).mono fun i h ↦ avgHolds (h.mono fun j e ↦ ?_))
  exact (show ∀ d : Fin 5, Red d.val → holds 6 d by unfold Red; decide +kernel)
    _ ((t.red _ _).mpr (e.symm ▸ p))

theorem witness2 {f : Finset X → Finset X → Fin 5}
    (p : ∀ᶠ i in U X, ∀ᶠ j in U X, f i j = 1) :
    holds 2 (avg fun i ↦ avg fun j ↦ f i j) := by
  refine avgHolds (p.mono fun i h ↦ avgHolds (h.mono fun j e ↦ ?_))
  rw [e]
  decide +kernel

theorem witness8 {f : Finset X → Finset X → Fin 5}
    (p : ∀ᶠ i in U X, ∀ᶠ j in U X, f i j = 3) :
    holds 8 (avg fun i ↦ avg fun j ↦ f i j) := by
  refine avgHolds (p.mono fun i h ↦ avgHolds (h.mono fun j e ↦ ?_))
  rw [e]
  decide +kernel

theorem base2 (p : s.L r = y.L x) :
    holds 2 (avg fun i ↦ avg fun j ↦ t.col (s.val i) (r.val j)) := by
  refine avgHolds ((labels s r).mono fun i h ↦ avgHolds (h.mono fun j e ↦ ?_))
  rw [t.one (e.trans p)]
  decide +kernel

theorem base8 (p : s.L r = b) :
    holds 8 (avg fun i ↦ avg fun j ↦ t.col (s.val i) (r.val j)) := by
  refine avgHolds ((labels s r).mono fun i h ↦ avgHolds (h.mono fun j e ↦ ?_))
  rw [t.three (e.trans p)]
  decide +kernel

theorem base16 (p : s.L r = 7 - b) :
    holds 16 (avg fun i ↦ avg fun j ↦ t.col (s.val i) (r.val j)) := by
  refine avgHolds ((labels s r).mono fun i h ↦ avgHolds (h.mono fun j e ↦ ?_))
  rw [t.four (e.trans p)]
  decide +kernel

end RACatalog.S0N2.RA79.PageCover.Probe.Exclusion
