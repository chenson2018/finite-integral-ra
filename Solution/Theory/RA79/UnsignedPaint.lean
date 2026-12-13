/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ColourDomains
public import Solution.Theory.RA79.UnsignedNumbering
public import Solution.Theory.RA79.EndReturnColumn

/-! # Slots and signs of probe contacts with unsigned supports -/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover PageCover.Probe PageCover.Probe.Domain
open EndColumn (paint)
noncomputable section
variable {X : Type*} {M : code.Rep X} {a b : ℕ}

theorem paintedRed (r : Red a) (p q : Probe M) :
    holds 6 (paint a p q) ↔ Red (p.L q) := by
  have law : ∀ i : Fin 5, holds 6 (MissedTable.orient a 3 i) ↔ Red i.val := by
    rcases r with rfl|rfl <;> unfold Red <;> decide +kernel
  exact law (existsLabel p q).choose

def slotFor (k : Blue b) (r : Red a) [Finite (Index M b)]
    (s : Fin 5 ≃ Index M b) (p : Probe M) (neg : Bool) : Fin 5 :=
  if neg then s.symm (aim k (rr r) p) else s.symm (aim k r p)

def slots [Finite (Index M 3)] [Finite (Index M 4)] (r : Red a)
    (s : Fin 5 ≃ Index M 3) (t : Fin 5 ≃ Index M 4) (p : Probe M) (low neg : Bool) : Fin 5 :=
  if low then slotFor (.inr rfl) r t p neg else slotFor (.inl rfl) r s p neg

def Separate (k : Blue b) [Finite (Index M b)] (p : Probe M) :=
  aim k (.inl rfl) p ≠ aim k (.inr rfl) p

/-- For arbitrary rows a slot guarantees a red contact. Recovering the exact
sign of the contact requires distinct slots for the two signs. -/
theorem marked (k : Blue b) (n : ¬ Interleaving M b) (r : Red a)
    [Finite (Index M b)] (s : Fin 5 ≃ Index M b) (p : Probe M) (neg : Bool) (j : Fin 5) :
    (paint a p (pick (s j)) = (if neg then 2 else 1) → slotFor k r s p neg = j) ∧
    (slotFor k r s p neg = j → holds 6 (paint a p (pick (s j)))) ∧
    (Separate k p → slotFor k r s p neg = j →
      paint a p (pick (s j)) = (if neg then 2 else 1)) := by
  have law : ∀ i : Fin 5, (MissedTable.orient a 3 i = 1 ↔ i.val = a) ∧
      (MissedTable.orient a 3 i = 2 ↔ i.val = 3 - a) := by
    rcases r with rfl|rfl <;> decide +kernel
  have e := law (existsLabel p (pick (s j))).choose
  have test {d : ℕ} (z : Red d) (v : Fin 5)
      (tag : paint a p (pick (s j)) = v ↔ p.L (pick (s j)) = d) :
      (paint a p (pick (s j)) = v → s.symm (aim k z p) = j) ∧
      (s.symm (aim k z p) = j → holds 6 (paint a p (pick (s j)))) ∧
      (Separate k p → s.symm (aim k z p) = j → paint a p (pick (s j)) = v) := by
    have eq (h : s.symm (aim k z p) = j) :
        (aim k z p).val = (pick (s j)).support :=
      (congrArg Subtype.val (s.symm_apply_eq.mp h)).trans (picked _).symm
    refine ⟨fun h ↦ s.symm_apply_eq.mpr (hit k n z _ (tag.mp h)),
      fun h ↦ (paintedRed r _ _).mpr (redOfAim k z (eq h)),fun sep h ↦ ?_⟩
    apply tag.mpr
    apply labelOfAim k n (far _) z (eq h)
    intro bad
    have same : aim k z p = aim k (rr z) p := Subtype.ext ((eq h).trans bad.symm)
    rcases z with rfl|rfl
    · exact sep same
    exact sep same.symm
  cases neg
  · exact test r 1 e.1
  exact test (rr r) 2 e.2

end
end RACatalog.S0N2.RA79.UnsignedEnd
