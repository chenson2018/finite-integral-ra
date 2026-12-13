/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndGrid
public import Solution.Theory.RA79.MissedPalette
public import Solution.Theory.RA79.Arrows
import Mathlib.Data.Fintype.Pigeonhole

/-! # Three forbidden differences of column numbers give a pentagon obstruction -/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn
open PageCover.Probe

variable {X : Type*} {M : code.Rep X} {a : ℕ}

/-- Apply the forbidden pentagon with red difference four and blue
differences one and two. The infinite base guarantees a repeated colour. -/
theorem pentagon [Nonempty X] (r : Red a) (k : X → Fin 5)
    (proper : ∀ x y, Red (M.L x y) → k x ≠ k y)
    (models : ∀ x y : X, ∃ g : Grid, g.R 10 11 = MissedTable.orient a 3 (M.L x y) ∧
      g.slot 10 false false = 0 ∧ g.slot 11 false false = k y - k x)
    (bad : ∀ g : Grid, g.slot 10 false false = 0 →
      ((g.R 10 11 = 1 ∧ g.slot 11 false false = 4) ∨
        (g.R 10 11 = 3 ∧ (g.slot 11 false false = 1 ∨ g.slot 11 false false = 2))) → False) :
    False := by
  have redGap {x y : X} (diff : k y - k x = 4) (e : M.L x y = a) : False := by
    obtain ⟨g, label, zero, slot⟩ := models x y
    rw [e] at label
    exact bad g zero (.inl ⟨label.trans (by rcases r with rfl|rfl <;> rfl), slot.trans diff⟩)
  have blueGap {x y : X} (diff : k y - k x = 1 ∨ k y - k x = 2) (e : M.L x y = 3) :
      False := by
    obtain ⟨g, label, zero, slot⟩ := models x y
    rw [e] at label
    rw [← slot] at diff
    exact bad g zero (.inr ⟨label.trans (by rcases r with rfl|rfl <;> rfl), diff⟩)
  obtain ⟨root⟩ := ‹Nonempty X›
  have : Infinite X := catalogInfinite (sound.saturated_networkOfRep M) root
  obtain ⟨x, y, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite k
  exact noPentagon M k (a := 4) (c := 3) (b := 3) (by decide) (by decide)
    (fun {_ _} ↦ proper _ _) r (.inl rfl) redGap
    (fun h ↦ blueGap (.inl h)) (fun h ↦ blueGap (.inr h)) ne eq

end RACatalog.S0N2.RA79.EndColumn
