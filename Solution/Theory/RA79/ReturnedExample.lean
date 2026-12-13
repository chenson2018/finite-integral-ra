/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Window
public import Mathlib.Data.Fin.VecNotation

/-! # Blue paths in both directions across every red edge do not suffice -/

@[expose] public section
namespace RACatalog.S0N2.RA79.ReturnedExample

/-- The label on each ordered pair of points in the nine-point example. -/
def label : Fin 9 → Fin 9 → ℕ :=
  ![![0,4,1,4,4,4,1,3,1],
    ![3,0,2,1,4,2,3,3,1],
    ![2,1,0,3,3,3,4,4,3],
    ![3,2,4,0,3,3,4,1,4],
    ![3,3,4,4,0,4,2,1,4],
    ![3,1,4,4,3,0,4,1,4],
    ![2,4,3,3,1,3,0,4,3],
    ![4,4,3,2,2,2,3,0,3],
    ![2,2,4,3,3,3,4,4,0]]

theorem pairs : ∀ x y, label x y < code.k ∧ (label x y = 0 ↔ x = y) ∧
    label y x = code.conv (label x y) := by decide +kernel

theorem triangles : ∀ x y z, code.cyc (label x z) (label z y) (label x y) = true := by
  decide +kernel

theorem paths : ∀ x y, Red (label x y) → ∃ z, label x z = 3 ∧ label z y = 3 := by
  unfold Red
  decide +kernel

/-- Even preserving just the displayed entries used by the two paths is impossible. -/
theorem omitted {X : Type*} (M : code.Rep X) (p : Fin 9 → X)
    (e : ∀ i j, M.L (p i) (p j) = label i j) : False := by
  have h : Window M 3 (p 0) (p 1) 1 2 :=
    ⟨p 6,p 2,p 5,e 1 6,e 6 2,e 2 5,e 5 0,e 0 6,e 0 2,e 1 2,e 1 5⟩
  have j : Window M 3 (p 0) (p 1) 1 1 :=
    ⟨p 6,p 8,p 3,e 1 6,e 6 8,e 8 3,e 3 0,e 0 6,e 0 8,e 1 8,e 1 3⟩
  exact absurd (Window.unique (.inl rfl) (show M.L (p 1) (p 0) = 3 from e 1 0)
    (.inl rfl) (.inr rfl) (.inl rfl) h j) (by decide)

end RACatalog.S0N2.RA79.ReturnedExample
