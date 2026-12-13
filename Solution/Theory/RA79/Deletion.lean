/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Separator
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Finset
/-! # Red and blue directions and their converses -/
@[expose] public section
namespace RACatalog.S0N2.RA79.Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {x y : X}

abbrev Blue (b : ℕ) := b = 3 ∨ b = 4

theorem br (h : Blue b) : Blue (7-b) := by unfold Blue at *; omega
theorem rr (h : Red d) : Red (3-d) := by unfold Red at *; omega
theorem bd (h : Blue b) : 7-(7-b) = b := by unfold Blue at *; omega
theorem rd (h : Red d) : 3-(3-d) = d := by unfold Red at *; omega
theorem rb (h : Red d) (k : Blue b) : d ≠ b := by unfold Blue at *; unfold Red at *; omega

theorem rev (r : Red d) (e : M.L x y = d) : M.L y x = 3-d := by
  rw [M.L_conv sound.lawful x y,e]
  rcases r with rfl|rfl <;> rfl

end RACatalog.S0N2.RA79.Deletion
