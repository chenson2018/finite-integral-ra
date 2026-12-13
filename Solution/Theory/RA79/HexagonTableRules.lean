/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonFrame
public import Solution.Theory.RA79.HexagonColours
import Mathlib.Tactic.FinCases

/-! # Clause rules for the two rows at each end and their comparisons -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon.Frame
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d z : ℕ} {F : Frame M b d}

theorem cutH (F : Frame M b d) (k : Blue b) (r : Red d) (i : Fin 3)
    (U V : Ultrafilter X) (a : Red z) :
    first M U (F.H i) = d → first M V (F.H (i + 2)) = 3 - d →
    first M U V = z → False :=
  fun u v w ↦ F.cycle.splitHigh k r F.signs i u v ⟨_,a,orderedJoint w⟩

theorem cutHR (F : Frame M b d) (k : Blue b) (r : Red d) (i : Fin 3)
    (U V : Ultrafilter X) (a : Red z) :
    first M V (F.H i) = d → first M U (F.H (i + 2)) = 3 - d →
    first M U V = z → False :=
  fun u v w ↦ F.cycle.splitHigh k r F.signs i u v (JointRed.symm ⟨_,a,orderedJoint w⟩)

theorem cutL (F : Frame M b d) (k : Blue b) (r : Red d) (i : Fin 3)
    (U V : Ultrafilter X) (a : Red z) :
    first M U (F.L i) = d → first M V (F.L (i + 2)) = 3 - d →
    first M U V = z → False :=
  fun u v w ↦ F.cycle.splitLow k r F.signs i u v ⟨_,a,orderedJoint w⟩

theorem cutLR (F : Frame M b d) (k : Blue b) (r : Red d) (i : Fin 3)
    (U V : Ultrafilter X) (a : Red z) :
    first M V (F.L i) = d → first M U (F.L (i + 2)) = 3 - d →
    first M U V = z → False :=
  fun u v w ↦ F.cycle.splitLow k r F.signs i u v (JointRed.symm ⟨_,a,orderedJoint w⟩)

theorem one8 (i : Fin 8) : i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 →
    i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 → False := by
  fin_cases i <;> simp

theorem one6 (i : Fin 6) : i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → False := by
  fin_cases i <;> simp

theorem inRow {U : Ultrafilter X} {i : Fin 8} (u : F.row U i) (a : Fin 8) (j : Fin 6) :
    i = a → first M U (F.point (Fin.castLE (by decide) j)) ≠ value b d a j → False :=
  fun eq n ↦ n (eq ▸ u j)

theorem inRow6 {U : Ultrafilter X} {i : Fin 6}
    (u : F.row U (Fin.castLE (by decide) i)) (a j : Fin 6) :
    i = a → first M U (F.point (Fin.castLE (by decide) j)) ≠
      value b d (Fin.castLE (by decide) a) j → False :=
  fun eq n ↦ n (eq ▸ u j)

theorem wrong8 {i : Fin 8} (h : side b i = z) (a : Fin 8)
    (n : side b a ≠ z) : i = a → False := fun e ↦ n (e ▸ h)

theorem wrong6 {i : Fin 6} (h : side b (Fin.castLE (by decide) i) = z) (a : Fin 6)
    (n : side b (Fin.castLE (by decide) a) ≠ z) : i = a → False := fun e ↦ n (e ▸ h)

theorem wrongLabel {U V : Ultrafilter X} {i : Fin 8} {j : Fin 6}
    (bad : first M U V ≠ value b d i j) (a : Fin 8) (c : Fin 6) :
    i = a → j = c → first M U V = value b d a c → False := by
  rintro rfl rfl
  exact bad

end RACatalog.S0N2.RA79.PairSamples.Hexagon.Frame
