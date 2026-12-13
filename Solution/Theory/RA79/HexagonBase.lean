/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathRules

/-!
# An induced alternating six-cycle

Indices are taken modulo three. The path starts H₀,L₀,H₁,L₁,H₂,L₂
and closes at H₀. The absent comparison at Hᵢ is therefore Lᵢ₊₁.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion

structure Hexagon {X : Type*} (M : code.Rep X) (b : ℕ) (H L : Fin 3 → Ultrafilter X) :
    Prop where
  high : ∀ i, AtEnd M b (H i)
  low : ∀ i, AtEnd M (7 - b) (L i)
  edges : ∀ i j, JointRed M (H i) (L j) ↔ j ≠ i + 1

namespace Hexagon

structure Signs {X : Type*} (M : code.Rep X) (H L : Fin 3 → Ultrafilter X) (d : ℕ) :
    Prop where
  hl : ∀ i, first M (H i) (L i) = d
  lh : ∀ i, first M (L i) (H i) = 3 - d
  forward : ∀ i, first M (L i) (H (i + 1)) = d
  back : ∀ i, first M (H (i + 1)) (L i) = 3 - d

variable {X : Type*} {M : code.Rep X} {b : ℕ} {H L : Fin 3 → Ultrafilter X}

theorem diagonal (c : Hexagon M b H L) (i : Fin 3) : JointRed M (H i) (L i) :=
  (c.edges i i).mpr ((by decide : ∀ j : Fin 3, j ≠ j + 1) i)

theorem step (c : Hexagon M b H L) (i : Fin 3) : JointRed M (H (i + 1)) (L i) :=
  (c.edges _ i).mpr ((by decide : ∀ j : Fin 3, j ≠ j + 1 + 1) i)

theorem rotate (c : Hexagon M b H L) (i : Fin 3) :
    Hexagon M b (fun j ↦ H (i + j)) (fun j ↦ L (i + j)) := by
  refine ⟨fun j ↦ c.high _,fun j ↦ c.low _,?_⟩
  intro p q
  rw [c.edges]
  exact (by decide : ∀ i p q : Fin 3, (i + q ≠ i + p + 1) ↔ q ≠ p + 1) i p q

theorem swap (c : Hexagon M b H L) (k : Blue b) :
    Hexagon M (7 - b) L (fun j ↦ H (j + 1)) := by
  refine ⟨c.low,fun j ↦ by rw [bd k]; exact c.high _,?_⟩
  intro i j
  have e := (by decide : ∀ i j : Fin 3, (i ≠ j + 1 + 1) ↔ j ≠ i + 1) i j
  exact (Iff.intro JointRed.symm JointRed.symm).trans ((c.edges (j + 1) i).trans e)

end Hexagon
end RACatalog.S0N2.RA79.PairSamples
