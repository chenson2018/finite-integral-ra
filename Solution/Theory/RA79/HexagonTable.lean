/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonTableNormal
public import Solution.Theory.RA79.HexagonTableHigh
public import Solution.Theory.RA79.HexagonTableLow
public import Solution.Theory.RA79.HexagonTablePairHH
public import Solution.Theory.RA79.HexagonTablePairHL
public import Solution.Theory.RA79.HexagonTablePairLH
public import Solution.Theory.RA79.HexagonTablePairLL
public import Solution.Theory.RA79.HexagonTableOutside
public import Solution.Theory.RA79.HexagonExternal
import Mathlib.Tactic.FinCases

/-!
# Uniform comparisons to the six cycle classes

Class membership is defined by an end and a row of six labels. We do
not require an identification of all the graph components. We may
reverse the sign and reflect the cycle to use just one of the tables.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L : Fin 3 → Ultrafilter X}

theorem normalized (c : Hexagon M b H L) (k : Blue b) :
    ∃ a d, Blue a ∧ Red d ∧ ∃ F : Frame M a d, F.Normal := by
  obtain ⟨a,e,G,J,P,Q,S,u,r,g,s,p,h,m⟩ := c.external k
  let F : Frame M a e := ⟨G,J,P,Q,S,g,s,p,h,m⟩
  rcases F.testNormal u r with t|⟨v,_,w⟩
  · exact ⟨a,e,u,r,F,t⟩
  let R := F.turn r v
  rcases R.testNormal u (rr r) with t|⟨_,z,_⟩
  · exact ⟨a,_,u,rr r,R,t⟩
  have y : first M (F.H 2) (F.H 0) = a := z
  exact (rb (rr r) u (w.symm.trans y)).elim

namespace Frame
variable {F : Frame M b d} (k : Blue b) (r : Red d) (t : F.Normal)
include k r t

theorem Normal.cover : ∀ U, AtEnd M b U ∨ AtEnd M (7 - b) U → ∃ i, U ∈ F.cell i := by
  rintro U (h|h)
  · exact F.testHigh k r t U h
  exact F.testLow k r t U h

theorem Normal.table : ∀ i (j : Fin 6) P Q,
    P ∈ F.cell i → Q ∈ F.cell (Fin.castLE (by decide) j) → first M P Q = value b d i j := by
  have cases (i : Fin 8) : side b i = b ∨ side b i = 7 - b := by
    fin_cases i <;> simp [side]
  intro i j P Q p q
  rcases cases i with a|a <;> rcases cases (Fin.castLE (by decide) j) with z|z
  · exact F.testPairHH k r t i j P Q p q a z
  · exact F.testPairHL k r t i j P Q p q a z
  · exact F.testPairLH k r t i j P Q p q a z
  exact F.testPairLL k r t i j P Q p q a z

theorem Normal.separateExt : ∀ (x : X) P Q, P ∈ F.cell 6 → Q ∈ F.cell 7 →
    Red (first M (pure x) P) → Red (first M (pure x) Q) → False :=
  F.testOutside k r t

end Frame
end RACatalog.S0N2.RA79.PairSamples.Hexagon
