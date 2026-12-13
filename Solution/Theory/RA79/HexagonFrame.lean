/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonColours
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# A six-cycle with an external pair

The first six probes are the three high and then the three low vertices
of the cycle. Probes six and seven are a separated pair off the cycle.
Only the high member is assumed to miss the opposite cycle vertices.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ}

structure Frame {X : Type*} (M : code.Rep X) (b d : ℕ) where
  H : Fin 3 → Ultrafilter X
  L : Fin 3 → Ultrafilter X
  P : Ultrafilter X
  Q : Ultrafilter X
  S : Ultrafilter X
  cycle : Hexagon M b H L
  signs : Signs M H L d
  pair : Separates M P Q S b
  start : first M P (H 0) = d
  outside : ∀ i, first M P (L i) = 7 - b

namespace Frame

def point (F : Frame M b d) : Fin 8 → Ultrafilter X :=
  ![F.H 0,F.H 1,F.H 2,F.L 0,F.L 1,F.L 2,F.P,F.Q]

def value (b d : ℕ) : Fin 8 → Fin 6 → ℕ :=
  let f := 3 - d
  let a := 7 - b
  ![![b,f,d,d,a,f], ![b,b,b,f,d,a], ![b,d,b,a,f,d],
    ![f,d,b,a,a,d], ![b,f,d,d,a,f], ![d,b,f,a,a,a],
    ![d,b,f,a,a,a], ![b,b,b,f,d,a]]

def side (b : ℕ) : Fin 8 → ℕ :=
  ![b,b,b,7-b,7-b,7-b,b,7-b]

def row (F : Frame M b d) (U : Ultrafilter X) (i : Fin 8) :=
  ∀ j : Fin 6, first M U (F.point (Fin.castLE (by decide) j)) = value b d i j

def cell (F : Frame M b d) (i : Fin 8) :=
  {U | AtEnd M (side b i) U ∧ F.row U i}

structure Normal (F : Frame M b d) : Prop where
  rows : ∀ i, F.row (F.point i) i
  high : first M (F.H 1) F.P ≠ b
  low : first M (F.L 2) F.Q ≠ 7 - b

def turn (F : Frame M b d) (r : Red d) (h : first M F.P (F.H 2) = 3 - d) :
    Frame M b (3 - d) where
  H i := F.H (-(1 + i))
  L i := F.L (-(1 + i) - 1)
  P := F.P
  Q := F.Q
  S := F.S
  cycle := F.cycle.reflect.rotate 1
  signs := (F.signs.reflect r).rotate 1
  pair := F.pair
  start := h
  outside _ := F.outside _

theorem endPoint (F : Frame M b d) (i : Fin 8) : AtEnd M (side b i) (F.point i) := by
  fin_cases i
  · exact F.cycle.high 0
  · exact F.cycle.high 1
  · exact F.cycle.high 2
  · exact F.cycle.low 0
  · exact F.cycle.low 1
  · exact F.cycle.low 2
  · exact F.pair.hi
  exact F.pair.lo

theorem Normal.self {F : Frame M b d} (t : F.Normal) (i : Fin 8) :
    F.point i ∈ F.cell i := ⟨F.endPoint i,t.rows i⟩

end Frame
end RACatalog.S0N2.RA79.PairSamples.Hexagon
