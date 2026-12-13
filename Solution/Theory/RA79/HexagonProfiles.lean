/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CheckLabels
public import Mathlib.Data.Fin.VecNotation

/-!
# Five coordinates of the ordinary six-cycle profiles

Rows are the distinct projections to coordinates 0 through 4 of the first
table in `high_triangles/rectangle/hexfinish.py`, sorted as Python tuples of
tuples of signed integers. Bits 0 through 3 encode positive red, negative
red, forward blue and reverse blue in the chosen orientation.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon

def mask : Fin 18 → Fin 5 → ℕ := ![
  ![2,1,4,8,8],
  ![2,1,4,8,2],
  ![2,5,4,8,8],
  ![2,5,4,8,2],
  ![2,4,4,8,2],
  ![2,4,4,8,3],
  ![6,4,4,8,3],
  ![1,4,2,8,8],
  ![1,4,2,2,1],
  ![1,4,2,10,1],
  ![1,4,6,2,1],
  ![1,4,6,10,1],
  ![3,4,4,8,2],
  ![3,4,4,8,10],
  ![3,4,4,8,3],
  ![4,2,1,1,8],
  ![4,1,4,8,2],
  ![4,4,4,2,1]]

def profile (t : Fin 18) (i : Fin 5) (a : Fin 4) : Prop :=
  (mask t i).testBit a.val = true

instance (t : Fin 18) (i : Fin 5) (a : Fin 4) : Decidable (profile t i a) := by
  unfold profile
  infer_instance

end RACatalog.S0N2.RA79.PairSamples.Hexagon
