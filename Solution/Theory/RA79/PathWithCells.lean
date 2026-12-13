/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathOrdering

/-!
# A path with a list of single-edge components

Number the given path component first, including its possible extra leaf.
For each selected single edge, number the endpoint on the starting side
of the path first and its neighbour next.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion SimpleGraph
variable {X : Type*} {M : code.Rep X} {b s m n : ℕ} {extra : Bool}
  {c : Part M b} {p : ℕ → Node M b}

def cellsSide (s m : ℕ) (extra : Bool) (i : ℕ) :=
  let t := m + extra.toNat
  if i < t then pathSide s m i else directedEnd s (i - t)

def cellsAdj (m : ℕ) (extra : Bool) (i j : ℕ) :=
  let t := m + extra.toNat
  (i < t ∧ j < t ∧ pathAdj m i j) ∨
    (t ≤ i ∧ t ≤ j ∧ (i - t) / 2 = (j - t) / 2 ∧ i ≠ j)

structure PathWithCells (m : ℕ) (extra : Bool) (n : ℕ)
    (V : Fin (m + extra.toNat + 2 * n) → Node M b) (s : ℕ) : Prop where
  blue : Blue s
  sides : ∀ i, side (V i) = cellsSide s m extra i.val
  edges : ∀ i j, (graph M b).Adj (V i) (V j) ↔ cellsAdj m extra i.val j.val
  closed : ∀ i x, (graph M b).Adj (V i) x → ∃ j, V j = x
  injective : Function.Injective V

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
