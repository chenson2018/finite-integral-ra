/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DirectedSquare

/-!
# Opposite vertices of a directed square

Shifting the starting vertex exchanges the two ends. The exclusion
of a distinguishing neighbour then gives equality on both sides.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.DirectedPattern
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {p : Fin 4 → Ultrafilter X}

private theorem shiftLabels (k : Blue b) (r : Red d) :
    ∀ i j : Fin 4, directedLabel b d 4 true (i+1).val (j+1).val =
      directedLabel (7 - b) d 4 true i.val j.val := by
  rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide

theorem shiftSquare (a : DirectedPattern M b d 4 true p) (k : Blue b) (r : Red d) :
    DirectedPattern M (7 - b) d 4 true (fun i ↦ p (i+1)) := by
  have ends : ∀ i : Fin 4, directedEnd b (i+1).val = directedEnd (7 - b) i.val := by
    rcases k with rfl|rfl <;> decide
  have diff : ∀ i j : Fin 4, i.val % 2 ≠ j.val % 2 → (i+1).val % 2 ≠ (j+1).val % 2 := by
    decide
  constructor
  · intro i
    rw [← ends]
    exact a.ends _
  intro i j u
  exact (a.labels _ _ (diff i j u)).trans (shiftLabels k r i j)

theorem squareSubset (a : DirectedPattern M b d 4 true p)
    (sep : JointSeparation M b) (k : Blue b) (r : Red d) :
    neighbours M b (p 0) ⊆ neighbours M b (p 2) := by
  rintro Q ⟨q,j⟩
  obtain ⟨_,_,h,l⟩ := sep _ _ (a.ends 0) q j
  exact ⟨q,_,a.square sep k r q (betweenHits k (a.ends 0) q h l).1,separate M (p 2) Q⟩

theorem squareEqual (a : DirectedPattern M b d 4 true p)
    (sep : JointSeparation M b) (k : Blue b) (r : Red d) :
    neighbours M b (p 0) = neighbours M b (p 2) := by
  have t := (a.shiftSquare k r).shiftSquare (br k) r
  rw [bd k] at t
  exact Set.Subset.antisymm (a.squareSubset sep k r) (t.squareSubset sep k r)

theorem squareEnds (a : DirectedPattern M b d 4 true p)
    (sep : JointSeparation M b) (k : Blue b) (r : Red d) :
    neighbours M b (p 0) = neighbours M b (p 2) ∧
    neighbours M (7 - b) (p 1) = neighbours M (7 - b) (p 3) :=
  ⟨a.squareEqual sep k r,(a.shiftSquare k r).squareEqual (sep.flip k) (br k) r⟩

end RACatalog.S0N2.RA79.PairSamples.DirectedPattern
