/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossTable
public import Solution.Theory.RA79.ClauseRules

/-!
# Directed paths and cycles of opposite-end samples

At even indices take the end b, and at odd indices the opposite end.
Consecutive samples have ordered labels d forwards and 3 − d backwards.
All other opposite-end comparisons are blue. Same-end entries are free.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L : Ultrafilter X}

def directedEnd (b i : ℕ) := if i % 2 = 0 then b else 7 - b

def directedLabel (b d n : ℕ) (cycle : Bool) (i j : ℕ) :=
  if i + 1 = j ∨ (cycle = true ∧ i + 1 = n ∧ j = 0) then d
  else if j + 1 = i ∨ (cycle = true ∧ j + 1 = n ∧ i = 0) then 3 - d
  else directedEnd b j

structure DirectedPattern (M : code.Rep X) (b d n : ℕ) (cycle : Bool)
    (p : Fin n → Ultrafilter X) : Prop where
  ends : ∀ i, AtEnd M (directedEnd b i.val) (p i)
  labels : ∀ i j, i.val % 2 ≠ j.val % 2 →
    first M (p i) (p j) = directedLabel b d n cycle i.val j.val

namespace DirectedPattern

theorem edge (sep : JointSeparation M b) (k : Blue b) (r : Red d)
    (hi : AtEnd M b H) (lo : AtEnd M (7 - b) L) (e : first M H L = d) :
    ∃ W, Arch M H L W b d ∧ first M H W = b ∧ first M L W = 7 - b := by
  obtain ⟨W,_,h,l⟩ := sep H L hi lo ⟨d,r,orderedJoint e⟩
  have j := (orderedJoint l).revBlue (br k)
  rw [bd k] at j
  exact ⟨W,⟨hi,lo,orderedJoint e,orderedJoint h,j⟩,h,l⟩

end DirectedPattern
end RACatalog.S0N2.RA79.PairSamples
