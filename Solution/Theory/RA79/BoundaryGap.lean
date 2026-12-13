/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.BoundaryTable
public import Solution.Theory.RA79.MixedReturn

/-!
# Gaps at neighbours of a flat root

Every initial segment of the first chain supplies simultaneous roots
for a half-graph on the other two chains. At each such root the later
points of the third chain violate convexity. If mixed half-graphs are
absent the table itself displays both ends of every gap.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IntervalEdge.BoundaryTable
open Deletion IntervalContacts
variable {X : Type*} {M : code.Rep X} {x : X} {d b c l : ℕ} {U V W : ℕ → X}
    (h : BoundaryTable M x d b c l U V W)
include h

/-- Every later W has a gap at the indicated U. -/
theorem gap (i j : ℕ) (lt : i < j) : ¬ ConvexAt M (U i) d (W j) := by
  intro f
  obtain ⟨a,_,e,_,g,_⟩ := h.strict i j lt
  obtain ⟨p,q,t⟩ := h.diag i
  have r := h.red
  have k := h.blue
  have n : ¬ Red (M.L (W j) (W i)) :=
    fun z ↦ rb (reverseRed M z) h.third (h.chains i j lt).2.2
  have m : ¬ Red (M.L (W j) (V j)) :=
    fun z ↦ rb (reverseRed M z) k (h.diag j).2.1
  have forced := forcedAt f r k (rev r g) p (reverseRed M (e.symm ▸ r)) ⟨_,t,q,n⟩ a m
  have other := (h.chains i j lt).2.1
  have := forced.symm.trans other
  unfold Blue at k
  omega

theorem nonflat (i : ℕ) : ¬ Flat M (U i) :=
  fun f ↦ h.gap i (i + 1) (by omega) (f h.red (rev h.red (h.strict i (i + 1) (by omega)).2.2.2.2.1))

/-- The same two chains work for all roots up through U n. -/
theorem common (n : ℕ) :
    ∃ P Q : ℕ → X, OrderedHalfGraph M P Q d b (7 - b) c ∧
      ∀ i, i ≤ n → ∀ j, M.L (U i) (P j) = d ∧ M.L (Q j) (U i) = d ∧
        ¬ ConvexAt M (U i) d (Q j) := by
  refine ⟨fun j ↦ V (n + 2*j + 1),fun j ↦ W (n + 2*j + 2),⟨h.red,h.blue,br h.blue,h.third,
    fun i j lt ↦ ⟨(h.chains _ _ (by omega)).2.1,(h.chains _ _ (by omega)).2.2⟩,
    fun i j le ↦ (h.strict _ _ (by omega)).2.2.1,
    fun i j lt ↦ (h.strict _ _ (by omega)).2.2.2.1⟩,?_⟩
  intro i le j
  exact ⟨(h.strict _ _ (by omega)).1,(h.strict _ _ (by omega)).2.2.2.2.1,
    h.gap _ _ (by omega)⟩

/-- Both V i and W j lie between V j and W i and are red to one another. -/
theorem explicitGap (no : ¬ MixedHalf M) (i j : ℕ) (lt : i < j) :
    M.L (V j) (V i) = b ∧ M.L (V i) (W i) = b ∧
    M.L (V j) (W j) = b ∧ M.L (W j) (W i) = b ∧ M.L (V i) (W j) = d := by
  obtain ⟨P,Q,t,_⟩ := h.common 0
  have eq : 7 - b = c := by_contra fun ne ↦ no ⟨P,Q,d,b,7 - b,c,t,ne⟩
  have k := h.blue
  exact ⟨(flip M (br k) (h.chains i j lt).2.1).trans (bd k),(h.diag i).2.1,
    (h.diag j).2.1,(flip M (br k) ((h.chains i j lt).2.2.trans eq.symm)).trans (bd k),
    (h.strict i j lt).2.2.1⟩

end RACatalog.S0N2.RA79.IntervalEdge.BoundaryTable
