/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DirectedSquareEnds
public import Solution.Theory.RA79.DirectedCycle8
public import Solution.Theory.RA79.DirectedCycle10
public import Solution.Theory.RA79.DirectedPath11

/-!
# Excluding chordless directed cycles of even length at least eight

The first eleven vertices of a longer cycle or path form a directed
path with no chords. This includes both twelve-vertex tests.

The square and eight-cycle proofs use the certificates of
`high_triangles/parallel/cycles/check.py`. The eleven-vertex proof uses
overlap and red witnesses on the two blue sides of each return.
For ten vertices we test one ordinary point and its four signed
targets directly. The five permitted rows give `PentagonLabels`.

From `high_triangles/lean` run `python3 -B directed.py` and
`python3 -B directed_ten.py` to regenerate all four certificates in
Lean. The optional `lake env python3 -B directed_search.py` regenerates
the hints for the two additional tests. Only the Lean files are
needed for `lake build Solution.Theory.RA79.DirectedCycles`.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.DirectedPattern
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d n : ℕ}

theorem pathPrefix {p : Fin n → Ultrafilter X} {cycle : Bool}
    (a : DirectedPattern M b d n cycle p) (size : 11 ≤ n)
    (long : cycle = true → 11 < n) :
    DirectedPattern M b d 11 false (fun i ↦ p (i.castLE size)) := by
  refine ⟨fun i ↦ a.ends _,fun i j diff ↦ ?_⟩
  have t := a.labels (i.castLE size) (j.castLE size) diff
  refine t.trans ?_
  change directedLabel b d n cycle i.val j.val = _
  unfold directedLabel
  have hi : ¬ (cycle = true ∧ i.val + 1 = n ∧ j.val = 0) := by
    rintro ⟨c,e,_⟩
    have := long c
    omega
  have hj : ¬ (cycle = true ∧ j.val + 1 = n ∧ i.val = 0) := by
    rintro ⟨c,e,_⟩
    have := long c
    omega
  simp only [hi,hj,Bool.false_eq_true,false_and,or_false]

theorem noLongPath (sep : JointSeparation M b) (k : Blue b) (r : Red d)
    {p : Fin n → Ultrafilter X} (a : DirectedPattern M b d n false p)
    (size : 11 ≤ n) : False :=
  (a.pathPrefix size (by simp)).path11 sep k r

theorem path12 (sep : JointSeparation M b) (k : Blue b) (r : Red d)
    {p : Fin 12 → Ultrafilter X} (a : DirectedPattern M b d 12 false p) : False :=
  a.noLongPath sep k r (by decide)

theorem cycle12 (sep : JointSeparation M b) (k : Blue b) (r : Red d)
    {p : Fin 12 → Ultrafilter X} (a : DirectedPattern M b d 12 true p) : False :=
  (a.pathPrefix (by decide) (by decide)).path11 sep k r

theorem noLong (sep : JointSeparation M b) (k : Blue b) (r : Red d)
    {p : Fin n → Ultrafilter X} (a : DirectedPattern M b d n true p)
    (even : n % 2 = 0) (size : 8 ≤ n) : False := by
  have cases : n = 8 ∨ n = 10 ∨ 11 < n := by omega
  rcases cases with rfl|rfl|long
  · exact a.cycle8 sep k r
  · exact a.cycle10 sep k r
  exact (a.pathPrefix long.le (fun _ ↦ long)).path11 sep k r

end RACatalog.S0N2.RA79.PairSamples.DirectedPattern
