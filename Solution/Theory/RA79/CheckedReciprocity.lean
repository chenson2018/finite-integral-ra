/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CheckedPartners
public import Solution.Theory.RA79.CheckedHidden
public import Solution.Theory.RA79.TransferMarks
public import Solution.Theory.RA79.TransferTable
public import Solution.Theory.RA79.TransferStep
public import Solution.Theory.RA79.ParallelTarget
public import Solution.Theory.RA79.NextBlue
public import Solution.Theory.RA79.NextOther
public import Solution.Theory.RA79.ReturnConflict0
public import Solution.Theory.RA79.ReturnConflict1
public import Solution.Theory.RA79.OneWayForced
public import Solution.Theory.RA79.OneWayNegative
public import Solution.Theory.RA79.OneWayPositive
public import Solution.Theory.RA79.CrossEquivalence
public import Solution.Theory.RA79.CrossRegions

/-!
# Joint separation and the finite graph theorem

The sole input is a labelled representation of the catalog algebra.
Every finite obstruction needed for this reduction is proved in an
imported module. None of the calculations on paths or forests are used.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion CrossingGraph
variable {X : Type*} (M : code.Rep X) {b : ℕ}

theorem SeparationTests.checked : SeparationTests M where
  marks := transferMarks
  table := transferTable
  transfer := transferStep
  parallelTarget := BlueSides.parallelTarget
  next := by
    intro b d H L W N V J T P S k r u v lw ln nl hn failure j p jt nt jl lj np nj
    by_cases a : first M H J = b
    · exact nextBlue k r u v lw ln nl hn failure j p jt nt jl lj np nj a
    exact nextOther k r u v lw ln nl hn failure j p jt nt jl lj np nj a
  returnSigns := CompanionReturn.returnSigns
  returnHit := CompanionReturn.returnHit

theorem ReciprocityTests.checked : ReciprocityTests M where
  toSeparationTests := SeparationTests.checked M
  toHiddenTests := HiddenTests.checked (PartnerTests.checked M)
    (SeparationTests.checked M).separated
  forced := OneWay.forced
  negative := OneWay.negative
  positive := OneWay.positive

theorem jointSeparation (k : Blue b) : JointSeparation M b :=
  (ReciprocityTests.checked M).jointSeparation k

theorem reciprocity (k : Blue b) {H L : Ultrafilter X} (h : AtEnd M b H)
    (l : AtEnd M (7 - b) L) :
    List.TFAE [
      JointRed M H L,
      Red (first M H L) ∨ Red (first M L H),
      Red (first M H L) ∧ Red (first M L H),
      ∃ W, Escapes W ∧ first M H W = b ∧ first M L W = 7 - b,
      Rectangle M H L] :=
  (jointSeparation M k).equivalences k h l

/-- The graph is finite and has nonempty sides. After one finite test
ordinary points belong to unique classes and adjacency exactly describes
their red comparisons across the two ends. -/
theorem finiteCrossingGraph [Nonempty X] (k : Blue b) :
    Finite (Vertex M b) ∧ Finite (Vertex M (7 - b)) ∧
    Nonempty (Vertex M b) ∧ Nonempty (Vertex M (7 - b)) ∧
    ∃ F : Finset X,
      (∀ x, Extreme M F b x → ∃! v : Vertex M b, x ∈ region v F) ∧
      (∀ y, Extreme M F (7 - b) y → ∃! w : Vertex M (7 - b), y ∈ region w F) ∧
      ∀ (v : Vertex M b) (w : Vertex M (7 - b)),
        ∀ x ∈ region v F, ∀ y ∈ region w F, Red (M.L x y) ↔ adj v w := by
  have s := jointSeparation M k
  have t := s.flip k
  exact ⟨finite k s,finite (br k) t,nonempty M k,nonempty M (br k),
    ((region_cover k s).and ((region_cover (br k) t).and (region_edges k s))).exists⟩

end RACatalog.S0N2.RA79.PairSamples
