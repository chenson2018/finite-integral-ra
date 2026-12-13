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

/-! # Joint separation from the witness requirements -/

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

end RACatalog.S0N2.RA79.PairSamples
