/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CheckedPaths
public import Solution.Theory.RA79.PathPairUnique
public import Solution.Theory.RA79.LongCells
public import Solution.Theory.RA79.MoreShortCells

/-! # Every connected component of the crossing graph is a single edge -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion

theorem all_single {X : Type*} [Nonempty X] (M : code.Rep X) {b : ℕ}
    (k : Blue b) (c : Part M b) : Single c := by
  by_contra big
  have only (t : Part M b) (u : ¬ Single t) : t = c := large_unique k u big
  obtain ⟨m,p,A,h⟩ := one_path k big only
  have lim := A.upperSix k
  apply A.no_short_cells k only (n := Nat.card {t : Part M b // Single t}) rfl
  unfold OnePath at h
  omega

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
