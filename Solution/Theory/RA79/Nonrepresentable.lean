/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CheckedMatching
public import Solution.Theory.RA79.Isolated4
public import Solution.Theory.RA79.Isolated5
public import Solution.Theory.RA79.Isolated6

/-!
# Nonrepresentability of 79₈₃

A representation would give a crossing graph made up of four, five or six
isolated edges. Each possible size contradicts the witness requirements.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra PairSamples PairSamples.CrossingGraph Deletion

theorem no_rep {X : Type*} [Nonempty X] (M : code.Rep X) : False := by
  have k : Blue 3 := .inl rfl
  have s := all_single M k
  have := Cell.finite M k
  obtain ⟨lo,hi⟩ := isolated_range k s
  have n : Nat.card (Cell M 3) = 4 ∨ Nat.card (Cell M 3) = 5 ∨ Nat.card (Cell M 3) = 6 := by
    omega
  rcases n with t | t | t
  · exact ShortCell.isolated4 k s (Finite.equivFinOfCardEq t).symm
  · exact ShortCell.isolated5 k s (Finite.equivFinOfCardEq t).symm
  · exact ShortCell.isolated6 k s (Finite.equivFinOfCardEq t).symm

/-- No set, finite or infinite, carries a representation of the catalog algebra 79₈₃. -/
theorem not_representable : ¬ Representable (ComplexAlgebra ra79) := by
  rw [sound.representable_iff]
  rintro ⟨X,h,⟨M⟩⟩
  exact no_rep M

end RACatalog.S0N2.RA79
