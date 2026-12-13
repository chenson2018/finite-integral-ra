/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MissedConflict
public import Solution.Theory.RA79.MissedRealize
public import Solution.Theory.RA79.ManyReciprocal
public import Solution.Theory.RA79.RootOrMixed

/-! # Forcing arbitrarily many roots on one infinite half-graph -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra PageCover PageCover.Vertex Deletion
variable {X : Type*} {M : code.Rep X}

theorem PageCover.Probe.MissedTable.impossible {x y m : Probe M} {b : ℕ}
    (t : Probe.MissedTable x y m b) (nr : ¬ ManyRootExtension M) : False := by
  obtain ⟨w⟩ := t.witnesses
  exact (Probe.Exclusion.realize t w nr).impossible

theorem PageCover.Vertex.noMissedMiddle (nr : ¬ ManyRootExtension M) : ¬ MissedMiddle M := by
  intro h
  obtain ⟨_,_,_,_,t⟩ := Probe.missedTable nr h
  exact t.impossible nr

/-- Exclude both sources of the mixed alternative. -/
theorem forcedManyRoots [Nonempty X] (M : code.Rep X) : ManyRootExtension M := by
  by_contra nr
  exact ((manyOrEndPattern M).resolve_left nr).elim
    (noManyOpposite nr) (noMissedMiddle nr)

theorem forcedRoot [Nonempty X] (M : code.Rep X) : RootInExtension M :=
  (forcedManyRoots M).single

theorem catalogManyRoots {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    ManyRootExtension (sound.repOfNetwork sat) := by
  let : Nonempty X := ⟨root⟩
  exact forcedManyRoots _

theorem catalogRoot {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    RootInExtension (sound.repOfNetwork sat) := by
  let : Nonempty X := ⟨root⟩
  exact forcedRoot _

theorem representable_iff_anchoredHalf :
    Representable (ComplexAlgebra ra79) ↔
      ∃ (Y : Type) (_ : Nonempty Y) (R : code.Rep Y), AnchoredHalf R := by
  rw [sound.representable_iff]
  constructor
  · rintro ⟨X,h,⟨M⟩⟩
    obtain ⟨Y,R,e,_,_,_,g⟩ := forcedRoot M
    exact ⟨Y,⟨e (Classical.choice h)⟩,R,g⟩
  rintro ⟨Y,h,R,_⟩
  exact ⟨Y,h,⟨R⟩⟩

end RACatalog.S0N2.RA79
