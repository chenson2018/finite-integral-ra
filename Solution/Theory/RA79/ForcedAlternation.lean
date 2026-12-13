/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndGridConflict
public import Solution.Theory.RA79.EndGridRealize
public import Solution.Theory.RA79.EndPentagon

/-! # Every representation has two interleaved columns at one end -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open EndColumn Cslib.RelationAlgebra
variable {X : Type*}

/-- At one blue end two distinct signed columns can be sampled in
either order with a blue edge. The points distinguishing the columns
belong to the representation itself. -/
theorem forcedInterleaving [Nonempty X] (M : code.Rep X) :
    Interleaving M 3 ∨ Interleaving M 4 := by
  by_contra! n
  obtain ⟨_,r,k,p,g⟩ := realize n.1 n.2
  exact pentagon r k p g Grid.forbidden

theorem forcedAlternation [Nonempty X] (M : code.Rep X) :
    Alternates M 3 ∨ Alternates M 4 :=
  (forcedInterleaving M).imp Interleaving.alternates Interleaving.alternates

theorem catalogAlternation {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    Alternates (sound.repOfNetwork sat) 3 ∨ Alternates (sound.repOfNetwork sat) 4 := by
  let : Nonempty X := ⟨root⟩
  exact forcedAlternation _

theorem representable_iff_interleaving :
    Representable (ComplexAlgebra ra79) ↔
      ∃ (X : Type) (_ : Nonempty X) (M : code.Rep X), Interleaving M 3 ∨ Interleaving M 4 := by
  rw [sound.representable_iff]
  constructor
  · rintro ⟨X,h,⟨M⟩⟩
    exact ⟨X,h,M,forcedInterleaving M⟩
  rintro ⟨X,h,M,_⟩
  exact ⟨X,h,⟨M⟩⟩

end RACatalog.S0N2.RA79
