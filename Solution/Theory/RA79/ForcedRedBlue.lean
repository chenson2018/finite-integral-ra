/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedNoFour
public import Solution.Theory.RA79.UnsignedAlternation

/-! # A single vertex sees red and blue alternating forever -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open UnsignedEnd Cslib.RelationAlgebra
variable {X : Type*}

/-- At one end the supports themselves differ. They admit blue contact
in both sampling orders. -/
theorem forcedUnsignedInterleaving [Nonempty X] (M : code.Rep X) :
    Interleaving M 3 ∨ Interleaving M 4 := by
  by_contra! n
  let := finite (.inl rfl) n.1
  let := finite (.inr rfl) n.2
  let := Fintype.ofFinite (Index M 3)
  let := Fintype.ofFinite (Index M 4)
  obtain ⟨high,low⟩ := sizeFour n.1 n.2
  exact noFour n.1 n.2 high low

theorem forcedRedBlue [Nonempty X] (M : code.Rep X) :
    RedBlueAlternation M 3 ∨ RedBlueAlternation M 4 :=
  (forcedUnsignedInterleaving M).imp Interleaving.alternates Interleaving.alternates

theorem catalogRedBlue {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    RedBlueAlternation (sound.repOfNetwork sat) 3 ∨
    RedBlueAlternation (sound.repOfNetwork sat) 4 := by
  let : Nonempty X := ⟨root⟩
  exact forcedRedBlue _

theorem representable_iff_redBlue :
    Representable (ComplexAlgebra ra79) ↔
      ∃ (X : Type) (_ : Nonempty X) (M : code.Rep X),
        RedBlueAlternation M 3 ∨ RedBlueAlternation M 4 := by
  rw [sound.representable_iff]
  constructor
  · rintro ⟨X,h,⟨M⟩⟩
    exact ⟨X,h,M,forcedRedBlue M⟩
  rintro ⟨X,h,M,_⟩
  exact ⟨X,h,⟨M⟩⟩

end RACatalog.S0N2.RA79
