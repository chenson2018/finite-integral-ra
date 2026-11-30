/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Strategy

/-!
# Representations from refinements

Some representable algebras have no local strategy, because their atoms do not carry enough
information to extend a network. Such an algebra can still be represented through a *refinement*:
an atom structure with more atoms and a map `π` of its atoms onto the atoms of the algebra, such
that relabelling a network of the refinement along `π` gives a network of the algebra.
`CycleCode.checkQuotient` decides this condition on `π`, and
`IntegralAtom.representable_of_refinement` concludes that the algebra is representable when the
refinement has a local strategy.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace CycleCode

/-- Check that `π` maps the atoms of `B` onto the atoms of `C` so that networks of `B` become
networks of `C`: it preserves the identity atom and cycles, and every cycle of `C` on the image of
an atom `r` of `B` is the image of a cycle of `B` on `r`. -/
def checkQuotient (B C : CycleCode) (π : ℕ → ℕ) : Bool :=
  ((List.range B.k).all fun p =>
    decide (π p < C.k) && (decide (π p = 0) == decide (p = 0)) &&
      (List.range B.k).all fun q => (List.range B.k).all fun r =>
        imp (B.cyc p q r) (C.cyc (π p) (π q) (π r))) &&
  (List.range C.k).all fun a => (List.range C.k).all fun b => (List.range B.k).all fun r =>
    imp (C.cyc a b (π r)) <|
      (List.range B.k).any fun p => (List.range B.k).any fun q =>
        decide (π p = a) && decide (π q = b) && B.cyc p q r

/-- Relabelling a network of a refinement gives a network. -/
def Rep.map {B C : CycleCode} {X : Type*} (R : B.Rep X) (π : ℕ → ℕ)
    (h : checkQuotient B C π = true) : C.Rep X :=
  have h₁ (p : ℕ) (hp : p < B.k) : π p < C.k ∧ (π p = 0 ↔ p = 0) ∧
      ∀ q < B.k, ∀ r < B.k, B.cyc p q r = true → C.cyc (π p) (π q) (π r) = true := by
    simp only [checkQuotient, Bool.and_eq_true, List.all_eq_true, List.mem_range, imp_eq_true,
      decide_eq_true_eq, beq_iff_eq, decide_eq_decide] at h
    exact ⟨(h.1 p hp).1.1, (h.1 p hp).1.2, (h.1 p hp).2⟩
  have h₂ (a b r : ℕ) (ha : a < C.k) (hb : b < C.k) (hr : r < B.k)
      (hc : C.cyc a b (π r) = true) :
      ∃ p < B.k, ∃ q < B.k, π p = a ∧ π q = b ∧ B.cyc p q r = true := by
    simp only [checkQuotient, Bool.and_eq_true, List.all_eq_true, List.mem_range, imp_eq_true,
      List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨p, hp, q, hq, ⟨h₁, h₂⟩, h₃⟩ := h.2 a ha b hb r hr hc
    exact ⟨p, hp, q, hq, h₁, h₂, h₃⟩
  { L x y := π (R.L x y)
    lt x y := (h₁ _ (R.lt x y)).1
    eq_zero_iff x y := (h₁ _ (R.lt x y)).2.1.trans (R.eq_zero_iff x y)
    cyc x y z := (h₁ _ (R.lt x z)).2.2 _ (R.lt z y) _ (R.lt x y) (R.cyc x y z)
    wit x y a b ha hb hc := by
      obtain ⟨p, hp, q, hq, rfl, rfl, h⟩ := h₂ a b _ ha hb (R.lt x y) hc
      obtain ⟨z, rfl, rfl⟩ := R.wit x y p q hp hq h
      exact ⟨z, rfl, rfl⟩ }

end CycleCode

namespace IntegralAtom

variable {s n s' n' : ℕ}

/-- The complex algebra of `ofCycles g` is representable when there is a refinement `ofCycles g'`
with a map `π` onto the atoms of `ofCycles g`, given as the list of the codes of its values, that
passes `CycleCode.checkQuotient`, and with a local strategy that passes
`CycleCode.checkStrategy`. -/
theorem representable_of_refinement {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    {g' : Finset (Cycle (Fin s') (Fin n'))}
    (_ : LawfulAtomStructure (ofCycles (g' : Set (Cycle (Fin s') (Fin n')))))
    (π : List ℕ) (t : List (List ℕ))
    (hπ : CycleCode.checkQuotient (cycleCode g') (cycleCode g) (fun x => π.getD x 0) = true)
    (ht : (cycleCode g').checkStrategy
      (CycleCode.pack ((1 + s' + 2 * n') * (1 + s' + 2 * n')) t) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  obtain ⟨X, hX, ⟨R⟩⟩ := CycleCode.exists_rep_of_isStrategy (cycleCodeSound g').lawful
    (CycleCode.isStrategy_of_checkStrategy ht)
  exact (cycleCodeSound g).representable_iff.mpr ⟨X, hX, ⟨R.map _ hπ⟩⟩

/-- The complex algebra of `ofCycles g` is not representable when it has a subalgebra, the complex
algebra of `ofCycles g'`, that is not representable. The list `π` gives, for each atom of
`ofCycles g`, the code of the atom of the subalgebra above it, and must pass
`CycleCode.checkQuotient`. -/
theorem not_representable_of_subalgebra {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    {g' : Finset (Cycle (Fin s') (Fin n'))}
    [LawfulAtomStructure (ofCycles (g' : Set (Cycle (Fin s') (Fin n'))))]
    (h : ¬Representable (ComplexAlgebra (ofCycles (g' : Set (Cycle (Fin s') (Fin n'))))))
    (π : List ℕ)
    (hπ : CycleCode.checkQuotient (cycleCode g) (cycleCode g') (fun x => π.getD x 0) = true) :
    ¬Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  intro hr
  obtain ⟨X, hX, ⟨R⟩⟩ := (cycleCodeSound g).representable_iff.mp hr
  exact h ((cycleCodeSound g').representable_iff.mpr ⟨X, hX, ⟨R.map _ hπ⟩⟩)

end IntegralAtom

end Cslib.RelationAlgebra
