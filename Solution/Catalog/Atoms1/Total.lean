/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms1
public import Solution.Counts.Atoms1.Total
public import Solution.Catalog.Atoms1.Symm0Nsymm0

/-!
# The catalog lists every algebra with 1 atom exactly once
-/

public section

namespace RACatalog.Atoms1

open Cslib Cslib.RelationAlgebra IntegralAtom

theorem cls_bijective : Function.Bijective cls := by
  have : Finite (IsoClass.ofAtoms 1) :=
    Nat.finite_of_card_ne_zero (by rw [IsoClass.card_ofAtoms_one]; decide)
  refine Function.Injective.bijective_of_nat_card_le ?_ (by simp [IsoClass.card_ofAtoms_one])
  rintro i j h
  · exact congrArg (fun x => x)
      (S0N0.cls_bijective.1 (IsoClass.sigma_mk_injective 0 0 rfl h))

/-- Every finite integral relation algebra with 1 atom is isomorphic to the algebras of exactly
one class of the catalog. -/
theorem existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    {s n : ℕ} (hs : (symmetricDiversityAtoms A).ncard = s)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * n) (hk : 1 + s + 2 * n = 1) :
    ∃! i, ∃ (g : Set (Cycle (Fin s) (Fin n))) (h : LawfulAtomStructure (ofCycles g)),
      cls i = ⟨s, ⟨n, hk⟩, ⟦⟨g, h⟩⟧⟩ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) :=
  IsoClass.existsUnique_of_bijective_ofAtoms cls cls_bijective hA hs hn hk

end RACatalog.Atoms1
