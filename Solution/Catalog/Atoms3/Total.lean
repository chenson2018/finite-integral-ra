/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3
public import Solution.Counts.Atoms3.Total
public import Solution.Catalog.Atoms3.Symm0Nsymm1
public import Solution.Catalog.Atoms3.Symm2Nsymm0

/-!
# The catalog lists every algebra with 3 atoms exactly once
-/

public section

namespace RACatalog.Atoms3

open Cslib Cslib.RelationAlgebra IntegralAtom

theorem cls_bijective : Function.Bijective cls := by
  have : Finite (IsoClass.ofAtoms 3) :=
    Nat.finite_of_card_ne_zero (by rw [IsoClass.card_ofAtoms_three]; decide)
  refine Function.Injective.bijective_of_nat_card_le ?_ (by simp [IsoClass.card_ofAtoms_three])
  rintro (i | i) (j | j) h
  · exact congrArg (fun x => Sum.inl x)
      (S0N1.cls_bijective.1 (IsoClass.sigma_mk_injective 0 1 rfl h))
  · exact absurd (congrArg Sigma.fst h) (show (0 : ℕ) ≠ 2 by decide)
  · exact absurd (congrArg Sigma.fst h) (show (2 : ℕ) ≠ 0 by decide)
  · exact congrArg (fun x => Sum.inr x)
      (S2N0.cls_bijective.1 (IsoClass.sigma_mk_injective 2 0 rfl h))

/-- Every finite integral relation algebra with 3 atoms is isomorphic to the algebras of exactly
one class of the catalog. -/
theorem existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    {s n : ℕ} (hs : (symmetricDiversityAtoms A).ncard = s)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * n) (hk : 1 + s + 2 * n = 3) :
    ∃! i, ∃ (g : Set (Cycle (Fin s) (Fin n))) (h : LawfulAtomStructure (ofCycles g)),
      cls i = ⟨s, ⟨n, hk⟩, ⟦⟨g, h⟩⟧⟩ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) :=
  IsoClass.existsUnique_of_bijective_ofAtoms cls cls_bijective hA hs hn hk

end RACatalog.Atoms3
