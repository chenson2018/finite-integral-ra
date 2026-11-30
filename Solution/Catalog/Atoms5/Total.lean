/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5
public import Solution.Counts.Atoms5.Total
public import Solution.Catalog.Atoms5.Symm0Nsymm2
public import Solution.Catalog.Atoms5.Symm2Nsymm1
public import Solution.Catalog.Atoms5.Symm4Nsymm0

/-!
# The catalog lists every algebra with 5 atoms exactly once
-/

public section

namespace RACatalog.Atoms5

open Cslib Cslib.RelationAlgebra IntegralAtom

theorem cls_bijective : Function.Bijective cls := by
  have : Finite (IsoClass.ofAtoms 5) :=
    Nat.finite_of_card_ne_zero (by rw [IsoClass.card_ofAtoms_five]; decide)
  refine Function.Injective.bijective_of_nat_card_le ?_ (by simp [IsoClass.card_ofAtoms_five])
  rintro (i | i | i) (j | j | j) h
  · exact congrArg (fun x => Sum.inl x)
      (S0N2.cls_bijective.1 (IsoClass.sigma_mk_injective 0 2 rfl h))
  · exact absurd (congrArg Sigma.fst h) (show (0 : ℕ) ≠ 2 by decide)
  · exact absurd (congrArg Sigma.fst h) (show (0 : ℕ) ≠ 4 by decide)
  · exact absurd (congrArg Sigma.fst h) (show (2 : ℕ) ≠ 0 by decide)
  · exact congrArg (fun x => Sum.inr (Sum.inl x))
      (S2N1.cls_bijective.1 (IsoClass.sigma_mk_injective 2 1 rfl h))
  · exact absurd (congrArg Sigma.fst h) (show (2 : ℕ) ≠ 4 by decide)
  · exact absurd (congrArg Sigma.fst h) (show (4 : ℕ) ≠ 0 by decide)
  · exact absurd (congrArg Sigma.fst h) (show (4 : ℕ) ≠ 2 by decide)
  · exact congrArg (fun x => Sum.inr (Sum.inr x))
      (S4N0.cls_bijective.1 (IsoClass.sigma_mk_injective 4 0 rfl h))

/-- Every finite integral relation algebra with 5 atoms is isomorphic to the algebras of exactly
one class of the catalog. -/
theorem existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    {s n : ℕ} (hs : (symmetricDiversityAtoms A).ncard = s)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * n) (hk : 1 + s + 2 * n = 5) :
    ∃! i, ∃ (g : Set (Cycle (Fin s) (Fin n))) (h : LawfulAtomStructure (ofCycles g)),
      cls i = ⟨s, ⟨n, hk⟩, ⟦⟨g, h⟩⟧⟩ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) :=
  IsoClass.existsUnique_of_bijective_ofAtoms cls cls_bijective hA hs hn hk

end RACatalog.Atoms5
