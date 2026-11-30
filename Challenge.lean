/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralAtomStructure
public import Catalog

public section

namespace Cslib.RelationAlgebra.IntegralAtom.IsoClass

theorem card_ofSymmNsymm_zero_zero : Nat.card (ofSymmNsymm 0 0) = 1 := by
  sorry

theorem card_ofAtoms_one : Nat.card (ofAtoms 1) = 1 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm] using card_ofSymmNsymm_zero_zero

theorem card_ofSymmNsymm_one_zero : Nat.card (ofSymmNsymm 1 0) = 2 := by
  sorry

theorem card_ofAtoms_two : Nat.card (ofAtoms 2) = 2 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm] using card_ofSymmNsymm_one_zero

theorem card_ofSymmNsymm_zero_one : Nat.card (ofSymmNsymm 0 1) = 3 := by
  sorry

theorem card_ofSymmNsymm_two_zero : Nat.card (ofSymmNsymm 2 0) = 7 := by
  sorry

theorem card_ofAtoms_three : Nat.card (ofAtoms 3) = 10 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm, Finset.sum_range_succ] using
    congr($(card_ofSymmNsymm_two_zero) + $(card_ofSymmNsymm_zero_one))

theorem card_ofSymmNsymm_one_one : Nat.card (ofSymmNsymm 1 1) = 37 := by
  sorry

theorem card_ofSymmNsymm_three_zero : Nat.card (ofSymmNsymm 3 0) = 65 := by
  sorry

theorem card_ofAtoms_four : Nat.card (ofAtoms 4) = 102 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm, Finset.sum_range_succ] using
    congr($(card_ofSymmNsymm_three_zero) + $(card_ofSymmNsymm_one_one))

theorem card_ofSymmNsymm_zero_two : Nat.card (ofSymmNsymm 0 2) = 83 := by
  sorry

theorem card_ofSymmNsymm_two_one : Nat.card (ofSymmNsymm 2 1) = 1316 := by
  sorry

theorem card_ofSymmNsymm_four_zero : Nat.card (ofSymmNsymm 4 0) = 3013 := by
  sorry

theorem card_ofAtoms_five : Nat.card (ofAtoms 5) = 4412 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm, Finset.sum_range_succ] using
    congr($(card_ofSymmNsymm_four_zero) + $(card_ofSymmNsymm_two_one) +
      $(card_ofSymmNsymm_zero_two))

theorem card_ofSymmNsymm_one_two : Nat.card (ofSymmNsymm 1 2) = 47965 := by
  sorry

theorem card_ofSymmNsymm_three_one : Nat.card (ofSymmNsymm 3 1) = 988464 := by
  sorry

theorem card_ofSymmNsymm_five_zero : Nat.card (ofSymmNsymm 5 0) = 3849920 := by
  sorry

theorem card_ofAtoms_six : Nat.card (ofAtoms 6) = 4886349 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm, Finset.sum_range_succ] using
    congr($(card_ofSymmNsymm_five_zero) + $(card_ofSymmNsymm_three_one) +
      $(card_ofSymmNsymm_one_two))

theorem card_ofSymmNsymm_zero_three : Nat.card (ofSymmNsymm 0 3) = 4492953 := by
  sorry

theorem card_ofSymmNsymm_two_two : Nat.card (ofSymmNsymm 2 2) = 2186435732 := by
  sorry

theorem card_ofSymmNsymm_four_one : Nat.card (ofSymmNsymm 4 1) = 50265788140 := by
  sorry

theorem card_ofSymmNsymm_six_zero : Nat.card (ofSymmNsymm 6 0) = 292352449486 := by
  sorry

theorem card_ofAtoms_seven : Nat.card (ofAtoms 7) = 344809166311 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm, Finset.sum_range_succ] using
    congr($(card_ofSymmNsymm_six_zero) + $(card_ofSymmNsymm_four_one) +
      $(card_ofSymmNsymm_two_two) + $(card_ofSymmNsymm_zero_three))

end Cslib.RelationAlgebra.IntegralAtom.IsoClass

/-! Every finite integral relation algebra with at most five atoms is isomorphic to the algebras of
exactly one class listed in the catalog: among those of its type, and among those with its number
of atoms. -/

namespace RACatalog

open Cslib Cslib.RelationAlgebra Cslib.RelationAlgebra.IntegralAtom

theorem S0N0.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 0)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 0) :
    ∃! i, ∃ (g : Set (Cycle (Fin 0) (Fin 0))) (h : LawfulAtomStructure (ofCycles g)),
      S0N0.cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem Atoms1.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    {s n : ℕ} (hs : (symmetricDiversityAtoms A).ncard = s)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * n) (hk : 1 + s + 2 * n = 1) :
    ∃! i, ∃ (g : Set (Cycle (Fin s) (Fin n))) (h : LawfulAtomStructure (ofCycles g)),
      Atoms1.cls i = ⟨s, ⟨n, hk⟩, ⟦⟨g, h⟩⟧⟩ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem S1N0.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 1)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 0) :
    ∃! i, ∃ (g : Set (Cycle (Fin 1) (Fin 0))) (h : LawfulAtomStructure (ofCycles g)),
      S1N0.cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem Atoms2.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    {s n : ℕ} (hs : (symmetricDiversityAtoms A).ncard = s)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * n) (hk : 1 + s + 2 * n = 2) :
    ∃! i, ∃ (g : Set (Cycle (Fin s) (Fin n))) (h : LawfulAtomStructure (ofCycles g)),
      Atoms2.cls i = ⟨s, ⟨n, hk⟩, ⟦⟨g, h⟩⟧⟩ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem S0N1.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 0)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 1) :
    ∃! i, ∃ (g : Set (Cycle (Fin 0) (Fin 1))) (h : LawfulAtomStructure (ofCycles g)),
      S0N1.cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem S2N0.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 2)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 0) :
    ∃! i, ∃ (g : Set (Cycle (Fin 2) (Fin 0))) (h : LawfulAtomStructure (ofCycles g)),
      S2N0.cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem Atoms3.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    {s n : ℕ} (hs : (symmetricDiversityAtoms A).ncard = s)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * n) (hk : 1 + s + 2 * n = 3) :
    ∃! i, ∃ (g : Set (Cycle (Fin s) (Fin n))) (h : LawfulAtomStructure (ofCycles g)),
      Atoms3.cls i = ⟨s, ⟨n, hk⟩, ⟦⟨g, h⟩⟧⟩ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem S1N1.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 1)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 1) :
    ∃! i, ∃ (g : Set (Cycle (Fin 1) (Fin 1))) (h : LawfulAtomStructure (ofCycles g)),
      S1N1.cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem S3N0.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 3)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 0) :
    ∃! i, ∃ (g : Set (Cycle (Fin 3) (Fin 0))) (h : LawfulAtomStructure (ofCycles g)),
      S3N0.cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem Atoms4.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    {s n : ℕ} (hs : (symmetricDiversityAtoms A).ncard = s)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * n) (hk : 1 + s + 2 * n = 4) :
    ∃! i, ∃ (g : Set (Cycle (Fin s) (Fin n))) (h : LawfulAtomStructure (ofCycles g)),
      Atoms4.cls i = ⟨s, ⟨n, hk⟩, ⟦⟨g, h⟩⟧⟩ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem S0N2.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 0)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 2) :
    ∃! i, ∃ (g : Set (Cycle (Fin 0) (Fin 2))) (h : LawfulAtomStructure (ofCycles g)),
      S0N2.cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem S2N1.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 2)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 1) :
    ∃! i, ∃ (g : Set (Cycle (Fin 2) (Fin 1))) (h : LawfulAtomStructure (ofCycles g)),
      S2N1.cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem S4N0.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 4)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 0) :
    ∃! i, ∃ (g : Set (Cycle (Fin 4) (Fin 0))) (h : LawfulAtomStructure (ofCycles g)),
      S4N0.cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

theorem Atoms5.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    {s n : ℕ} (hs : (symmetricDiversityAtoms A).ncard = s)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * n) (hk : 1 + s + 2 * n = 5) :
    ∃! i, ∃ (g : Set (Cycle (Fin s) (Fin n))) (h : LawfulAtomStructure (ofCycles g)),
      Atoms5.cls i = ⟨s, ⟨n, hk⟩, ⟦⟨g, h⟩⟧⟩ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

end RACatalog
