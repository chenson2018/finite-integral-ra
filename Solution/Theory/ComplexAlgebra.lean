/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import CslibFrontier.Foundations.RelationAlgebra.AtomStructure

/-!
# Isomorphisms of complex algebras come from bijections of atoms

`Cslib.RelationAlgebra.ComplexAlgebra.congr` turns a bijection between the atoms of two lawful
atom structures that preserves the cycles into an isomorphism of their complex algebras. Here is
the converse, `ComplexAlgebra.exists_equiv_of_relationAlgebraEquiv`: an isomorphism of complex
algebras is induced by such a bijection, which also preserves the converse and the identity atoms.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

variable {α β : Type*}

namespace ComplexAlgebra

theorem singleton_le_mul_iff {A : AtomStructure α} {a b c : α} :
    ({c} : ComplexAlgebra A) ≤ {a} * {b} ↔ (a, b, c) ∈ A.cycles := by
  simp [mem_mul]

theorem singleton_le_one_iff {A : AtomStructure α} {a : α} :
    ({a} : ComplexAlgebra A) ≤ 1 ↔ a ∈ A.id := by
  simp

/-- An isomorphism of complex algebras is induced by an isomorphism of atom structures. -/
theorem exists_equiv_of_relationAlgebraEquiv {A : AtomStructure α} {B : AtomStructure β}
    [LawfulAtomStructure A] [LawfulAtomStructure B]
    (f : RelationAlgebraEquiv (ComplexAlgebra A) (ComplexAlgebra B)) :
    ∃ e : α ≃ β, (∀ a, f {a} = {e a}) ∧ (∀ a, e (A.conv a) = B.conv (e a)) ∧
      (∀ a, e a ∈ B.id ↔ a ∈ A.id) ∧
      (∀ a b c, (e a, e b, e c) ∈ B.cycles ↔ (a, b, c) ∈ A.cycles) := by
  have hf : ∀ a : α, ∃ b : β, f {a} = {b} := fun a =>
    isAtom_iff.mp (f.isAtom_apply_iff.mpr isAtom_singleton)
  have hg : ∀ b : β, ∃ a : α, f.symm {b} = {a} := fun b =>
    isAtom_iff.mp (f.symm.isAtom_apply_iff.mpr isAtom_singleton)
  choose φ hφ using hf
  choose ψ hψ using hg
  have hψφ : ∀ a, ψ (φ a) = a := fun a => (singleton_inj (A := A)).mp <| by
    rw [← hψ, ← hφ, f.symm_apply_apply]
  have hφψ : ∀ b, φ (ψ b) = b := fun b => (singleton_inj (A := B)).mp <| by
    rw [← hφ, ← hψ, f.apply_symm_apply]
  refine ⟨⟨φ, ψ, hψφ, hφψ⟩, hφ, fun a => (singleton_inj (A := B)).mp ?_, fun a => ?_,
    fun a b c => ?_⟩
  · calc ({φ (A.conv a)} : ComplexAlgebra B) = f {A.conv a} := (hφ _).symm
      _ = f (star {a}) := by rw [star_singleton]
      _ = star (f {a}) := map_star f _
      _ = star {φ a} := by rw [hφ]
      _ = {B.conv (φ a)} := star_singleton
  · change φ a ∈ B.id ↔ a ∈ A.id
    rw [← singleton_le_one_iff, ← hφ a, f.apply_le_one_iff, singleton_le_one_iff]
  · change (φ a, φ b, φ c) ∈ B.cycles ↔ (a, b, c) ∈ A.cycles
    rw [← singleton_le_mul_iff, ← hφ a, ← hφ b, ← hφ c, ← map_mul, map_le_map_iff,
      singleton_le_mul_iff]

end ComplexAlgebra

end Cslib.RelationAlgebra
