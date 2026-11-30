/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.CycleCode

/-!
# Representations of extensions

The extension `A[B]` of two integral atom structures, in the sense of Comer, has the diversity
atoms of `A` and of `B`. Its cycles are those of `A`, those of `B`, and the cycles `(a, b, b)` with
`a` a diversity atom of `A` and `b` a diversity atom of `B`, so that `a ; b = b`.

Representations of `A` on `X` and of `B` on `Y` give a representation of `A[B]` on `X × Y`: two
points with different second coordinates are labelled as these are in `Y`, and two points with the
same second coordinate are labelled as their first coordinates are in `X`.

* `CycleCode.IsExtension A B C ia ib` says that the code `C` is the extension of `A` by `B`, where
  `ia` and `ib` give the atom of `C` of each atom of `A` and of `B`. It is decidable.
* `CycleCode.Rep.extension` is the representation on the product.
* `IntegralAtom.representable_of_extension` is the resulting criterion for `ofCycles`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace CycleCode

/-- The code `C` is the extension of the code `A` by the code `B`: `ia` and `ib` map the atoms of
`A` and of `B` to those of `C`, every atom of `C` is the image of an atom of `A` or of a diversity
atom of `B`, and the cycles of `C` are those of `A`, those of `B`, and the cycles `(a, b, b)` and
their transforms, for `a` an atom of `A` and `b` a diversity atom of `B`. -/
def IsExtension (A B C : CycleCode) (ia ib : ℕ → ℕ) : Prop :=
  (∀ a < A.k, ia a < C.k ∧ (ia a = 0 ↔ a = 0) ∧
    (∃ a' < A.k, A.cyc a a' 0 = true) ∧ ∃ a' < A.k, A.cyc a' a 0 = true) ∧
  (∀ b < B.k, ib b < C.k ∧ (ib b = 0 ↔ b = 0)) ∧
  (∀ c < C.k, (∃ a < A.k, ia a = c) ∨ ∃ b < B.k, b ≠ 0 ∧ ib b = c) ∧
  (∀ a₁ < A.k, ∀ a₂ < A.k, ∀ a₃ < A.k, C.cyc (ia a₁) (ia a₂) (ia a₃) = A.cyc a₁ a₂ a₃) ∧
  (∀ b₁ < B.k, ∀ b₂ < B.k, ∀ b₃ < B.k, b₁ = 0 ∨ b₂ = 0 ∨ b₃ = 0 ∨
    C.cyc (ib b₁) (ib b₂) (ib b₃) = B.cyc b₁ b₂ b₃) ∧
  (∀ a < A.k, ∀ b < B.k, ∀ b' < B.k, b = 0 ∨ b' = 0 ∨
    C.cyc (ia a) (ib b) (ib b') = decide (b = b') ∧
    C.cyc (ib b) (ia a) (ib b') = decide (b = b') ∧
    C.cyc (ib b) (ib b') (ia a) = B.cyc b b' 0) ∧
  ∀ a < A.k, ∀ a' < A.k, ∀ b < B.k, b = 0 ∨
    C.cyc (ia a) (ia a') (ib b) = false ∧
    C.cyc (ia a) (ib b) (ia a') = false ∧
    C.cyc (ib b) (ia a) (ia a') = false

private theorem ite_pos' {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp only [h, ↓reduceIte]

private theorem ite_neg' {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp only [h, ↓reduceIte]

instance (A B C : CycleCode) (ia ib : ℕ → ℕ) : Decidable (IsExtension A B C ia ib) := by
  unfold IsExtension
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

open Classical in
/-- The representation of an extension on the product of the sets of representations of its two
parts. -/
noncomputable def Rep.extension {A B C : CycleCode} {X Y : Type*} (RA : A.Rep X) (RB : B.Rep Y)
    {ia ib : ℕ → ℕ} (h : IsExtension A B C ia ib) : C.Rep (X × Y) where
  L p q := if p.2 = q.2 then ia (RA.L p.1 q.1) else ib (RB.L p.2 q.2)
  lt p q := by
    by_cases hy : p.2 = q.2
    · simpa [hy] using (h.1 _ (RA.lt p.1 q.1)).1
    · simpa [hy] using (h.2.1 _ (RB.lt p.2 q.2)).1
  eq_zero_iff p q := by
    by_cases hy : p.2 = q.2
    · rw [ite_pos' hy, (h.1 _ (RA.lt p.1 q.1)).2.1, RA.eq_zero_iff]
      exact ⟨fun hx => Prod.ext hx hy, fun hpq => congrArg Prod.fst hpq⟩
    · rw [ite_neg' hy, (h.2.1 _ (RB.lt p.2 q.2)).2, RB.eq_zero_iff]
      exact ⟨fun hy' => absurd hy' hy, fun hpq => absurd (congrArg Prod.snd hpq) hy⟩
  cyc p q z := by
    obtain ⟨-, -, -, hA, hB₀, hAB₀, -⟩ := h
    have hB (b₁) (h₁ : b₁ < B.k) (b₂) (h₂ : b₂ < B.k) (b₃) (h₃ : b₃ < B.k) (n₁ : b₁ ≠ 0)
        (n₂ : b₂ ≠ 0) (n₃ : b₃ ≠ 0) :=
      (((hB₀ b₁ h₁ b₂ h₂ b₃ h₃).resolve_left n₁).resolve_left n₂).resolve_left n₃
    have hAB (a) (ha : a < A.k) (b) (hb : b < B.k) (b') (hb' : b' < B.k) (n₁ : b ≠ 0)
        (n₂ : b' ≠ 0) :=
      ((hAB₀ a ha b hb b' hb').resolve_left n₁).resolve_left n₂
    have nz {y y' : Y} (hne : y ≠ y') : RB.L y y' ≠ 0 := fun h0 => hne ((RB.eq_zero_iff _ _).mp h0)
    by_cases hpz : p.2 = z.2 <;> by_cases hzq : z.2 = q.2
    · have hpq : p.2 = q.2 := hpz.trans hzq
      rw [ite_pos' hpz, ite_pos' hzq, ite_pos' hpq, hA _ (RA.lt _ _) _ (RA.lt _ _) _ (RA.lt _ _)]
      exact RA.cyc _ _ _
    · have hpq : p.2 ≠ q.2 := fun hpq => hzq (hpz.symm.trans hpq)
      rw [ite_pos' hpz, ite_neg' hzq, ite_neg' hpq, ← hpz,
        (hAB _ (RA.lt _ _) _ (RB.lt _ _) _ (RB.lt _ _) (nz hpq) (nz hpq)).1]
      simp
    · have hpq : p.2 ≠ q.2 := fun hpq => hpz (hpq.trans hzq.symm)
      rw [ite_neg' hpz, ite_pos' hzq, ite_neg' hpq, hzq,
        (hAB _ (RA.lt _ _) _ (RB.lt _ _) _ (RB.lt _ _) (nz hpq) (nz hpq)).2.1]
      simp
    · by_cases hpq : p.2 = q.2
      · rw [ite_neg' hpz, ite_neg' hzq, ite_pos' hpq,
          (hAB _ (RA.lt _ _) _ (RB.lt _ _) _ (RB.lt _ _) (nz hpz) (nz hzq)).2.2]
        have := RB.cyc p.2 q.2 z.2
        rwa [(RB.eq_zero_iff _ _).mpr hpq] at this
      · rw [ite_neg' hpz, ite_neg' hzq, ite_neg' hpq,
          hB _ (RB.lt _ _) _ (RB.lt _ _) _ (RB.lt _ _) (nz hpz) (nz hzq) (nz hpq)]
        exact RB.cyc _ _ _
  wit p q c d hc hd hcyc := by
    obtain ⟨hia, -, hsurj, hA, hB₀, hAB₀, hmix₀⟩ := h
    have hB (b₁) (h₁ : b₁ < B.k) (b₂) (h₂ : b₂ < B.k) (b₃) (h₃ : b₃ < B.k) (n₁ : b₁ ≠ 0)
        (n₂ : b₂ ≠ 0) (n₃ : b₃ ≠ 0) :=
      (((hB₀ b₁ h₁ b₂ h₂ b₃ h₃).resolve_left n₁).resolve_left n₂).resolve_left n₃
    have hAB (a) (ha : a < A.k) (b) (hb : b < B.k) (b') (hb' : b' < B.k) (n₁ : b ≠ 0)
        (n₂ : b' ≠ 0) :=
      ((hAB₀ a ha b hb b' hb').resolve_left n₁).resolve_left n₂
    have hmix (a) (ha : a < A.k) (a') (ha' : a' < A.k) (b) (hb : b < B.k) (n : b ≠ 0) :=
      (hmix₀ a ha a' ha' b hb).resolve_left n
    have nz {y y' : Y} (hne : y ≠ y') : RB.L y y' ≠ 0 := fun h0 => hne ((RB.eq_zero_iff _ _).mp h0)
    have ne_of {y y' : Y} (h0 : RB.L y y' ≠ 0) : y ≠ y' :=
      fun he => h0 ((RB.eq_zero_iff _ _).mpr he)
    by_cases hpq : p.2 = q.2
    · rw [ite_pos' hpq] at hcyc
      rcases hsurj c hc with ⟨a, ha, rfl⟩ | ⟨b, hb, hb0, rfl⟩ <;>
        rcases hsurj d hd with ⟨a', ha', rfl⟩ | ⟨b', hb', hb0', rfl⟩
      · rw [hA _ ha _ ha' _ (RA.lt _ _)] at hcyc
        obtain ⟨x, hx₁, hx₂⟩ := RA.wit _ _ _ _ ha ha' hcyc
        refine ⟨(x, p.2), ?_, ?_⟩
        · rw [ite_pos' rfl, hx₁]
        · rw [ite_pos' hpq, hx₂]
      · rw [(hmix _ ha _ (RA.lt _ _) _ hb' hb0').2.1] at hcyc
        exact absurd hcyc (by simp)
      · rw [(hmix _ ha' _ (RA.lt _ _) _ hb hb0).2.2] at hcyc
        exact absurd hcyc (by simp)
      · rw [(hAB _ (RA.lt _ _) _ hb _ hb' hb0 hb0').2.2] at hcyc
        have hcyc' : B.cyc b b' (RB.L p.2 p.2) = true := by
          rwa [(RB.eq_zero_iff _ _).mpr rfl]
        obtain ⟨y, hy₁, hy₂⟩ := RB.wit _ _ _ _ hb hb' hcyc'
        have hpy : p.2 ≠ y := ne_of (hy₁ ▸ hb0)
        refine ⟨(p.1, y), ?_, ?_⟩
        · rw [ite_neg' hpy, hy₁]
        · rw [ite_neg' (fun he => hpy (hpq.trans he.symm)), ← hpq, hy₂]
    · rw [ite_neg' hpq] at hcyc
      rcases hsurj c hc with ⟨a, ha, rfl⟩ | ⟨b, hb, hb0, rfl⟩ <;>
        rcases hsurj d hd with ⟨a', ha', rfl⟩ | ⟨b', hb', hb0', rfl⟩
      · rw [(hmix _ ha _ ha' _ (RB.lt _ _) (nz hpq)).1] at hcyc
        exact absurd hcyc (by simp)
      · rw [(hAB _ ha _ hb' _ (RB.lt _ _) hb0' (nz hpq)).1, decide_eq_true_eq] at hcyc
        obtain ⟨a₂, ha₂, hc₂⟩ := (hia _ ha).2.2.1
        have hc₂' : A.cyc a a₂ (RA.L p.1 p.1) = true := by rwa [(RA.eq_zero_iff _ _).mpr rfl]
        obtain ⟨x, hx₁, -⟩ := RA.wit _ _ _ _ ha ha₂ hc₂'
        refine ⟨(x, p.2), ?_, ?_⟩
        · rw [ite_pos' rfl, hx₁]
        · rw [ite_neg' hpq, hcyc]
      · rw [(hAB _ ha' _ hb _ (RB.lt _ _) hb0 (nz hpq)).2.1, decide_eq_true_eq] at hcyc
        obtain ⟨a₂, ha₂, hc₂⟩ := (hia _ ha').2.2.2
        have hc₂' : A.cyc a₂ a' (RA.L q.1 q.1) = true := by rwa [(RA.eq_zero_iff _ _).mpr rfl]
        obtain ⟨x, -, hx₂⟩ := RA.wit _ _ _ _ ha₂ ha' hc₂'
        refine ⟨(x, q.2), ?_, ?_⟩
        · rw [ite_neg' hpq, hcyc]
        · rw [ite_pos' rfl, hx₂]
      · rw [hB _ hb _ hb' _ (RB.lt _ _) hb0 hb0' (nz hpq)] at hcyc
        obtain ⟨y, hy₁, hy₂⟩ := RB.wit _ _ _ _ hb hb' hcyc
        refine ⟨(p.1, y), ?_, ?_⟩
        · rw [ite_neg' (ne_of (hy₁ ▸ hb0)), hy₁]
        · rw [ite_neg' (ne_of (hy₂ ▸ hb0')), hy₂]

end CycleCode

namespace IntegralAtom

variable {s n s₁ n₁ s₂ n₂ : ℕ}

/-- The complex algebra of `ofCycles g` is representable when it is the extension of two
representable algebras, the complex algebras of `ofCycles g₁` and `ofCycles g₂`. The lists `ia` and
`ib` give, for each atom of these, the code of its atom in `ofCycles g`. -/
theorem representable_of_extension {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    {g₁ : Finset (Cycle (Fin s₁) (Fin n₁))}
    [LawfulAtomStructure (ofCycles (g₁ : Set (Cycle (Fin s₁) (Fin n₁))))]
    {g₂ : Finset (Cycle (Fin s₂) (Fin n₂))}
    [LawfulAtomStructure (ofCycles (g₂ : Set (Cycle (Fin s₂) (Fin n₂))))]
    (h₁ : Representable (ComplexAlgebra (ofCycles (g₁ : Set (Cycle (Fin s₁) (Fin n₁))))))
    (h₂ : Representable (ComplexAlgebra (ofCycles (g₂ : Set (Cycle (Fin s₂) (Fin n₂))))))
    (ia ib : List ℕ)
    (h : decide (CycleCode.IsExtension (cycleCode g₁) (cycleCode g₂) (cycleCode g)
      (fun x => ia.getD x 0) (fun x => ib.getD x 0)) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  obtain ⟨X, hX, ⟨R₁⟩⟩ := (cycleCodeSound g₁).representable_iff.mp h₁
  obtain ⟨Y, hY, ⟨R₂⟩⟩ := (cycleCodeSound g₂).representable_iff.mp h₂
  exact (cycleCodeSound g).representable_iff.mpr
    ⟨X × Y, inferInstance, ⟨R₁.extension R₂ (of_decide_eq_true h)⟩⟩

end IntegralAtom

end Cslib.RelationAlgebra
