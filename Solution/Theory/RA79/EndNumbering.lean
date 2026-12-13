/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndPermutations
public import Solution.Theory.RA79.EndFour

/-! # Numbering the five signed columns at each end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn
open Deletion PageCover Function

/-- Number a full orbit in cyclic order, including the step across zero. -/
theorem numberCycle {I : Type*} [Fintype I] {n : ℕ} [NeZero n]
    (big : 2 ≤ n) (size : Fintype.card I = n) (U V : I → I) (hu : Injective U)
    (i : I) (full : Surjective (fun k : Fin (Fintype.card I) ↦ U^[k.val] i))
    (square : ∀ j, V j = U (U j)) :
    ∃ s : Fin n ≃ I, (∀ k, U (s k) = s (k + 1)) ∧ (∀ k, V (s k) = s (k + 2)) := by
  rw [size] at full
  let s := Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨full, (Fintype.card_fin n).trans size.symm⟩)
  have period : minimalPeriod U i = n := by
    have pos := minimalPeriod_pos_of_mem_periodicPts (hu.mem_periodicPts i)
    have onto : Surjective (fun k : Fin (minimalPeriod U i) ↦ U^[k.val] i) := by
      intro j
      obtain ⟨k, rfl⟩ := full j
      exact ⟨⟨_, Nat.mod_lt k.val pos⟩, iterate_mod_minimalPeriod_eq⟩
    have bound := Fintype.card_le_of_surjective _ onto
    rw [Fintype.card_fin, size] at bound
    exact (minimalPeriod_le_card.trans_eq size).antisymm bound
  have one (k : Fin n) : U (s k) = s (k + 1) := by
    change U (U^[k.val] i) = U^[(k + 1).val] i
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt big, ← iterate_succ_apply' U]
    have e := iterate_mod_minimalPeriod_eq (f := U) (x := i) (n := k.val + 1)
    rw [period] at e
    exact e.symm
  refine ⟨s, one, fun k ↦ ?_⟩
  have sum : (1 : Fin n) + 1 = 2 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt big]
    rfl
  rw [square, one, one, add_assoc, sum]

variable {X : Type*} {M : code.Rep X} {b : ℕ} [Nonempty X]

private theorem cyclic (k : Blue b) (h : ¬ Interleaving M b) [Fintype (Index M b)]
    {n : ℕ} [NeZero n] (size : Fintype.card (Index M b) = n) :
    ∃ (a : ℕ) (r : Red a) (s : Fin n ≃ Index M b),
      (∀ i, target k r (pick (s i)) = s (i + 1)) ∧
      (∀ i, target k (rr r) (pick (s i)) = s (i + 2)) := by
  have lo := lower (M := M) k
  have big : 2 ≤ n := by omega
  have u := injects k h k (.inl rfl)
  have v := injects k h k (.inr rfl)
  rcases EndPermutations.cycles lo (upper k h) _ _ u v
    (targetNe k (.inl rfl)) (targetNe k (.inr rfl)) (fun i ↦ oppositeNe k (pick i))
    (pair k h) (link k h) with ⟨i, onto, sq⟩ | ⟨i, onto, sq⟩
  · exact ⟨1, .inl rfl, numberCycle big size _ _ u i onto sq⟩
  · exact ⟨2, .inr rfl, numberCycle big size _ _ v i onto sq⟩

/-- With no interleaving, each end has exactly five columns. -/
theorem card_five (k : Blue b) (h : ¬ Interleaving M b) [Fintype (Index M b)] :
    Fintype.card (Index M b) = 5 := by
  have lo := lower (M := M) k
  have hi := upper k h
  by_contra bad
  have size : Fintype.card (Index M b) = 4 := by omega
  obtain ⟨_, r, s, one, two⟩ := cyclic k h size
  exact noFour k h size s s.surjective r one two

/-- Number the first end cyclically. Number the other end so that corresponding
columns have the same target of the chosen sign at the first end. -/
theorem numbered (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4)
    [Finite (Index M 3)] [Finite (Index M 4)] :
    ∃ (a : ℕ) (r : Red a) (s : Fin 5 ≃ Index M 3) (t : Fin 5 ≃ Index M 4),
      (∀ i, target (b := 3) (.inl rfl) r (pick (s i)) = s (i + 1)) ∧
      (∀ i, target (b := 3) (.inl rfl) (rr r) (pick (s i)) = s (i + 2)) ∧
      (∀ i, target (b := 3) (.inl rfl) r (pick (t i)) = s (i + 1)) := by
  let := Fintype.ofFinite (Index M 3)
  let := Fintype.ofFinite (Index M 4)
  obtain ⟨a, r, s, one, two⟩ := cyclic (.inl rfl) h (card_five (.inl rfl) h)
  let f : Index M 4 ≃ Index M 3 := Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨injects (.inr rfl) l (.inl rfl) r, card_eq (.inr rfl) l (.inl rfl) h⟩)
  let t := ((Equiv.addRight (1 : Fin 5)).trans s).trans f.symm
  exact ⟨a, r, s, t, one, two, fun i ↦ f.apply_symm_apply (s (i + 1))⟩

end RACatalog.S0N2.RA79.EndColumn
