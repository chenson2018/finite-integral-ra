/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndNumbering
public import Solution.Theory.RA79.UnsignedTargets

/-! # Numbering five unsigned supports at each end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover Function

variable {X : Type*} {M : code.Rep X} {b : ℕ}

/-- Each sign gives one incoming and one outgoing contact at i. Since all four
other supports occur among these contacts, the outgoing targets are distinct. -/
theorem oppositeNe (k : Blue b) (n : ¬ Interleaving M b) [Fintype (Index M b)]
    (size : Fintype.card (Index M b) = 5) (i : Index M b) :
    aim k (.inl rfl) (pick i) ≠ aim k (.inr rfl) (pick i) := by
  intro same
  have hu := injects k n k (.inl rfl)
  have hv := injects k n k (.inr rfl)
  obtain ⟨u, eu⟩ := Finite.surjective_of_injective hu i
  obtain ⟨v, ev⟩ := Finite.surjective_of_injective hv i
  let f : Fin 4 → Index M b := fun j ↦
    if j = 0 then i else if j = 1 then aim k (.inl rfl) (pick i) else if j = 2 then u else v
  have onto : Surjective f := by
    intro j
    by_cases e : i = j
    · exact ⟨0,e⟩
    rcases pair k n i j e with h|h|h|h
    · exact ⟨1,h⟩
    · exact ⟨1,same.trans h⟩
    · exact ⟨2,hu (eu.trans h.symm)⟩
    exact ⟨3,hv (ev.trans h.symm)⟩
  have bound := Fintype.card_le_of_surjective f onto
  rw [size,Fintype.card_fin] at bound
  omega

theorem cyclic (k : Blue b) (n : ¬ Interleaving M b) [Fintype (Index M b)]
    (size : Fintype.card (Index M b) = 5) :
    ∃ (a : ℕ) (r : Red a) (s : Fin 5 ≃ Index M b),
      (∀ i, aim k r (pick (s i)) = s (i + 1)) ∧
      (∀ i, aim k (rr r) (pick (s i)) = s (i + 2)) := by
  have u := injects k n k (.inl rfl)
  have v := injects k n k (.inr rfl)
  have lo : 4 ≤ Fintype.card (Index M b) := by omega
  rcases EndPermutations.cycles lo size.le _ _ u v
    (aimNeSelf k (.inl rfl)) (aimNeSelf k (.inr rfl)) (oppositeNe k n size)
    (pair k n) (link k n) with ⟨i, onto, sq⟩ | ⟨i, onto, sq⟩
  · exact ⟨1, .inl rfl, EndColumn.numberCycle (by decide) size _ _ u i onto sq⟩
  · exact ⟨2, .inr rfl, EndColumn.numberCycle (by decide) size _ _ v i onto sq⟩

/-- Number the high supports cyclically and match each low support to the high
support having the same target of the chosen sign at the high end. -/
theorem numbered (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4)
    [Fintype (Index M 3)] [Fintype (Index M 4)]
    (high : Fintype.card (Index M 3) = 5) (low : Fintype.card (Index M 4) = 5) :
    ∃ (a : ℕ) (r : Red a) (s : Fin 5 ≃ Index M 3) (t : Fin 5 ≃ Index M 4),
      (∀ i, aim (b := 3) (.inl rfl) r (pick (s i)) = s (i + 1)) ∧
      (∀ i, aim (b := 3) (.inl rfl) (rr r) (pick (s i)) = s (i + 2)) ∧
      (∀ i, aim (b := 3) (.inl rfl) r (pick (t i)) = s (i + 1)) ∧
      (∀ i, aim (b := 4) (.inr rfl) (.inl rfl) (pick (t i)) ≠
        aim (b := 4) (.inr rfl) (.inr rfl) (pick (t i))) := by
  obtain ⟨a, r, s, one, two⟩ := cyclic (.inl rfl) h high
  let f : Index M 4 ≃ Index M 3 := Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨injects (.inr rfl) l (.inl rfl) r, low.trans high.symm⟩)
  let t := ((Equiv.addRight (1 : Fin 5)).trans s).trans f.symm
  exact ⟨a, r, s, t, one, two, fun i ↦ f.apply_symm_apply (s (i + 1)),
    fun i ↦ oppositeNe (.inr rfl) l low (t i)⟩

end RACatalog.S0N2.RA79.UnsignedEnd
