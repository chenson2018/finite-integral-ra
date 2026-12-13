/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Data.Fin.Tuple.Sort
public import Solution.Theory.RA79.ParallelSixConflict

/-!
# A matching bound for separated pairs

Fix a separator for each edge in an induced matching of reciprocal pairs.
If no edge has two red marks at a foreign separator then the matching has
at most six edges. This applies in particular when the two ordered signs
of each edge agree. The general form also permits the representatives
chosen in the component argument.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}

namespace ParallelSix

theorem unsorted (k : Blue b) (E : Fin 7 → Edge M b)
    (apart : ∀ i j, i ≠ j → Apart (E i) (E j)) : False := by
  let f := fun i : Fin 6 ↦ key (E 0) (E i.succ)
  let σ := Tuple.sort f
  let π : Fin 7 → Fin 7 := Fin.cases 0 (fun i ↦ (σ i).succ)
  have inj : Function.Injective π := by
    intro i j z
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [π,Fin.cases_zero,Fin.cases_succ] at z
    · rfl
    · exact (Fin.succ_ne_zero _ z.symm).elim
    · exact (Fin.succ_ne_zero _ z).elim
    exact congrArg Fin.succ (σ.injective (Fin.succ_inj.mp z))
  refine conflict k (E ∘ π) (fun i j ne ↦ apart _ _ (inj.ne ne)) ?_
  intro i j pos lt
  apply lt_of_le_of_ne
  · cases i using Fin.cases with
    | zero => exact (lt_irrefl _ pos).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) lt).elim
      | succ j =>
        simp only [Function.comp_apply,π,Fin.cases_zero,Fin.cases_succ]
        exact Tuple.monotone_sort f (Fin.succ_lt_succ_iff.mp lt).le
  exact distinct k (apart _ _ (inj.ne pos.ne')) (apart _ _ (inj.ne (pos.trans lt).ne'))
    (apart _ _ (inj.ne lt.ne))

end ParallelSix

/-- Seven mutually independent pairs require simultaneous red marks on some
other pair's separator. -/
theorem parallelSix (k : Blue b) (H L W : Fin 7 → Ultrafilter X)
    (sep : ∀ i, Separates M (H i) (L i) (W i) b)
    (miss : ∀ i j, i ≠ j → ¬ (Red (first M (H i) (L j)) ∧ Red (first M (L j) (H i))))
    (foreign : ∀ i j, i ≠ j → ¬ (Red (first M (H i) (W j)) ∧ Red (first M (L i) (W j)))) :
    False :=
  ParallelSix.unsorted k (fun i ↦ ⟨H i,L i,W i,sep i⟩) fun i j ne ↦
    ⟨miss i j ne,miss j i ne.symm,foreign i j ne⟩

/-- The equal-sign case in `parallel/six.md`. -/
theorem parallelSixEqual (k : Blue b) (H L : Fin 7 → Ultrafilter X)
    (h : ∀ i, AtEnd M b (H i)) (l : ∀ i, AtEnd M (7 - b) (L i))
    (r : ∀ i, Red (first M (H i) (L i)))
    (eq : ∀ i, first M (L i) (H i) = first M (H i) (L i))
    (miss : ∀ i j, i ≠ j → ¬ (Red (first M (H i) (L j)) ∧ Red (first M (L j) (H i)))) :
    False := by
  have sep (i : Fin 7) : ∃ W, Separates M (H i) (L i) W b := by
    obtain ⟨W,s⟩ := blueSides k (h i) (l i) ⟨_,r i,separate M _ _⟩
    exact ⟨W,s.equal k (r i) rfl (eq i)⟩
  choose W t using sep
  apply parallelSix k H L W t miss
  rintro i j _ ⟨u,v⟩
  have x := (red_cycle (r i) v u (triangle M (H i) (L i) (W j))).1
  have y := (red_cycle ((eq i).symm ▸ r i : Red (first M (L i) (H i))) u v
    (triangle M (L i) (H i) (W j))).2
  rw [eq i,← x] at y
  exact Rules.neqR (r i) y

theorem parallelSixCard {I : Type*} [Fintype I] (k : Blue b) (H L W : I → Ultrafilter X)
    (sep : ∀ i, Separates M (H i) (L i) (W i) b)
    (miss : ∀ i j, i ≠ j → ¬ (Red (first M (H i) (L j)) ∧ Red (first M (L j) (H i))))
    (foreign : ∀ i j, i ≠ j → ¬ (Red (first M (H i) (W j)) ∧ Red (first M (L i) (W j)))) :
    Fintype.card I ≤ 6 := by
  by_contra! many
  let e : Fin 7 ↪ I := (Fin.castLEEmb many).trans (Fintype.equivFin I).symm.toEmbedding
  exact parallelSix k (H ∘ e) (L ∘ e) (W ∘ e) (fun i ↦ sep (e i))
    (fun _ _ n ↦ miss _ _ (e.injective.ne n)) (fun _ _ n ↦ foreign _ _ (e.injective.ne n))

end RACatalog.S0N2.RA79.PairSamples
