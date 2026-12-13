/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndColumns

/-! # In the absence of interleaving an end has four or five signed columns -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
namespace EndColumn
noncomputable section
variable {X : Type*} {M : code.Rep X} {a b : ℕ}

def Index (M : code.Rep X) (b : ℕ) :=
  {f : X → ℕ // ∃ p : Probe M, Far p b ∧ col p = f}

def pick (i : Index M b) : Probe M := i.property.choose

theorem far (i : Index M b) : Far (pick i) b := i.property.choose_spec.1

theorem picked (i : Index M b) : col (pick i) = i.val := i.property.choose_spec.2

theorem ext {i j : Index M b} (e : col (pick i) = col (pick j)) : i = j := by
  apply Subtype.ext
  exact (picked i).symm.trans (e.trans (picked j))

theorem covers (k : Blue b) (n : ¬ Interleaving M b) {i j : Index M b} (ne : i ≠ j) :
    Red ((pick i).L (pick j)) ∨ Red ((pick j).L (pick i)) := by
  by_contra! h
  exact ne (ext (agree k n (far i) (far j) h.1 h.2))

/-- Among six columns there would be at most twelve directed red pairs
and at least fifteen. Count both orientations and include the diagonal. -/
theorem noSix (k : Blue b) (n : ¬ Interleaving M b) (f : Fin 6 → Index M b)
    (inj : Function.Injective f) : False := by
  classical
  let S (i : Fin 6) (a : ℕ) :=
    Finset.univ.filter fun j : Fin 6 ↦ (pick (f i)).L (pick (f j)) = a
  have size (i : Fin 6) {a : ℕ} (r : Red a) : (S i a).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j h l g
    exact inj (ext (unique k n (far _) (far _) _ r
      (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp g).2))
  let A (i : Fin 6) := (S i 1 ∪ S i 2).image (fun j ↦ (i,j))
  let B := Finset.univ.biUnion A
  have bound : B.card ≤ 12 := by
    apply (Finset.card_biUnion_le_card_mul _ _ 2 ?_).trans (by decide)
    intro i _
    exact Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (size i (.inl rfl)) (size i (.inr rfl))))
  let C := B.image Prod.swap
  let D := Finset.univ.image fun i : Fin 6 ↦ (i,i)
  have all : Finset.univ ⊆ B ∪ C ∪ D := by
    rintro ⟨i,j⟩ _
    have mem {s t : Fin 6} (r : Red ((pick (f s)).L (pick (f t)))) : (s,t) ∈ B := by
      apply Finset.mem_biUnion.mpr
      refine ⟨s,Finset.mem_univ _,Finset.mem_image_of_mem _ ?_⟩
      simpa [S,Red] using r
    by_cases h : i = j
    · subst j
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    apply Finset.mem_union_left
    rcases covers k n (show f i ≠ f j from fun e ↦ h (inj e)) with l|l
    · exact Finset.mem_union_left _ (mem l)
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.swap (mem l))
  have val := (Finset.card_le_card all).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add bound (Finset.card_image_le.trans bound))) Finset.card_image_le))
  simp at val

theorem finite (k : Blue b) (n : ¬ Interleaving M b) : Finite (Index M b) := by
  by_contra h
  let : Infinite (Index M b) := not_finite_iff_infinite.mp h
  exact noSix k n _ ((Infinite.natEmbedding _).injective.comp (Fin.val_injective (n := 6)))

theorem upper (k : Blue b) (n : ¬ Interleaving M b) [Fintype (Index M b)] :
    Fintype.card (Index M b) ≤ 5 := by
  by_contra! bad
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 6) ≤ Fintype.card (Index M b) by rw [Fintype.card_fin]; omega)
  exact noSix k n f f.injective


theorem attain (k : Blue b) (r : Red a) (x : X) :
    ∃ i : Index M b, (atPoint M x).L (pick i) = a := by
  choose f sign largeAt using extreme M r k x
  let t : Probe M := ⟨f⟩
  have h : Far t b := fun F ↦ (large F).mono fun i h y m ↦ largeAt i y (h m)
  let i : Index M b := ⟨col t,t,h,rfl⟩
  refine ⟨i,?_⟩
  change col (pick i) x = a
  rw [picked]
  obtain ⟨j,e⟩ := (read t x).exists
  exact e.symm.trans (sign j)

theorem lower [Nonempty X] (k : Blue b) [Fintype (Index M b)] :
    4 ≤ Fintype.card (Index M b) := by
  by_contra! bad
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Index M b) ≤ Fintype.card (Fin 3) by rw [Fintype.card_fin]; omega)
  choose i label using fun x : X ↦ attain (M := M) k (.inl rfl) x
  apply noProperThree M (fun x ↦ e (i x))
  intro x y r eq
  have h : i x = i y := e.injective eq
  obtain ⟨j,a,c⟩ := ((read (pick (i x)) x).and (read (pick (i x)) y)).exists
  have f := a.trans (label x)
  rw [h] at c f
  exact sameRed M (show Red (M.L x ((pick (i y)).val j)) from .inl f)
    (f.trans (c.trans (label y)).symm) r

/-- The finite list of columns also realizes both signs at the limit of any probe. -/
theorem targetExists (k : Blue b) (r : Red a) [Finite (Index M b)] (p : Probe M) :
    ∃ i : Index M b, p.L (pick i) = a := by
  have all : ∀ᶠ j in U X, ∃ i : Index M b, col (pick i) (p.val j) = a :=
    Eventually.of_forall fun j ↦ attain k r (p.val j)
  obtain ⟨i,h⟩ := Ultrafilter.eventually_exists_iff.mp all
  obtain ⟨j,g,u⟩ := (h.and (labels p (pick i))).exists
  obtain ⟨_,v,w⟩ := (u.and (read (pick i) (p.val j))).exists
  exact ⟨i,v.symm.trans (w.trans g)⟩

def target (k : Blue b) (r : Red a) [Finite (Index M b)] (p : Probe M) : Index M b :=
  (targetExists k r p).choose

theorem targetLabel (k : Blue b) (r : Red a) [Finite (Index M b)] (p : Probe M) :
    p.L (pick (target k r p)) = a := (targetExists k r p).choose_spec

theorem hit (k : Blue b) (n : ¬ Interleaving M b) (r : Red a)
    [Finite (Index M b)] (p : Probe M) (i : Index M b) :
    p.L (pick i) = a ↔ target k r p = i :=
  ⟨fun e ↦ ext (unique k n (far _) (far _) p r (targetLabel k r p) e),
    by rintro rfl; exact targetLabel k r p⟩

end
end EndColumn
end RACatalog.S0N2.RA79
