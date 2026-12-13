/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OneWay

/-!
# Uniform blue comparisons when no common joint neighbour exists

The absence of a common low neighbour is tested with separate couplings.
It gives fixed sets at the high probes and one finite low test. Every
ordinary point passing that test is below an entire one of the sets.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X I : Type*} {M : code.Rep X} {b : ℕ}

private theorem orderTest [Nonempty X] (M : code.Rep X) (k : Blue b) :
    ∃ F : Finset X, ∀ x y, Extreme M F b x → Extreme M F (7 - b) y →
      Red (M.L x y) ∨ M.L x y = 7 - b := by
  obtain ⟨F,u⟩ := uncovered M
  refine ⟨F,fun x y hx hy ↦ ?_⟩
  obtain ⟨p,m,a,c⟩ := u x y
  by_cases r : Red (M.L x y)
  · exact .inl r
  exact .inr (step M (br k) (flip M k ((hx p m).resolve_left a))
    ((hy p m).resolve_left c) r)

/-- The sets can be fixed simultaneously, before any ordinary low sample. -/
theorem uniformBlue [Nonempty X] (k : Blue b) (P : I → Ultrafilter X)
    (hi : ∀ i, AtEnd M b (P i))
    (sep : ¬ ∃ L, AtEnd M (7 - b) L ∧ ∀ i, ∃ d, Red d ∧ Joint M (P i) L d) :
    ∃ (F : Finset X) (S : I → Set X), (∀ i, S i ∈ P i) ∧
      ∀ y, Extreme M F (7 - b) y → ∃ i, ∀ x ∈ S i, M.L x y = 7 - b := by
  classical
  obtain ⟨G,test⟩ := orderTest M k
  by_contra! bad
  apply sep
  let J := Finset X × Finset (Set X)
  let S (j : J) (i : I) : Set X :=
    {x | Extreme M G b x ∧ ∀ A ∈ j.2, A ∈ P i → x ∈ A}
  have mem (j : J) (i : I) : S j i ∈ P i := by
    apply (hi i G).and
    apply (eventually_all_finset j.2).mpr
    intro A _
    by_cases h : A ∈ P i
    · exact (show ∀ᶠ x in P i, x ∈ A from h).mono fun _ t _ ↦ t
    exact Eventually.of_forall fun _ t ↦ (h t).elim
  have trial (j : J) : ∃ y, Extreme M j.1 (7 - b) y ∧
      ∀ i, ∃ x ∈ S j i, Red (M.L x y) := by
    obtain ⟨y,e,v⟩ := bad (G ∪ j.1) (S j) (mem j)
    refine ⟨y,fun p m ↦ e p (Finset.mem_union_right _ m),fun i ↦ ?_⟩
    obtain ⟨x,a,d⟩ := v i
    exact ⟨x,a,(test x y a.1 (fun p m ↦ e p (Finset.mem_union_left _ m))).resolve_right d⟩
  choose y lo h using trial
  choose x good red using h
  let V := Ultrafilter.of (atTop : Filter J)
  have big (j : J) : ∀ᶠ l in V, j ≤ l :=
    (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
  refine ⟨V.map y,fun F ↦ ?_,fun i ↦ ?_⟩
  · exact (big (F,∅)).mono fun j m p a ↦ lo j p (m.1 a)
  have eq : V.map (fun j ↦ x j i) = P i := by
    apply Ultrafilter.eq_of_le
    intro A m
    exact (big (∅,{A})).mono fun j t ↦ (good j i).2 A (t.2 (by simp)) m
  have signs : ∀ᶠ j in V, ∃ d : Fin 5, Red d.val ∧ M.L (x j i) (y j) = d.val :=
    Eventually.of_forall fun j ↦ ⟨⟨_,M.lt _ _⟩,red j i,rfl⟩
  obtain ⟨d,f⟩ := Ultrafilter.eventually_exists_iff.mp signs
  obtain ⟨_,r,_⟩ := f.exists
  exact ⟨_,r,eq ▸ ofMaps V (fun j ↦ x j i) y (f.mono fun _ t ↦ t.2)⟩

end RACatalog.S0N2.RA79.PairSamples
