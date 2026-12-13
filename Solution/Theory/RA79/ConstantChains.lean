/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossLadder

/-!
# A constant direction across two escaping blue chains

The opposite ordered signs hypothesis is the conclusion of the
external component calculation in `high_triangles/parallel/extra.md`.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {H L : Ultrafilter X}

theorem constantChains (hi : AtEnd M b H) (lo : AtEnd M (7 - b) L)
    (r : Red (first M H L)) (s : first M L H = 3 - first M H L)
    (F : ℕ → Finset X) :
    ∃ x y : ℕ → X,
      (∀ n, ∀ᶠ i in atTop, Extreme M (F n) b (x i) ∧ Extreme M (F n) (7 - b) (y i)) ∧
      (∀ i j, i < j → M.L (x i) (x j) = b ∧ M.L (y i) (y j) = 7 - b) ∧
      ∀ i j, M.L (x i) (y j) = first M H L := by
  classical
  have rs : Red (first M L H) := s.symm ▸ rr r
  let G (i : ℕ) := (Finset.range (i+1)).biUnion F
  obtain ⟨x,y,m,c,t⟩ := crossChains hi lo r rs G
  refine ⟨x,y,fun n ↦ ?_,c,fun i j ↦ ?_⟩
  · apply (eventually_ge_atTop n).mono
    intro i h
    have sub : F n ⊆ G i := fun _ a ↦ Finset.mem_biUnion.mpr
      ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le h),a⟩
    exact ⟨fun z u ↦ (m i).1 z (sub u),fun z u ↦ (m i).2 z (sub u)⟩
  rw [(t i j).2, s]
  unfold Red at r
  split <;> omega

theorem constantEndChains [Countable X] (hi : AtEnd M b H) (lo : AtEnd M (7 - b) L)
    (r : Red (first M H L)) (s : first M L H = 3 - first M H L) :
    ∃ x y : ℕ → X,
      (∀ F : Finset X, ∀ᶠ i in atTop, Extreme M F b (x i) ∧ Extreme M F (7 - b) (y i)) ∧
      (∀ i j, i < j → M.L (x i) (x j) = b ∧ M.L (y i) (y j) = 7 - b) ∧
      ∀ i j, M.L (x i) (y j) = first M H L := by
  obtain ⟨F,onto⟩ := exists_surjective_nat (Finset X)
  obtain ⟨x,y,m,c,t⟩ := constantChains hi lo r s F
  refine ⟨x,y,fun G ↦ ?_,c,t⟩
  obtain ⟨n,rfl⟩ := onto G
  exact m n

end RACatalog.S0N2.RA79.PairSamples
