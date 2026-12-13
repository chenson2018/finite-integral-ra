/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.BlockDensity

/-!
# Disjoint contacts between opposite ends

Given eight simultaneous red contacts whose high supports are distinct and
whose low supports are distinct, a fixed anchor works at one or both ends.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal EndColumn
variable {X I : Type*} {M : code.Rep X} {b : ℕ}

open Classical in
/-- Without an anchor, each ordinary point can meet at most two
members of a list of different supports at this end. -/
theorem fixedAtMostTwo [Fintype I] (k : Blue b) (no : ¬ FixedAnchor M b)
    {P : I → Probe M} (f : ∀ i, Far (P i) b)
    (inj : Function.Injective fun i ↦ (P i).support) (x : X) :
    (Finset.univ.filter fun i ↦ (P i).support x).card ≤ 2 := by
  let S (a : ℕ) := Finset.univ.filter fun i ↦ col (P i) x = a
  have size {a : ℕ} (r : Red a) : (S a).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i u j v
    exact inj (fixedUnique k no (f i) (f j) x r
      (Finset.mem_filter.mp u).2 (Finset.mem_filter.mp v).2)
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le (S 1) (S 2)).trans
    (Nat.add_le_add (size (.inl rfl)) (size (.inr rfl))))
  intro i h
  have e : (P i).support x := (Finset.mem_filter.mp h).2
  obtain ⟨_,u,v⟩ := (e.and (EndColumn.read (P i) x)).exists
  simpa [S,Red,← v] using u

/-- A simultaneous contact means a red edge between the two samples
for a large set of tests. Each pair may be sampled independently of
the other pairs. Only equality of supports matters for disjointness. -/
theorem atMostSeven [Nonempty X] [Fintype I] (k : Blue b)
    (noH : ¬ FixedAnchor M b) (noL : ¬ FixedAnchor M (7 - b))
    {H L : I → Probe M} (high : ∀ i, Far (H i) b) (low : ∀ i, Far (L i) (7 - b))
    (h : Function.Injective fun i ↦ (H i).support)
    (l : Function.Injective fun i ↦ (L i).support)
    (edge : ∀ i, ∀ᶠ j in U X, Red (M.L ((L i).val j) ((H i).val j))) :
    Fintype.card I ≤ 7 := by
  classical
  cases isEmpty_or_nonempty I with
  | inl empty => simp
  | inr has =>
    have aux (i : I) : ∃ B, Block M B ∧ ∀ x, (L i).support x ∨ (H i).support x ∨ B x := by
      have mid (j : Finset X) : ∃ w, Red (M.L ((L i).val j) ((H i).val j)) →
          M.L ((H i).val j) w = b ∧ M.L w ((L i).val j) = b := by
        by_cases e : Red (M.L ((L i).val j) ((H i).val j))
        · obtain ⟨w,u,v⟩ := middle M k (reverseRed M e)
          exact ⟨w,fun _ ↦ ⟨u,v⟩⟩
        exact ⟨(L i).val j,fun r ↦ (e r).elim⟩
      choose w t using mid
      let W : Probe M := ⟨w⟩
      have r : Reciprocal.Return (L i) (H i) W b :=
        ⟨k,low i,high i,edge i,(edge i).mono fun j u ↦ (t j u).1,
          (edge i).mono fun j u ↦ (t j u).2⟩
      obtain ⟨_,test⟩ := r.realize
      exact ⟨W.support,limitBlock M W.val (fun _ g ↦ g),test.cover⟩
    choose B block cover using aux
    obtain ⟨x,small⟩ := Block.belowHalf B block
    let S := Finset.univ.filter fun i ↦ (L i).support x
    let T := Finset.univ.filter fun i ↦ (H i).support x
    let V := Finset.univ.filter fun i ↦ B i x
    have all : Finset.univ ⊆ S ∪ T ∪ V := fun i _ ↦ by
      simpa [S,T,V,or_assoc] using cover i x
    have count := (Finset.card_le_card all).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le S T).trans (Nat.add_le_add
        (fixedAtMostTwo (br k) noL low l x) (fixedAtMostTwo k noH high h x))) (le_refl _)))
    rw [Finset.card_univ] at count
    change 2 * V.card < _ at small
    omega

end RACatalog.S0N2.RA79.UnsignedEnd
