/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointOrders
public import Solution.Theory.RA79.ManyGaps

/-! # Simultaneous roots with a whole chain of infinitely many gaps -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalEdge
universe u v

private theorem extendWithGaps (W : Type) [LinearOrder W] (unc : ¬ Countable W)
    {X : Type u} [Nonempty X] (M : code.Rep X) (J : Type v) [LinearOrder J] :
    ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
      (∀ x y, R.L (e x) (e y) = M.L x y) ∧ FiniteCopies M R ∧
      ∃ (p x y : J → Y) (a b c d : ℕ), JointRoots R p x y a b c d ∧
        ((∀ i, (Gaps R (p i)).Infinite) ∨ (∀ i, (Gaps R (x i)).Infinite) ∨
          (∀ i, (Gaps R (y i)).Infinite)) := by
  classical
  let I := J ×ₗ W
  let K := I ⊕ₗ I
  obtain ⟨Y,R,e,inj,old,copy,p,x,y,a,b,c,d,o⟩ := extendJointRoots M K
  let L (i : I) : K := toLex (Sum.inl i)
  let H (i : I) : K := toLex (Sum.inr i)
  have lo : StrictMono L := fun _ _ lt ↦ Sum.Lex.inl_lt_inl_iff.mpr lt
  have hi : StrictMono H := fun _ _ lt ↦ Sum.Lex.inr_lt_inr_iff.mpr lt
  have parts := tripartiteCountable (M := R) o.red (Set.range (p ∘ L)) (Set.range (x ∘ L))
    (Set.range (y ∘ H)) (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact (o.anchors _ _).1)
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact o.early _ _ (Sum.Lex.inl_lt_inr i j).le)
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact (o.anchors _ _).2)
  have thin (s : K → Y) (g : I → K) (inc : StrictMono g) {k : ℕ} (bk : Blue k)
      (chain : ∀ i j, i < j → R.L (s i) (s j) = k)
      (small : {t ∈ Set.range (s ∘ g) | (Gaps R t).Finite}.Countable) :
      ∃ f : J → K, StrictMono f ∧ ∀ i, (Gaps R (s (f i))).Infinite := by
    have ne (i j) (l : i < j) : s i ≠ s j := by
      intro eq
      have := chain i j l
      rw [eq,R.L_self] at this
      unfold Blue at bk
      omega
    have mono : Function.Injective s := fun i j eq ↦
      le_antisymm (le_of_not_gt fun l ↦ ne _ _ l eq.symm) (le_of_not_gt fun l ↦ ne _ _ l eq)
    have pick (j : J) : ∃ z : W, (Gaps R (s (g (toLex (j,z))))).Infinite := by
      by_contra! bad
      have m : Function.Injective (fun z : W ↦ s (g (toLex (j,z)))) := by
        intro u v eq
        exact congrArg Prod.snd (toLex.injective (inc.injective (mono eq)))
      have count : (Set.univ : Set W).Countable := by
        apply (small.preimage m).mono
        intro z _
        exact ⟨⟨toLex (j,z),rfl⟩,bad z⟩
      exact unc (Set.countable_univ_iff.mp count)
    choose z hz using pick
    exact ⟨fun j ↦ g (toLex (j,z j)),fun i j ij ↦ inc (Prod.Lex.left _ _ ij),hz⟩
  have sub (f : J → K) (inc : StrictMono f) : JointRoots R (p ∘ f) (x ∘ f) (y ∘ f) a b c d :=
    ⟨⟨o.red,o.blue,o.first,o.second,fun _ _ l ↦ o.chains _ _ (inc l),
      fun _ _ l ↦ o.early _ _ (inc.monotone l),fun _ _ l ↦ o.late _ _ (inc l)⟩,
      fun _ _ l ↦ o.order _ _ (inc l),fun _ _ ↦ o.anchors _ _⟩
  refine ⟨Y,R,e,inj,old,copy,?_⟩
  rcases parts with h|h|h
  · obtain ⟨f,t,m⟩ := thin p L lo (.inl rfl) o.order h.countable
    exact ⟨_,_,_,_,_,_,_,sub f t,.inl m⟩
  · obtain ⟨f,t,m⟩ := thin x L lo o.first (fun _ _ l ↦ (o.chains _ _ l).1) h
    exact ⟨_,_,_,_,_,_,_,sub f t,.inr (.inl m)⟩
  obtain ⟨f,t,m⟩ := thin y H hi o.second (fun _ _ l ↦ (o.chains _ _ l).2) h
  exact ⟨_,_,_,_,_,_,_,sub f t,.inr (.inr m)⟩

/-- Prescribe an arbitrary index order and require every member of one
whole chain to have infinitely many exceptional neighbours. -/
theorem extendJointGaps {X : Type u} [Nonempty X] (M : code.Rep X) (J : Type v) [LinearOrder J] :
    ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
      (∀ x y, R.L (e x) (e y) = M.L x y) ∧ FiniteCopies M R ∧
      ∃ (p x y : J → Y) (a b c d : ℕ), JointRoots R p x y a b c d ∧
        ((∀ i, (Gaps R (p i)).Infinite) ∨ (∀ i, (Gaps R (x i)).Infinite) ∨
          (∀ i, (Gaps R (y i)).Infinite)) := by
  refine @extendWithGaps (Set ℕ) (IsWellOrder.linearOrder WellOrderingRel) ?_ _ _ M J _
  intro h
  obtain ⟨w,g⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective w g

end RACatalog.S0N2.RA79
