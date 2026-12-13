/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FCGroup
public import Solution.Theory.RA79.ExtremePalette
public import Solution.Theory.RA79.LimitIsolation

/-! # A finite obstruction to moving samples to both ends without a half-graph -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Cslib.RelationAlgebra Deletion

variable {X : Type*} (M : code.Rep X)

private theorem blockOfCluster {A : X → Prop} {P : Finset X → X → Prop}
    {U : Ultrafilter (Finset X)}
    (b : ∀ i, Block M (P i))
    (e : ∀ F : Finset X, ∀ᶠ i in (U : Filter (Finset X)), ∀ t ∈ F, A t ↔ P i t) :
    Block M A := by
  classical
  intro x a
  by_contra! bad
  obtain ⟨y,c,h⟩ := bad 1 (.inl rfl)
  obtain ⟨z,d,k⟩ := bad 2 (.inr rfl)
  obtain ⟨i,p⟩ := (e {x,y,z}).exists
  obtain ⟨_,r,m⟩ := b i x ((p x (by simp)).mp a)
  exact r.elim (fun t ↦ m y ((p y (by simp)).mp c) (h.trans t.symm))
    (fun t ↦ m z ((p z (by simp)).mp d) (k.trans t.symm))

/-- The same finite sample defeats every pair of blocks. -/
theorem blockTest [Nonempty X] :
    ∃ F : Finset X, ∀ A B, Block M A → Block M B → ∃ x ∈ F, ¬ A x ∧ ¬ B x := by
  classical
  by_contra! no
  choose P Q p q cover using no
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨A,_,a⟩ := PageCover.cluster P U
  obtain ⟨B,_,b⟩ := PageCover.cluster Q U
  apply noCofiniteCover M ∅ _ (blockOfCluster M p a) (blockOfCluster M q b)
  intro x _
  have large : ∀ᶠ i in (U : Filter (Finset X)), ({x} : Finset X) ⊆ i :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨i,t,u,v⟩ := (large.and ((a {x}).and (b {x}))).exists
  rw [u x (by simp),v x (by simp)]
  exact or_iff_not_imp_left.mpr (cover i x (t (by simp)))

/-- With no half-graph, a finite directed red graph has no copy in
some extreme region. Only preservation of forward red edges is needed. -/
theorem missingAtEnd [Nonempty X] (free : ∀ x y a b, ¬ HalfGraph M x y a b) :
    ∃ (F E : Finset X) (b : ℕ), (b = 3 ∨ b = 4) ∧ ∀ f : X → X,
      (∀ x ∈ F, ∀ y ∈ F, M.L x y = 1 → M.L (f x) (f y) = 1) → ∃ x ∈ F, ¬ Extreme M E b (f x) := by
  classical
  obtain ⟨root⟩ := ‹Nonempty X›
  choose l h w ret _ using returns M root (.inl rfl) (.inl rfl)
  obtain ⟨P,_⟩ := frameOfReturns M l h w ret
  obtain ⟨E,e⟩ := P.twoBlocksAtEnd free
  obtain ⟨F,t⟩ := blockTest M
  refine ⟨F,E,7-P.b,by have := P.blue; omega,fun f r ↦ ?_⟩
  have pull {A : X → Prop} (a : Block M A) : Block M (fun x ↦ x ∈ F ∧ A (f x)) := by
    intro x hx
    obtain ⟨d,rd,m⟩ := a _ hx.2
    refine ⟨d,rd,fun y hy eq ↦ m _ hy.2 ?_⟩
    rcases rd with rfl|rfl
    · exact r x hx.1 y hy.1 eq
    exact rev (.inl rfl) (r y hy.1 x hx.1 (rev (.inr rfl) eq))
  obtain ⟨x,u,v,j⟩ := t _ _ (pull P.low) (pull P.wall)
  exact ⟨x,u,fun g ↦ (e _ g).elim (fun s ↦ v ⟨u,s⟩) (fun s ↦ j ⟨u,s⟩)⟩

variable {G : Type*} [Group G] {N : code.Rep G}

/-- Bi-invariance moves the test into the forbidden region. -/
theorem BiInvariant.halfGraph (tr : BiInvariant N) : ∃ x y a b, HalfGraph N x y a b := by
  classical
  by_contra! free
  obtain ⟨F,E,b,blue,bad⟩ := missingAtEnd N free
  obtain ⟨t,_,h⟩ := extreme N (.inl rfl) blue 1
    (F.biUnion fun z ↦ E.image fun x ↦ z⁻¹ * x)
  obtain ⟨z,fz,fail⟩ := bad (fun z ↦ z*t) (fun x _ y _ e ↦ (tr.right x y t).trans e)
  apply fail
  intro x ex
  have p := h (z⁻¹ * x) (Finset.mem_biUnion.mpr ⟨z,fz,Finset.mem_image_of_mem _ ex⟩)
  rwa [← tr.left z,mul_inv_cancel_left] at p

theorem catalogBiInvariantHalf {R : AtomicNetwork ra79 G} (sat : R.Saturated)
    (tr : BiInvariant (sound.repOfNetwork sat)) :
    ∃ x y a b, HalfGraph (sound.repOfNetwork sat) x y a b := tr.halfGraph

end RACatalog.S0N2.RA79
