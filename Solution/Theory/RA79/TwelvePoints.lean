/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FixedAnchor

/-! # A uniform twelve-point test for extreme supports -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {x y z : X} {A : X → Prop}

/-- The middle point would have both red signs inside the block. -/
private theorem noPath (h : Block M A) (u : A x) (v : A y) (w : A z)
    (xy : M.L x y = 1) (yz : M.L y z = 1) : False := by
  obtain ⟨d,r,n⟩ := h y v
  rcases r with rfl | rfl
  · exact n _ w yz
  · exact n _ u (rev (.inl rfl) xy)

/-- If a block contains this edge, the other block cannot cover
the three additional points on its own. -/
private theorem edgeTest (xy : M.L x y = 1) :
    ∃ F : Finset X, F.card ≤ 3 ∧ ∀ A B, Block M A → Block M B →
      (∀ u ∈ F, A u ∨ B u) → A x → A y → False := by
  classical
  have ne : x ≠ y := fun e ↦ by rw [e,M.L_self] at xy; contradiction
  obtain ⟨z,xz,yz⟩ := bracket M (.inr rfl) (.inl rfl) ne
  have n : y ≠ z := fun e ↦ by rw [e,M.L_self] at yz; contradiction
  have clear : ¬ Red (M.L y z) := by rw [yz]; unfold Red; omega
  obtain ⟨s,ys,zs⟩ := both (.inl rfl) (.inr rfl) n clear
  obtain ⟨t,yt,zt⟩ := both (.inl rfl) (.inl rfl) n clear
  refine ⟨{z,s,t},(Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp))),?_⟩
  intro A B a b cover u v
  have bz := (cover z (by simp)).resolve_left fun e ↦ noPath a e u v (rev (.inr rfl) xz) xy
  have bs := (cover s (by simp)).resolve_left fun e ↦ noPath a u v e xy ys
  have bt := (cover t (by simp)).resolve_left fun e ↦ noPath a u v e xy yt
  exact noPath b bs bz bt (rev (.inr rfl) zs) zt

/-- A red triangle with one three-point test on each arrow. -/
theorem twelvePoints (M : code.Rep X) [Nonempty X] :
    ∃ F : Finset X, F.card ≤ 12 ∧
      ∀ A B, Block M A → Block M B → ∃ x ∈ F, ¬ A x ∧ ¬ B x := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y,xy,_⟩ := extreme M (.inl rfl) (.inl rfl) x ∅
  obtain ⟨z,yz,zx⟩ := complete (.inl rfl) xy
  obtain ⟨P,p,i⟩ := edgeTest xy
  obtain ⟨Q,q,j⟩ := edgeTest yz
  obtain ⟨R,r,k⟩ := edgeTest zx
  let T : Finset X := {x,y,z}
  refine ⟨T ∪ P ∪ Q ∪ R,?_,?_⟩
  · have t : T.card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
    have := Finset.card_union_le T P
    have := Finset.card_union_le (T ∪ P) Q
    have := Finset.card_union_le (T ∪ P ∪ Q) R
    omega
  intro A B a b
  by_contra! fail
  have cov (u : X) (e : u ∈ T ∪ P ∪ Q ∪ R) : A u ∨ B u :=
    or_iff_not_imp_left.mpr (fail _ e)
  have dup (C D : X → Prop) (c : Block M C) (d : Block M D)
      (h : ∀ u ∈ T ∪ P ∪ Q ∪ R, C u ∨ D u) :
      (C x → C y → False) ∧ (C y → C z → False) ∧ (C z → C x → False) :=
    ⟨i C D c d (fun u l ↦ h u (by simp [l])),
     j C D c d (fun u l ↦ h u (by simp [l])),
     k C D c d (fun u l ↦ h u (by simp [l]))⟩
  have av := dup A B a b cov
  have bv := dup B A b a fun u h ↦ (cov u h).symm
  have ex := cov x (by simp [T])
  have ey := cov y (by simp [T])
  have ez := cov z (by simp [T])
  tauto

/-- If no single anchor works for an entire alternating chain,
there are at most twenty-four unsigned supports at the specified end. -/
theorem UnsignedEnd.atMostTwentyFour [Nonempty X] {b : ℕ} (k : Blue b)
    (no : ¬ FixedAnchor M b) : Nat.card (UnsignedEnd.Index M b) ≤ 24 := by
  obtain ⟨F,small,test⟩ := twelvePoints M
  obtain ⟨f,sur⟩ := UnsignedEnd.fixedTargets k no (fun _ h ↦ UnsignedEnd.hitOfTest test k h)
  refine (Nat.card_le_card_of_surjective f sur).trans ?_
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_coe]
  omega

end RACatalog.S0N2.RA79
