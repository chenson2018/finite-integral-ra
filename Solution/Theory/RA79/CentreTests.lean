/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReturnSupports

/-! # Finite tests for contact between limiting red neighbourhoods -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X ι : Type*} {M : code.Rep X} {A B C D : X → Prop}
  (free : ∀ x y a b, ¬ HalfGraph M x y a b)

/-- Every sufficiently accurate realization of A belongs to B. -/
def Forces (M : code.Rep X) (A B : X → Prop) :=
  ∃ F : Finset X, ∀ z ∉ F, (∀ x ∈ F, A x ↔ Red (M.L x z)) → B z

include free in
theorem dominate (a : RichIn M A B) (E : Finset X) :
    ∃ F : Finset X, (∀ t ∈ F, t ∉ E ∧ B t) ∧ ∀ x, A x → ∃ t ∈ F, Red (M.L x t) := by
  classical
  obtain ⟨G,g⟩ := finiteCommonList M free a Unit E
  refine ⟨G.filter (fun t ↦ t ∉ E ∧ B t),fun _ m ↦ (Finset.mem_filter.mp m).2,
    fun x h ↦ ?_⟩
  obtain ⟨t,m,o,b,_,e⟩ := g (fun _ ↦ x) (fun _ ↦ h)
  exact ⟨t,Finset.mem_filter.mpr ⟨m,o,b⟩,e ()⟩

include free in
/-- A family realizing B inside A forces every good realization of
A into B. A negative family would give a finite list outside B
dominating A, which a B realization in A can avoid. -/
theorem From.reciprocal (h : From M B D) (sub : ∀ t, D t → A t) : Forces M A B := by
  classical
  by_contra bad
  unfold Forces at bad
  push Not at bad
  have r : RichIn M A (fun x ↦ ¬ B x) := by
    intro F
    obtain ⟨z,o,e,n⟩ := bad F
    exact ⟨z,o,n,fun x m ↦ (e x m).mp⟩
  obtain ⟨F,p,c⟩ := dominate free r ∅
  obtain ⟨z,_,d,e⟩ := h F
  obtain ⟨t,m,a⟩ := c z (sub z d)
  exact (p t m).2 ((e t m).mpr (reverseRed M a))

theorem Forces.fromLimit (a : Forces M A B) (lim : Limit M A) : From M A B := by
  classical
  obtain ⟨F,test⟩ := a
  intro G
  obtain ⟨z,o,e⟩ := lim (F ∪ G)
  exact ⟨z,fun m ↦ o (Finset.mem_union_right _ m),test z (fun m ↦ o
    (Finset.mem_union_left _ m)) (fun x m ↦ e x (Finset.mem_union_left _ m)),
    fun x m ↦ e x (Finset.mem_union_right _ m)⟩

include free in
theorem contact (a : Limit M A) (b : Limit M B) : From M A B ↔ From M B A :=
  ⟨fun p ↦ (p.reciprocal free (fun _ h ↦ h)).fromLimit b,
    fun p ↦ (p.reciprocal free (fun _ h ↦ h)).fromLimit a⟩

namespace Centre
variable (c : Centre M A B C)
include free c

/-- A finite subset of the exclusive part of A dominates both
other supports. It can be chosen beyond any prescribed finite set. -/
theorem test (E : Finset X) :
    ∃ F : Finset X, (∀ t ∈ F, t ∉ E ∧ A t ∧ ¬ B t ∧ ¬ C t) ∧
      ∀ x, (∀ t ∈ F, ¬ Red (M.L x t)) → A x ∧ ¬ B x ∧ ¬ C x := by
  classical
  obtain ⟨F,p,f⟩ := dominate free c.left.rich E
  obtain ⟨G,q,g⟩ := dominate free c.right.rich E
  refine ⟨F ∪ G,fun t m ↦ (Finset.mem_union.mp m).elim (p t) (q t),fun x no ↦ ?_⟩
  have nb : ¬ B x := by
    intro b
    obtain ⟨t,m,r⟩ := f x b
    exact no t (Finset.mem_union_left _ m) r
  have nc : ¬ C x := by
    intro d
    obtain ⟨t,m,r⟩ := g x d
    exact no t (Finset.mem_union_right _ m) r
  exact ⟨(c.cover x).resolve_right (not_or.mpr ⟨nb,nc⟩),nb,nc⟩

theorem disjointTest (dis : ∀ x, A x → ¬ D x) :
    Forces M D (fun x ↦ A x ∧ ¬ B x ∧ ¬ C x) := by
  obtain ⟨F,p,f⟩ := c.test free ∅
  exact ⟨F,fun x _ e ↦ f x fun t m r ↦ dis t (p t m).2.1 ((e t m).mpr (reverseRed M r))⟩

theorem disjointContact (lim : Limit M D) (dis : ∀ x, A x → ¬ D x) :
    Forces M A D :=
  ((c.disjointTest free dis).fromLimit lim).reciprocal free fun _ h ↦ h.1

/-- An arbitrary finite family of limits disjoint from A has infinitely
many common points in the overlap of the two remaining supports. -/
theorem intersection [Finite ι] (P : ι → X → Prop) (lim : ∀ i, Limit M (P i))
    (dis : ∀ i x, A x → ¬ P i x) :
    From M A (fun x ↦ ¬ A x ∧ B x ∧ C x ∧ ∀ i, P i x) := by
  classical
  let := Fintype.ofFinite ι
  choose F test using fun i ↦ c.disjointContact free (lim i) (dis i)
  intro G
  obtain ⟨z,o,⟨n,b,d⟩,e⟩ := c.centre (G ∪ Finset.univ.biUnion F)
  have sub (i) : F i ⊆ G ∪ Finset.univ.biUnion F := fun _ m ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩)
  exact ⟨z,fun m ↦ o (Finset.mem_union_left _ m),⟨n,b,d,fun i ↦
    test i z (fun m ↦ o (sub i m)) (fun x m ↦ e x (sub i m))⟩,
    fun x m ↦ e x (Finset.mem_union_left _ m)⟩

end Centre
end RACatalog.S0N2.RA79.PageCover
