/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutRectangle
public import Solution.Theory.RA79.ReturnOrder

/-! # Choosing a missing sign below prescribed centres -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {L H W I : X → Prop} {x y z : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (lx : L x) (wy : W y) (hz : H z)
  (chain : Independent M I) (all : ∀ i, I i → Both M L W b i)

include k chain in
theorem firstOfSample (F : Finset X) (ne : ∃ i ∈ F, I i) :
    ∃ i ∈ F, I i ∧ ∀ j ∈ F, I j → j = i ∨ M.L i j = b := by
  classical
  induction F using Finset.induction_on with
  | empty => simp at ne
  | @insert u F _ ih =>
    by_cases h : ∃ i ∈ F, I i
    · obtain ⟨i,m,g,rule⟩ := ih h
      by_cases choose : I u ∧ M.L u i = b
      · refine ⟨u,by simp,choose.1,fun j t a ↦ ?_⟩
        rcases Finset.mem_insert.mp t with rfl|s
        · exact .inl rfl
        rcases rule j s a with rfl|ij
        · exact .inr choose.2
        exact .inr (step M k choose.2 ij (chain _ _ choose.1 a))
      refine ⟨i,Finset.mem_insert_of_mem m,g,fun j t a ↦ ?_⟩
      rcases Finset.mem_insert.mp t with rfl|s
      · apply or_iff_not_imp_left.mpr
        intro n
        have nr := chain _ _ a g
        have nz := mt (M.eq_zero_iff _ _).mp n
        have no := mt (And.intro a) choose
        have lim : M.L j i < 5 := M.lt _ _
        exact (flip M (br k) (show M.L j i = 7 - b by unfold Red Blue at *; omega)).trans (bd k)
      exact rule j s a
    obtain ⟨i,m,g⟩ := ne
    refine ⟨i,m,g,fun j t a ↦ .inl ?_⟩
    exact ((Finset.mem_insert.mp t).resolve_right fun e ↦ h ⟨_,e,a⟩).trans
      ((Finset.mem_insert.mp m).resolve_right fun e ↦ h ⟨_,e,g⟩).symm

include k cov cut ind apart disj lx wy hz

include chain all in
theorem missingBelow (F : Finset X) :
    OftenBetween M L W b fun p ↦ ¬ Both M L W b p ∧ ∀ i ∈ F, I i → M.L p i = b := by
  classical
  intro G
  by_cases ne : ∃ i ∈ F, I i
  · obtain ⟨i,_,a,least⟩ := firstOfSample k chain F ne
    obtain ⟨D,_,rule⟩ := avoid k ind apart F
    let A (p) := Between M L W b (G ∪ D) p ∧ ∀ j ∈ F, I j → M.L p j = b
    have lower (p q) (h : Between M L W b (G ∪ D) p) (m : A q) (pq : M.L p q = b) : A p := by
      obtain ⟨w,ww,top,wp⟩ := h.2.1
      refine ⟨h,fun j f c ↦ step M k pq (m.2 j f c) fun r ↦ ?_⟩
      exact rule w ww (fun _ e ↦ top _ (Finset.mem_union_right _ e)) p h.1 wp j f (all j c)
        (reverseRed M r)
    obtain ⟨p,h,pi,below⟩ := splitSign k ind apart (.inl rfl) (all i a 1 (.inl rfl)) F (G ∪ D)
    have m : A p := by
      refine ⟨h,fun j f c ↦ ?_⟩
      rcases least j f c with rfl|e
      · exact pi
      exact (below j f (all j c)).2 e
    by_contra! fail
    apply noLowerIteration k cov cut ind apart disj hz (G ∪ D) m (fun _ h ↦ h.1) lower
    intro t g
    by_contra n
    obtain ⟨j,f,c,e⟩ := fail t (g.1.restrict Finset.subset_union_left) n
    exact e (g.2 j f c)
  obtain ⟨p,h,n⟩ := missingTail k cov cut ind apart disj lx wy hz G
  exact ⟨p,h,n,fun i m c ↦ (ne ⟨i,m,c⟩).elim⟩

end RACatalog.S0N2.RA79.IndependentCut
