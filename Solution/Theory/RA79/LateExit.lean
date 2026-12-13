/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LateNeighbours

/-! # Every sufficiently late separator point has a lower successor with an exit -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {p x y z w : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lp : L p)

include k in
theorem Returns.exit (r : Red d) (ret : Returns M L W b d p) :
    ∃ t, W t ∧ ∀ w, W w → M.L t w = b → M.L p w = d →
      ∃ q, L q ∧ M.L w q = b ∧ M.L q p = b ∧ ∃ v, W v ∧ M.L q v = b := by
  obtain ⟨s,_,ps,a⟩ := ret
  obtain ⟨t,wt,_,m⟩ := lateThreshold k ∅ r ps a
  refine ⟨t,wt,fun w _ tw pw ↦ ?_⟩
  obtain ⟨q,wq,qp⟩ := middle M k (reverseRed M (pw.symm ▸ r))
  obtain ⟨l,e⟩ := (m w pw tw).2.2 q wq qp
  exact ⟨q,l,wq,qp,e⟩

include k cov cut ind apart disj wy hz

include lp in
theorem redExit (r : Red d) :
    ∃ t, W t ∧ ∀ w, W w → M.L t w = b → M.L p w = d →
      ∃ q, L q ∧ M.L w q = b ∧ M.L q p = b ∧ ∃ v, W v ∧ M.L q v = b := by
  obtain ⟨t,wt,_,a⟩ := signedOrders k cov cut ind apart disj wy hz lp
  rcases a d r with ⟨h,_⟩|⟨h,_⟩
  · exact Returns.exit k r h
  exact ⟨t,wt,fun w m tw pw ↦ (h w m tw pw).elim⟩

include lp in
/-- The test is on w alone, and the conclusion includes a further exit. -/
theorem lateExit :
    ∃ G : Finset X, ∀ w, W w → Extreme M G b w →
      ∃ q, L q ∧ M.L w q = b ∧ ∃ v, W v ∧ M.L q v = b := by
  classical
  by_cases ex : ∀ q, L q → ∃ v, W v ∧ M.L q v = b
  · obtain ⟨x,⟨l,_⟩,no⟩ := missingTail k cov cut ind apart disj lp wy hz ∅
    unfold Both at no
    push Not at no
    obtain ⟨d,r,n⟩ := no
    have miss : ¬ Returns M L W b d x := by
      unfold Returns
      push Not
      exact n
    obtain ⟨t,wt,rule⟩ := missingAbove k cov cut ind apart disj wy hz l r miss
    refine ⟨{t},fun w ww top ↦ ?_⟩
    obtain ⟨q,xq,wq⟩ := bracket M r k (show x ≠ w from fun e ↦ apart _ l (e.symm ▸ ww))
    have a := rule _ ww ((top _ (by simp)).resolve_left (ind _ _ wt ww)) q xq wq
    exact ⟨q,a,wq,ex q a⟩
  push Not at ex
  obtain ⟨x,l,no⟩ := ex
  obtain ⟨t,wt,a⟩ := redExit k cov cut ind apart disj wy hz l (.inl rfl)
  obtain ⟨s,ws,c⟩ := redExit k cov cut ind apart disj wy hz l (.inr rfl)
  refine ⟨{t,s,x},fun w ww top ↦ ?_⟩
  rcases (top x (by simp)).resolve_right (no w ww) with e|e
  · obtain ⟨q,u,h,_,j⟩ := a _ ww ((top _ (by simp)).resolve_left (ind _ _ wt ww)) e
    exact ⟨q,u,h,j⟩
  obtain ⟨q,u,h,_,j⟩ := c _ ww ((top _ (by simp)).resolve_left (ind _ _ ws ww)) e
  exact ⟨q,u,h,j⟩

include lp in
theorem jointBetween {i j : X} (hi : H i) (hj : H j) (e : Red (M.L i j))
    (rep : Repeat M W b i j) :
    OftenBetween M L W b (fun q ↦ Both M L W b q ∧
      M.L j q = M.L i j ∧ M.L q i = M.L i j) := by
  classical
  obtain ⟨E,t⟩ := lateExit k cov cut ind apart disj wy hz lp
  intro G
  obtain ⟨w,ww,high,iw,jw⟩ := rep (E ∪ G)
  obtain ⟨q,l,wq,exit⟩ := t w ww fun u h ↦ high _ (Finset.mem_union_left _ h)
  have hit {a} (h : H a) (aw : M.L a w = b) : Red (M.L a q) :=
    by_contra fun n ↦ cut _ _ h l (step M k aw wq n)
  have iq := hit hi iw
  have jq := hit hj jw
  obtain ⟨eq,g⟩ := cyc e rfl iq jq
  have qi := (rev (rr e) eq).trans (rd e)
  refine ⟨q,⟨l,⟨w,ww,fun u h ↦ high _ (Finset.mem_union_right _ h),wq⟩,exit⟩,?_,g,qi⟩
  have ri := (upperIff k cov cut ind apart disj wy hz l hi (reverseRed M iq)).mp (fun F ↦ by
    obtain ⟨w,u,m,a,_⟩ := rep F
    exact ⟨w,u,m,a,a⟩)
  have rj := (upperIff k cov cut ind apart disj wy hz l hj (reverseRed M jq)).mp (fun F ↦ by
    obtain ⟨w,u,m,_,a⟩ := rep F
    exact ⟨w,u,m,a,a⟩)
  intro d r
  have qj := rev e g
  have alt : d = M.L q i ∨ d = M.L q j := by unfold Red at r e; omega
  rcases alt with rfl|rfl
  · exact ri
  exact rj

end RACatalog.S0N2.RA79.IndependentCut
