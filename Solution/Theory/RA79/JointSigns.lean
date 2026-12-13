/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LateExit

/-!
# Opposite signs over a joint set of upper predecessors

If centres with two returning tails are not cofinal in Between, a
finite sample of upper points recurring together has lower neighbours
of both signs. The two neighbours can themselves be chosen adjacent.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {p x y z i : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)
  (few : ¬ OftenBetween M L W b (Both M L W b))

def Together (M : code.Rep X) (W : X → Prop) (b : ℕ) (K : Finset X) :=
  ∀ G : Finset X, ∃ w, W w ∧ Extreme M G b w ∧ ∀ i ∈ K, M.L i w = b

include k cov cut ind apart disj wy hz

/-- At a point with one returning sign, contacts with a finite
sample of the same sign can be carried through one red step. -/
theorem turnSignOver (lp : L p) (r : Red d) (ret : Returns M L W b d p)
    (n : ¬ Both M L W b p) (K : Finset X) :
    ∀ G : Finset X, ∃ q, Between M L W b G q ∧ M.L p q = 3-d ∧
      (∃ w, W w ∧ Extreme M G b w ∧ M.L w q = b ∧ M.L p w = d) ∧ ∀ i ∈ K, H i → M.L p i = d →
      M.L q i = 3-d := by
  classical
  have miss : ¬ Returns M L W b (3-d) p := by
    intro a
    apply n
    intro e s
    have eq : e = d ∨ e = 3-d := by unfold Red at *; omega
    rcases eq with rfl|eq
    · exact ret
    rw [eq]
    exact a
  obtain ⟨s,ws,rule⟩ := missingAbove k cov cut ind apart disj wy hz lp (rr r) miss
  obtain ⟨t,_,pt,tail⟩ := ret
  intro G
  obtain ⟨w,pw,top⟩ := extreme M r k p (insert s (insert t (G ∪ K)))
  have tw := (top t (by simp)).resolve_left (comparable M r pt pw)
  have ww := (tail w pw tw).1
  have sw := (top s (by simp)).resolve_left (ind _ _ ws ww)
  obtain ⟨q,pq,wq⟩ := bracket M (rr r) k (show p ≠ w from fun e ↦ apart p lp (e.symm ▸ ww))
  have lq := rule w ww sw q pq wq
  obtain ⟨v,pv,qv⟩ := bracket M r k (show p ≠ q from fun e ↦ by
    rw [e,M.L_self] at pq; unfold Red at r; omega)
  have wv := step M k wq qv (comparable M r pw pv)
  have v' := (tail v pv (step M k tw wv (comparable M r pt pv))).1
  refine ⟨q,⟨lq,⟨w,ww,fun u h ↦ top u (by simp [h]),wq⟩,v,v',qv⟩,pq,
    ⟨w,ww,fun u h ↦ top u (by simp [h]),wq,pw⟩,fun i m a pi ↦ ?_⟩
  have iw := (top i (by simp [m])).resolve_left (comparable M r pi pw)
  have iq : Red (M.L i q) := by_contra fun u ↦ cut _ _ a lq (step M k iw wq u)
  exact (cyc (rr r) pq (pi.symm ▸ r) (reverseRed M iq)).2

theorem turnSignVia (lp : L p) (r : Red d) (ret : Returns M L W b d p)
    (n : ¬ Both M L W b p) (K : Finset X) :
    OftenBetween M L W b fun q ↦ M.L p q = 3-d ∧
      (∃ w, W w ∧ M.L w q = b ∧ M.L p w = d) ∧ ∀ i ∈ K, H i → M.L p i = d →
      M.L q i = 3-d := by
  intro G
  obtain ⟨q,m,e,⟨w,t,_,f,g⟩,z⟩ := turnSignOver k cov cut ind apart disj wy hz lp r ret n K G
  exact ⟨q,m,e,⟨w,t,f,g⟩,z⟩

theorem turnSign (lp : L p) (r : Red d) (ret : Returns M L W b d p)
    (n : ¬ Both M L W b p) (K : Finset X) :
    OftenBetween M L W b fun q ↦ M.L p q = 3-d ∧
      ∀ i ∈ K, H i → M.L p i = d →
      M.L q i = 3-d := by
  intro G
  obtain ⟨q,m,e,_,h⟩ := turnSignVia k cov cut ind apart disj wy hz lp r ret n K G
  exact ⟨q,m,e,h⟩

include lx few
variable {K : Finset X} (ne : K.Nonempty) (upper : ∀ i ∈ K, H i)
  (joint : Together M W b K)

include ne upper joint in
theorem oneJointSign :
    ∃ p d, L p ∧ Red d ∧ Returns M L W b d p ∧ ¬ Both M L W b p ∧
      ∀ i ∈ K, M.L p i = d := by
  classical
  unfold OftenBetween at few
  push Not at few
  obtain ⟨G,n⟩ := few
  obtain ⟨E,ex⟩ := lateExit k cov cut ind apart disj wy hz lx
  obtain ⟨w,ww,hi,below⟩ := joint (G ∪ E)
  obtain ⟨p,l,wp,e⟩ := ex w ww fun u h ↦ hi u (Finset.mem_union_right _ h)
  have no := n p ⟨l,⟨w,ww,fun u h ↦ hi u (Finset.mem_union_left _ h),wp⟩,e⟩
  have hit (i) (a : i ∈ K) : Red (M.L p i) ∧ Returns M L W b (M.L p i) p := by
    have r : Red (M.L p i) := reverseRed M (by_contra fun h ↦ cut i p (upper i a) l
      (step M k (below i a) wp h))
    refine ⟨r,(upperIff k cov cut ind apart disj wy hz l (upper i a) r).mp fun F ↦ ?_⟩
    obtain ⟨t,wt,h,m⟩ := joint F
    exact ⟨t,wt,h,m i a,m i a⟩
  obtain ⟨i,m⟩ := ne
  obtain ⟨r,t⟩ := hit i m
  refine ⟨p,_,l,r,t,no,fun j g ↦ ?_⟩
  obtain ⟨s,u⟩ := hit j g
  by_contra diff
  apply no
  intro d a
  have eq : d = M.L p i ∨ d = M.L p j := by unfold Red at *; omega
  rcases eq with rfl|rfl
  · exact t
  exact u

include ne upper joint in
theorem jointSigns (r : Red d) :
    OftenBetween M L W b fun p ↦ ¬ Both M L W b p ∧ (∀ i ∈ K, M.L p i = d) ∧
      OftenBetween M L W b fun q ↦ M.L p q = 3-d ∧ ∀ i ∈ K, M.L q i = 3-d := by
  classical
  obtain ⟨a,e,l,s,t,n,h⟩ := oneJointSign k cov cut ind apart disj wy hz lx few ne upper joint
  obtain ⟨i,u⟩ := ne
  have rep : Repeat M W b i i := by
    intro F
    obtain ⟨w,ww,m,g⟩ := joint F
    exact ⟨w,ww,m,g i u,g i u⟩
  obtain ⟨D,no⟩ := not_forall.mp few
  intro G
  have next {p d} (lp : L p) (r : Red d) (n : ¬ Both M L W b p) (a : ∀ j ∈ K, M.L p j = d) :
      OftenBetween M L W b fun q ↦ M.L p q = 3-d ∧ ∀ i ∈ K, M.L q i = 3-d := by
    have m := (upperIff k cov cut ind apart disj wy hz lp (upper i u)
      (show Red (M.L p i) from (a i u).symm ▸ r)).mp rep
    rw [a i u] at m
    intro F
    obtain ⟨q,b,pq,g⟩ := turnSign k cov cut ind apart disj wy hz lp r m n K F
    exact ⟨q,b,pq,fun j e ↦ g j e (upper j e) (a j e)⟩
  have small {p} (m : Between M L W b (G ∪ D) p) :=
    show ¬ Both M L W b p from fun b ↦ no ⟨p,m.restrict Finset.subset_union_right,b⟩
  obtain ⟨p,b,_,g⟩ := next l s n h (G ∪ D)
  by_cases f : d = 3-e
  · subst d
    exact ⟨p,b.restrict Finset.subset_union_left,small b,g,next b.1 (rr s) (small b) g⟩
  have eq : d = 3-(3-e) := by unfold Red at *; omega
  obtain ⟨q,c,_,v⟩ := next b.1 (rr s) (small b) g (G ∪ D)
  rw [← eq] at v
  exact ⟨q,c.restrict Finset.subset_union_left,small c,v,next c.1 r (small c) v⟩

end RACatalog.S0N2.RA79.IndependentCut
