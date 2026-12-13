/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RectangleEnds
public import Solution.Theory.RA79.CutRectangle

/-!
# A fixed upper vertex with many completions in the lower side
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b : ℕ} {L H W : X → Prop} {x y z : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (lx : L x) (wy : W y) (hz : H z)

theorem Between.restrict {F G : Finset X} {p : X} (m : Between M L W b G p)
    (s : F ⊆ G) : Between M L W b F p := by
  obtain ⟨l,⟨h,w,top,hp⟩,e⟩ := m
  exact ⟨l,⟨h,w,fun i a ↦ top i (s a),hp⟩,e⟩

include k cov cut ind apart disj lx wy hz

/-- A single vertex and sign work at every threshold. Even after the
lower endpoint is fixed, its completers can pass any further test. -/
theorem fixedStar :
    ∃ i d, H i ∧ Repeat M W b i i ∧ Red d ∧ ∀ F : Finset X,
      Set.Infinite {p | Between M L W b F p ∧ M.L i p = d ∧
        Rectangle M H W b p ∧ ∀ G : Finset X,
          Set.Infinite {q | Between M L W b G q ∧ M.L p q = d ∧ M.L q i = d}} := by
  classical
  obtain ⟨E,T,_,test⟩ := threeFibres k cov cut ind wy hz (fun e ↦ disj z hz (e ▸ wy))
  let P (i : X) (d : ℕ) (p : X) := M.L i p = d ∧ Rectangle M H W b p ∧
    ∀ G : Finset X, Set.Infinite {q | Between M L W b G q ∧ M.L p q = d ∧ M.L q i = d}
  have get (F : Finset X) : ∃ i : ↥E, ∃ d : Fin 3, H i ∧ Repeat M W b i i ∧ Red d.val ∧
      ∃ p, Between M L W b F p ∧ P i d p := by
    obtain ⟨p,g,_,_,rect⟩ :=
      (rectangles k cov cut ind apart disj lx wy hz (T ∪ F)).nonempty
    obtain ⟨i,m,a,rep,l,r,v,wv,pv⟩ := test p (g.restrict Finset.subset_union_left)
    obtain ⟨d,t,u,rd,pt,pu,all⟩ := rect
    have pi : M.L p i = 3 - d := by
      by_contra bad
      have eq : M.L p i = d := by unfold Red at *; omega
      obtain ⟨w,ww,top,iw,_⟩ := rep {v}
      obtain ⟨h,_,ph,tail⟩ := fibreTail k cov cut ind a l r wv pv ww
        ((top _ (by simp)).resolve_left (ind _ _ wv ww)) iw
      obtain ⟨s,ps,hi⟩ := extreme M rd k p {t,h}
      obtain ⟨w,pw,top⟩ := extreme M (rr rd) k p {u}
      have ts := (hi t (by simp)).resolve_left (comparable M rd pt ps)
      have hs := (hi h (by simp)).resolve_left (comparable M rd (ph.trans eq) ps)
      have uw := (top _ (by simp)).resolve_left (comparable M (rr rd) pu pw)
      exact disj _ (all s w ps ts pw uw).1 (tail s (ps.trans eq.symm) hs).1
    refine ⟨⟨i,m⟩,⟨d,by unfold Red at rd; omega⟩,a,rep,rd,p,
      g.restrict Finset.subset_union_right,(rev (rr rd) pi).trans (Deletion.rd rd),
      ⟨d,t,u,rd,pt,pu,all⟩,fun G ↦ ?_⟩
    apply (RectangleEnds.infiniteBetween k rd cov cut ind disj l wv pv pt pu all (insert i G)).mono
    rintro q ⟨h,pq,rule⟩
    exact ⟨h.restrict (Finset.subset_insert _ _),pq,(rule i (by simp) a pi).1⟩
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  obtain ⟨i,e⟩ := Ultrafilter.eventually_exists_iff.mp
    (show ∀ᶠ F in f, _ from Eventually.of_forall get)
  obtain ⟨d,m⟩ := Ultrafilter.eventually_exists_iff.mp e
  obtain ⟨_,a,r,s,_⟩ := m.exists
  refine ⟨i,d,a,r,s,fun F fin ↦ ?_⟩
  have big : ∀ᶠ G in f, F ∪ fin.toFinset ⊆ G :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨G,sub,_,_,_,p,g,u⟩ := (big.and m).exists
  have mem := fin.mem_toFinset.mpr ⟨g.restrict (Finset.subset_union_left.trans sub),u⟩
  obtain ⟨_,⟨h,_,hi,hp⟩,_⟩ := g
  have bad := hi p (sub (Finset.mem_union_right _ mem))
  rw [flip M k hp] at bad
  unfold Red Blue at *
  omega

end RACatalog.S0N2.RA79.IndependentCut
