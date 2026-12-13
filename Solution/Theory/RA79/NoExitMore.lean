/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutSigns

/-!
# Earlier contacts below an upper point with no exit
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y h z : X}
  (k : Blue b) (cov : ∀ i, L i ∨ H i ∨ W i)
  (cut : ∀ i j, H i → L j → M.L i j ≠ b) (ind : Independent M W)
  (hh : H h) (no : ∀ w, W w → M.L h w ≠ b)
  (wy : W y) (yh : M.L y h = b)

include k cov cut ind hh no wy yh

/-- Every separator contact at x has a return in the separator.
In particular all exits at x persist. -/
theorem noExitReturn (lx : L x) (xy : M.L x y = b)
    (wz : W z) (xz : Red (M.L x z)) :
    ∃ u, W u ∧ M.L z u = b ∧ M.L u x = b ∧ M.L u y = b := by
  have ne : y ≠ h := by intro e; rw [e,M.L_self] at yh; unfold Blue at k; omega
  by_cases back : ∃ u, W u ∧ M.L z u = b ∧ M.L u x = b
  · obtain ⟨u,wu,zu,ux⟩ := back
    exact ⟨u,wu,zu,ux,step M k ux xy (ind _ _ wu wy)⟩
  obtain ⟨t,_,xt,tail⟩ := signedTailOfNoReturn k cov cut ind wy hh ne lx wz xz back
  exact (noExitObstruction k cov cut ind hh no wy yh
    (show Red (M.L x t) from xt.symm ▸ xz) (fun w e ↦ tail w (e.trans xt)) xy).elim

/-- An upper red neighbour of x cannot exit above any exit of x. -/
theorem noExitCross (lx : L x) (xy : M.L x y = b) (hz : H z)
    (xz : Red (M.L x z)) {v w} (wv : W v) (xv : M.L x v = b)
    (ww : W w) (vw : M.L v w = b) : Red (M.L z w) := by
  have n : ¬ Repeat M W b z z := by
    intro rep
    obtain ⟨s,ws,hi,zs,_⟩ := rep {v}
    obtain ⟨t,_,xt,tail⟩ := fibreTail k cov cut ind hz lx xz wv xv ws
      ((hi _ (by simp)).resolve_left (ind _ _ wv ws)) zs
    apply noExitObstruction k cov cut ind hh no wy yh (show Red (M.L x t) from xt.symm ▸ xz) _ xy
    intro u xu tu
    obtain ⟨wu,_,ret⟩ := tail u (xu.trans xt) tu
    exact ⟨wu,fun q uq qx ↦ (ret q uq qx).1⟩
  exact (nonrecurrent k cov cut ind hz lx xz wv xv n).1 w ww vw

/-- Whenever h sees sign d arbitrarily high, all common red witnesses
of that sign lie below a separator predecessor of x. -/
theorem noExitCommon (lx : L x) (xy : M.L x y = b) (r : Red d)
    (often : ∀ F : Finset X, ∃ w, W w ∧ Extreme M F b w ∧ M.L h w = d)
    (hz : M.L h z = d) (xz : Red (M.L x z)) :
    W z ∧ ∃ u, W u ∧ M.L z u = b ∧ M.L u x = b ∧ M.L u y = b := by
  classical
  have wz : W z := by
    rcases cov z with l|a|w
    · exact (noExitAvoids k cov cut hh no l (hz.symm ▸ r)).elim
    · obtain ⟨w,ww,hi,hw⟩ := often {y}
      have zw := noExitCross k cov cut ind hh no wy yh lx xy a xz wy xy ww
        ((hi _ (by simp)).resolve_left (ind _ _ wy ww))
      exact (comparable M r hz hw zw).elim
    exact w
  exact ⟨wz,noExitReturn k cov cut ind hh no wy yh lx xy wz xz⟩

/-- One sign at h works for the whole lower past of y. Every such x
has neighbours of both signs below one separator predecessor, all
with the chosen sign at h. -/
theorem noExitEarlier (apart : ∀ i, L i → ¬ W i) (disj : ∀ i, H i → ¬ W i)
    (lx : L x) :
    ∃ d, Red d ∧ (∀ F : Finset X, ∃ w, W w ∧ Extreme M F b w ∧ M.L h w = d) ∧
      ∀ p, L p → M.L p y = b → ∃ u, W u ∧ M.L u p = b ∧ M.L u y = b ∧
        ∀ e, Red e → ∃ z, W z ∧ M.L z u = b ∧ M.L h z = d ∧ M.L p z = e := by
  classical
  have get : ∃ d, Red d ∧ ∀ F : Finset X, ∃ w, W w ∧ Extreme M F b w ∧ M.L h w = d := by
    by_contra! n
    obtain ⟨F,a⟩ := n 1 (.inl rfl)
    obtain ⟨G,c⟩ := n 2 (.inr rfl)
    obtain ⟨_,⟨_,⟨w,ww,hi,_⟩,_⟩,_⟩ := missingTail k cov cut ind apart disj lx wy hh
      (insert h (F ∪ G))
    rcases (hi h (by simp)).resolve_right (no _ ww) with e|e
    · exact a w ww (fun i f ↦ hi i (by simp [f])) e
    exact c w ww (fun i f ↦ hi i (by simp [f])) e
  obtain ⟨d,r,high⟩ := get
  refine ⟨d,r,high,fun p lp py ↦ ?_⟩
  have ne : h ≠ p := fun e ↦ no y wy (e.symm ▸ py)
  have pick (e : ℕ) (s : Red e) : ∃ z u, W z ∧ W u ∧ M.L h z = d ∧ M.L p z = e ∧
      M.L z u = b ∧ M.L u p = b ∧ M.L u y = b := by
    obtain ⟨z,hz,pz⟩ := Deletion.both r s ne (noExitAvoids k cov cut hh no lp)
    obtain ⟨wz,u,wu,zu,up,uy⟩ := noExitCommon k cov cut ind hh no wy yh lp py r high hz
      (pz.symm ▸ s)
    exact ⟨z,u,wz,wu,hz,pz,zu,up,uy⟩
  obtain ⟨z,u,wz,wu,hz,pz,zu,up,uy⟩ := pick 1 (.inl rfl)
  obtain ⟨t,v,wt,wv,ht,pt,tv,vp,vy⟩ := pick 2 (.inr rfl)
  by_cases tu : M.L t u = b
  · refine ⟨u,wu,up,uy,fun e s ↦ ?_⟩
    rcases s with rfl|rfl
    · exact ⟨z,wz,zu,hz,pz⟩
    exact ⟨t,wt,tu,ht,pt⟩
  have uv : M.L u v = b := by
    by_cases eq : u = t
    · rwa [eq]
    have nz := mt (M.eq_zero_iff _ _).mp (Ne.symm eq)
    have nr := ind _ _ wt wu
    have lt : M.L t u < 5 := M.lt _ _
    have ut := (flip M (br k) (show M.L t u = 7 - b by unfold Red Blue at *; omega)).trans (bd k)
    exact step M k ut tv (ind _ _ wu wv)
  refine ⟨v,wv,vp,vy,fun e s ↦ ?_⟩
  rcases s with rfl|rfl
  · exact ⟨z,wz,step M k zu uv (ind _ _ wz wv),hz,pz⟩
  exact ⟨t,wt,tv,ht,pt⟩

/-- For each red sign at x, arbitrarily high separator points start
a return through two lower points. The second point also supports a
returning tail. -/
theorem noExitSquare (lx : L x) (xy : M.L x y = b)
    (apart : ∀ i, L i → ¬ W i) (disj : ∀ i, H i → ¬ W i)
    (r : Red d) (F : Finset X) :
    ∃ w q s, W w ∧ Extreme M F b w ∧ M.L x w = b ∧ L q ∧ L s ∧
      M.L w q = b ∧ M.L q s = b ∧ M.L s x = b ∧ M.L x q = d ∧
      M.L y q = b ∧ Red (M.L y s) ∧ Red (M.L s w) ∧
      Returns M L W b (M.L s y) s ∧ Returns M L W b (M.L s w) s := by
  classical
  obtain ⟨G,below⟩ := noExitBelow k cov cut ind hh no wy yh
  obtain ⟨v,wv,late⟩ := eventuallyExtreme k ind cov cut disj wy hh apart lx G
  obtain ⟨_,⟨_,⟨w,ww,hi,_⟩,_⟩,_⟩ := missingTail k cov cut ind apart disj lx wy hh
    (insert y (insert v F))
  have yw := (hi y (by simp)).resolve_left (ind _ _ wy ww)
  have vw := (hi v (by simp)).resolve_left (ind _ _ wv ww)
  have xw := step M k xy yw (by
    intro red
    obtain ⟨t,_,wt,_,ty⟩ := noExitReturn k cov cut ind hh no wy yh lx xy ww red
    exact tri k yw wt ty)
  obtain ⟨q,xq,wq⟩ := mixed M k xw r
  have rq : Red (M.L x q) := xq.symm ▸ r
  have lq : L q := by
    rcases cov q with l|a|u
    · exact l
    · exact (noMiddle k cov cut ind lx ww a xw wq rq).elim
    obtain ⟨t,wt,qt,_,ty⟩ := noExitReturn k cov cut ind hh no wy yh lx xy u rq
    exact (tri k yw (step M k wq qt (ind _ _ ww wt)) ty).elim
  have yq := below w ww (late _ ww vw) q lq wq
  obtain ⟨s,qs,sx⟩ := middle M k (reverseRed M rq)
  have ys := diagonal M k yq qs sx xy
  have ls := (cov s).resolve_right fun e ↦ e.elim (fun a ↦ cut s x a lx sx)
    (fun u ↦ ind y s wy u ys)
  have sw := diagonal M k sx xw wq qs
  have ret (i) (wi : W i) (si : Red (M.L s i)) (after : ∀ t, W t → M.L i t = b → M.L y t = b) :
      Returns M L W b (M.L s i) s := by
    apply signedTailOfNoReturn k cov cut ind wy hh (fun e ↦ disj _ hh (e ▸ wy)) ls wi si
    rintro ⟨t,wt,it,ts⟩
    have yt := after t wt it
    have xt := step M k xy yt (by
      intro red
      obtain ⟨u,_,tu,_,uy⟩ := noExitReturn k cov cut ind hh no wy yh lx xy wt red
      exact tri k yt tu uy)
    exact tri k xt ts sx
  exact ⟨w,q,s,ww,fun i e ↦ hi i (by simp [e]),xw,lq,ls,wq,qs,sx,xq,yq,ys,sw,
    ret y wy (reverseRed M ys) (fun _ _ e ↦ e),ret w ww sw (fun _ wt tw ↦
      step M k yw tw (ind _ _ wy wt))⟩

end RACatalog.S0N2.RA79.IndependentCut
