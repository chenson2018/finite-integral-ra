/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutFree

/-!
# Signed orders at an upper point with no exit to the separator
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {h p y : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (hh : H h) (no : ∀ w, W w → M.L h w ≠ b)

include k cov cut hh no

theorem noExitAvoids (lp : L p) : ¬ Red (M.L h p) := by
  intro r
  obtain ⟨q,hq,qp⟩ := middle M k r
  exact no _ (((cov q).resolve_left fun l ↦ cut _ _ hh l hq).resolve_left
    fun a ↦ cut _ _ a lp qp) hq

include ind in
/-- Both signed orders start inside W. All returns from the centre to
these initial segments pass through H. -/
theorem noExitBoth (lp : L p) (apart : ∀ x, L x → ¬ W x) (ne : h ≠ p) :
    Both M H W (7 - b) h := by
  have swap (x) : H x ∨ L x ∨ W x := by have := cov x; tauto
  have rc (x y) (l : L x) (a : H y) (e : M.L x y = 7 - b) :=
    cut y x a l ((flip M (br k) e).trans (bd k))
  intro d r
  obtain ⟨t,ht,pt⟩ := bracket M r (br k) ne
  have tp := (flip M (br k) pt).trans (bd k)
  have wt := ((cov t).resolve_left fun l ↦ noExitAvoids k cov cut hh no l
    (ht.symm ▸ r)).resolve_left fun a ↦ cut _ _ a lp tp
  obtain ⟨z,wz,hz,tail⟩ := signedTailOfNoReturn (br k) swap rc ind wt lp
    (fun e ↦ apart _ lp (e ▸ wt)) hh wt (show Red (M.L h t) from ht.symm ▸ r)
    (fun ⟨u,wu,_,uh⟩ ↦ no u wu ((flip M (br k) uh).trans (bd k)))
  exact ⟨z,wz,hz.trans ht,fun x hx ↦ tail x (hx.trans ht.symm)⟩

include ind in
/-- At a no-exit point, every separator predecessor sees both signs
within either signed neighbourhood on the upper side. -/
theorem noExitSigns (wy : W y) (yh : M.L y h = b) (r : Red d)
    {e : ℕ} (s : Red e) : ∃ x, H x ∧ M.L h x = d ∧ M.L y x = e := by
  have ne : h ≠ y := by intro u; rw [u,M.L_self] at yh; unfold Blue at k; omega
  obtain ⟨x,hx,yx⟩ := Deletion.both r s ne (fun m ↦ rb (reverseRed M m) k yh)
  exact ⟨x,((cov x).resolve_left fun l ↦ noExitAvoids k cov cut hh no l
    (hx.symm ▸ r)).resolve_right fun w ↦ ind _ _ wy w (yx.symm ▸ s),hx,yx⟩

include ind in
/-- Every separator predecessor of h lies below all lower points
reached from sufficiently high separator points. -/
theorem noExitBelow (wy : W y) (yh : M.L y h = b) :
    ∃ G : Finset X, ∀ w, W w → Extreme M G b w →
      ∀ p, L p → M.L w p = b → M.L y p = b := by
  classical
  obtain ⟨i,hi,ai,yi⟩ := noExitSigns k cov cut ind hh no wy yh (.inl rfl) (.inl rfl)
  obtain ⟨j,hj,aj,yj⟩ := noExitSigns k cov cut ind hh no wy yh (.inl rfl) (.inr rfl)
  obtain ⟨u,hu,au,yu⟩ := noExitSigns k cov cut ind hh no wy yh (.inr rfl) (.inl rfl)
  obtain ⟨v,hv,av,yv⟩ := noExitSigns k cov cut ind hh no wy yh (.inr rfl) (.inr rfl)
  let G : Finset X := {h,y,i,j,u,v}
  refine ⟨G,fun w ww top p lp wp ↦ ?_⟩
  have yw := (top y (by simp [G])).resolve_left (ind y w wy ww)
  apply step M k yw wp
  intro yp
  have force {x d} (r : Red d) (hx : M.L h x = d) (hw : M.L h w = d)
      (a : H x) (e : x ∈ G) (yx : Red (M.L y x)) : M.L y x = 3 - M.L y p := by
    have xw := (top _ e).resolve_left (comparable M r hx hw)
    have xp : Red (M.L x p) := by_contra fun n ↦ cut _ _ a lp (step M k xw wp n)
    exact (cyc yp rfl yx (reverseRed M xp)).1
  rcases (top h (by simp [G])).resolve_right (no _ ww) with hw|hw
  · have a := force (.inl rfl) ai hw hi (by simp [G]) (.inl yi)
    have c := force (.inl rfl) aj hw hj (by simp [G]) (.inr yj)
    omega
  have a := force (.inr rfl) au hw hu (by simp [G]) (.inl yu)
  have c := force (.inr rfl) av hw hv (by simp [G]) (.inr yv)
  omega

include ind in
/-- No point supporting a signed tail can exit to a predecessor of h. -/
theorem noExitObstruction (wy : W y) (yh : M.L y h = b) {t : X}
    (r : Red (M.L p t))
    (tail : ∀ w, M.L p w = M.L p t → M.L t w = b →
      W w ∧ ∀ q, M.L w q = b → M.L q p = b → L q) : M.L p y ≠ b := by
  classical
  obtain ⟨G,below⟩ := noExitBelow k cov cut ind hh no wy yh
  obtain ⟨w,pw,hi⟩ := extreme M r k p (insert t G)
  obtain ⟨ww,ret⟩ := tail w pw ((hi t (by simp)).resolve_left (comparable M r rfl pw))
  obtain ⟨q,wq,qp⟩ := middle M k (reverseRed M (pw.symm ▸ r))
  exact tri k (below w ww (fun i e ↦ hi _ (Finset.mem_insert_of_mem e)) q
    (ret q wq qp) wq) qp

end RACatalog.S0N2.RA79.IndependentCut
