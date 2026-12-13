/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutEnds

/-!
# Signed orders at every lower point

The late part of each signed order at a lower point lies entirely
in H or entirely in W. A single late contact in W detects the
second case even when the lower point has no blue exit to W.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {p x y z : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (lx : L x) (wy : W y) (hz : H z)

/-- A signed order ending in W with all reverse midpoints in L. -/
def Returns (M : code.Rep X) (L W : X → Prop) (b d : ℕ) (p : X) :=
  ∃ t, W t ∧ M.L p t = d ∧ ∀ h, M.L p h = d → M.L t h = b →
    W h ∧ ∀ q, M.L h q = b → M.L q p = b → L q

include k ind in
theorem Returns.arbitrarilyLate (r : Red d) (a : Returns M L W b d p) :
    ∀ v, W v → ∃ w, W w ∧ M.L v w = b ∧ M.L p w = d := by
  classical
  obtain ⟨t,_,pt,tail⟩ := a
  intro v wv
  obtain ⟨w,pw,hi⟩ := extreme M r k p {t,v}
  have ww := (tail w pw ((hi t (by simp)).resolve_left (comparable M r pt pw))).1
  exact ⟨w,ww,(hi _ (by simp)).resolve_left (ind _ _ wv ww),pw⟩

include k cov cut ind apart disj wy hz

theorem signedOrders (lp : L p) :
    ∃ v, W v ∧ (∀ w, W w → M.L v w = b → Red (M.L p w) ∨ M.L p w = b) ∧
      ∀ d, Red d → (Returns M L W b d p ∧
        ∀ u, W u → ∃ w, W w ∧ M.L u w = b ∧ M.L p w = d) ∨
      ((∀ w, W w → M.L v w = b → M.L p w ≠ d) ∧
        ∃ t, M.L p t = d ∧ ∀ h, M.L p h = d → M.L t h = b → H h ∧
          ∀ w, W w → M.L v w = b → M.L w h ≠ b) := by
  classical
  obtain ⟨v,wv,top⟩ := eventuallyExtreme k ind cov cut disj wy hz apart lp {p}
  have high (w) (ww : W w) (vw : M.L v w = b) := top w ww vw p (by simp)
  have never (w) (ww : W w) (vw : M.L v w = b) (wp : M.L w p = b) : False := by
    have q := high _ ww vw
    rw [flip M k wp] at q
    unfold Red Blue at *
    omega
  refine ⟨v,wv,high,fun d r ↦ ?_⟩
  by_cases seen : ∃ w, W w ∧ M.L v w = b ∧ M.L p w = d
  · obtain ⟨w,ww,vw,pw⟩ := seen
    obtain ⟨t,wt,pt,tail⟩ := signedTailOfNoReturn k cov cut ind ww hz
      (fun e ↦ disj z hz (e ▸ ww)) lp ww (pw.symm ▸ r)
      (fun ⟨q,wq,wq',qp⟩ ↦ never _ wq (step M k vw wq' (ind _ _ wv wq)) qp)
    have ret : Returns M L W b d p := ⟨t,wt,pt.trans pw,fun h ph ↦ tail h (ph.trans pw.symm)⟩
    exact .inl ⟨ret,Returns.arbitrarilyLate k ind r ret⟩
  push Not at seen
  obtain ⟨E,exclude⟩ := excludeLower k ind cov cut disj wy hz
  obtain ⟨t,pt,late⟩ := signedThreshold k p r (insert v E)
  refine .inr ⟨seen,t,pt,fun h ph th ↦ ?_⟩
  have hi := late h ph th
  have hh :=
    ((cov h).resolve_left (exclude h fun i e ↦ hi i (Finset.mem_insert_of_mem e))).resolve_right
      fun wh ↦ seen h wh ((hi v (by simp)).resolve_left (ind _ _ wv wh)) ph
  refine ⟨hh,fun w ww vw wh ↦ ?_⟩
  obtain ⟨q,hq,qp⟩ := middle M k (reverseRed M (ph.symm ▸ r))
  have wq := ((cov q).resolve_left fun l ↦ cut h q hh l hq).resolve_left fun a ↦ cut q p a lp qp
  exact never _ wq (step M k vw (step M k wh hq (ind _ _ ww wq)) (ind _ _ wv wq)) qp

include lx in
theorem recurrence (a : X) :
    Repeat M W b a a ↔ ¬ FinalRed M W b a := by
  classical
  constructor
  · rintro rep ⟨u,w,late⟩
    obtain ⟨h,wh,hi,ah,_⟩ := rep {u}
    exact rb (late h wh ((hi _ (by simp)).resolve_left (ind _ _ w wh))) k ah
  intro n F
  unfold FinalRed at n
  push Not at n
  obtain ⟨v,wv,top⟩ := eventuallyExtreme k ind cov cut disj wy hz apart lx (insert a F)
  obtain ⟨h,wh,vh,nr⟩ := n v wv
  have hi := top _ wh vh
  have ah := (hi _ (by simp)).resolve_left nr
  exact ⟨h,wh,fun i e ↦ hi i (Finset.mem_insert_of_mem e),ah,ah⟩

end RACatalog.S0N2.RA79.IndependentCut
