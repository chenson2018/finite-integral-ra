/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReturnOrder

/-!
# Detecting the returning signs at every lower point

Above sufficiently late members of W a signed neighbour must be
in W for a returning sign and in L for a missing sign. The point
itself need not have a blue successor in W.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {p y z i : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lp : L p)

include k in
theorem Returns.above (r : Red d) (ret : Returns M L W b d p) :
    ∃ t, W t ∧ ∀ w, W w → M.L t w = b →
      ∀ q, M.L p q = d → M.L w q = b → W q := by
  obtain ⟨t,wt,pt,a⟩ := ret
  exact ⟨t,wt,fun w _ tw q pq wq ↦ (a q pq (step M k tw wq (comparable M r pt pq))).1⟩

include k cov cut ind apart disj wy hz lp

theorem missingAbove (r : Red d) (miss : ¬ Returns M L W b d p) :
    ∃ t, W t ∧ ∀ w, W w → M.L t w = b →
      ∀ q, M.L p q = d → M.L w q = b → L q := by
  obtain ⟨t,wt,high,signs⟩ := signedOrders k cov cut ind apart disj wy hz lp
  have no := ((signs d r).resolve_left fun a ↦ miss a.1).1
  refine ⟨t,wt,fun w ww tw q pq wq ↦ ?_⟩
  rcases cov q with l|h|u
  · exact l
  · obtain ⟨s,qs,sp⟩ := middle M k (reverseRed M (pq.symm ▸ r))
    have ws := ((cov s).resolve_left fun a ↦ cut _ _ h a qs).resolve_left fun a ↦ cut _ _ a lp sp
    have e := high s ws (step M k tw (step M k wq qs (ind _ _ ww ws)) (ind _ _ wt ws))
    rw [flip M k sp] at e
    unfold Red Blue at *
    omega
  exact (no q u (step M k tw wq (ind _ _ wt u)) pq).elim

theorem returnsIff (r : Red d) :
    Returns M L W b d p ↔ ∃ t, W t ∧ ∀ w, W w → M.L t w = b →
      ∀ q, L q → M.L w q = b → M.L p q ≠ d := by
  classical
  constructor
  · intro ret
    obtain ⟨t,wt,m⟩ := Returns.above k r ret
    exact ⟨t,wt,fun w ww tw q l wq pq ↦ apart q l (m w ww tw q pq wq)⟩
  rintro ⟨t,wt,a⟩
  by_contra n
  obtain ⟨s,ws,c⟩ := missingAbove k cov cut ind apart disj wy hz lp r n
  obtain ⟨_,⟨_,⟨w,ww,hi,_⟩,_⟩,_⟩ := missingTail k cov cut ind apart disj lp wy hz {t,s}
  obtain ⟨q,pq,wq⟩ := bracket M r k (show p ≠ w from fun e ↦ apart _ lp (e.symm ▸ ww))
  have tw := (hi t (by simp)).resolve_left (ind _ _ wt ww)
  have sw := (hi s (by simp)).resolve_left (ind _ _ ws ww)
  exact a w ww tw q (c w ww sw q pq wq) wq pq

/-- The upper contact of a lower point is recurrent precisely for
the returning sign, even if the lower point has no exit to W. -/
theorem upperIff (hi : H i) (pi : Red (M.L p i)) :
    Repeat M W b i i ↔ Returns M L W b (M.L p i) p := by
  classical
  constructor
  · intro rep
    by_contra n
    obtain ⟨s,ws,c⟩ := missingAbove k cov cut ind apart disj wy hz lp pi n
    obtain ⟨w,ww,top,iw,_⟩ := rep {s}
    obtain ⟨q,pq,wq⟩ := bracket M pi k (show p ≠ w from fun e ↦ apart _ lp (e.symm ▸ ww))
    have l := c w ww ((top _ (by simp)).resolve_left (ind _ _ ws ww)) q pq wq
    exact cut _ _ hi l (step M k iw wq (comparable M pi rfl pq))
  rintro ⟨t,_,pt,a⟩ F
  obtain ⟨w,pw,top⟩ := extreme M pi k p (insert i (insert t F))
  have ww := (a w pw ((top t (by simp)).resolve_left (comparable M pi pt pw))).1
  have iw := (top i (by simp)).resolve_left (comparable M pi rfl pw)
  exact ⟨w,ww,fun j h ↦ top j (by simp [h]),iw,iw⟩

end RACatalog.S0N2.RA79.IndependentCut
