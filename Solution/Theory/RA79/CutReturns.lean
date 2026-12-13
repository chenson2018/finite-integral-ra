/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutPalette

/-!
# Returns through the deleted block

For x in the upper piece, each sign at x occurs arbitrarily low.
The midpoint from x to such a low contact must have the opposite
role to the contact. This forces simultaneous red contacts to
earlier points in the block.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Deletion.Split
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {x y : X} {S : Split M b}

/-- Both roles occur below x even among the lower points of A. -/
theorem lowerBelow (o : S.D x) (r : Red d) :
    ∃ g, S.Lower g ∧ S.Role g d ∧ M.L g x = b := by
  classical
  obtain ⟨y,v,e⟩ := localSigns o r
  obtain ⟨h,p,l⟩ := successorRole v (rr r)
  obtain ⟨g,c,q,u,f,a,m⟩ := recurrent v p l {x}
  rw [rd r] at q
  have n := comparable M (rr r) (rev r e) a
  have k := (m x (by simp)).resolve_left n
  exact ⟨g,⟨q.1,c,u,f⟩,q,(flip M (br S.k) k).trans (bd S.k)⟩

/-- The role of a low contact is forced, as is the role of every midpoint. -/
theorem lowReturn (o : S.D x) (r : Red d) (F : Finset X) :
    ∃ t, S.Lower t ∧ S.Role t (3-d) ∧ M.L x t = d ∧
      (∀ z ∈ F, Red (M.L z t) ∨ M.L z t = 7-b) ∧
      (∀ w, M.L x w = b → M.L w t = b → S.Role w d) ∧
      ∀ g ∈ F, S.Role g d → M.L g x = b → M.L t g = d := by
  classical
  obtain ⟨g,_,q,gx⟩ := lowerBelow o (rr r)
  obtain ⟨h,p,l⟩ := successorRole o r
  obtain ⟨t,c,a,v,e,u,m⟩ := recurrent o p l (insert g F)
  have tg := (flip M (br S.k) ((m g (by simp)).resolve_left (q.same a))).trans (bd S.k)
  have role (w) (xw : M.L x w = b) (wt : M.L w t = b) : S.Role w d := by
    have aw : S.A w := by
      rcases S.cover w with i|i|i
      · exact i
      · have f := S.cross i o
        rw [flip M S.k xw] at f
        have k := S.k
        unfold Blue at k
        omega
      exact (tri S.k wt e (S.cross v i)).elim
    have z := diagonal M S.k gx xw wt tg
    have k := edgeRoles q.1 aw z
    have eq := uniqueRole q k.1
    exact (show M.L g w = d by unfold Red at r z; omega) ▸ k.2
  refine ⟨t,⟨a.1,c,v,e⟩,a,u,fun z i ↦ m z (Finset.mem_insert_of_mem i),role,?_⟩
  intro y i s yx
  obtain ⟨w,f,j⟩ := middle M S.k (show Red (M.L x t) from u.symm ▸ r)
  have yw := step M S.k yx f (s.same (role w f j))
  have z := (m y (Finset.mem_insert_of_mem i)).resolve_right fun k ↦
    tri S.k yw j ((flip M (br S.k) k).trans (bd S.k))
  have n := a.2.2 y s.1
  have v := reverseRed M z
  unfold Red at *
  omega

/-- The low point and the midpoint each cover one role below x.
Within A these contacts are mutually exclusive. -/
theorem pairedContacts (o : S.D x) (r : Red d) (F : Finset X) :
    ∃ t w, S.Lower t ∧ S.Role t (3-d) ∧ S.Role w d ∧ M.L x t = d ∧
      M.L x w = b ∧ M.L w t = b ∧
      (∀ z ∈ F, Red (M.L z t) ∨ M.L z t = 7-b) ∧
      ∀ g ∈ F, M.L g x = b →
        (S.Role g d → M.L t g = d) ∧ (S.Role g (3-d) → M.L g w = d) := by
  obtain ⟨t,l,q,e,m,k,n⟩ := lowReturn o r F
  obtain ⟨w,p,f⟩ := middle M S.k (show Red (M.L x t) from e.symm ▸ r)
  refine ⟨t,w,l,q,k w p f,e,p,f,m,fun g i a ↦ ⟨fun v ↦ n g i v a,fun v ↦ ?_⟩⟩
  have tg := (flip M (br S.k) ((m g i).resolve_left (v.same q))).trans (bd S.k)
  have u := diagonal M S.k a p f tg
  exact uniqueRole (edgeRoles v.1 (k w p f).1 u).2 (k w p f)

end RACatalog.S0N2.RA79.Deletion.Split
