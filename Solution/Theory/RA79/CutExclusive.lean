/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutContacts

/-!
# Both roles at every point of a cut in 79₈₃

An upper successor in the deleted block gives a lower point of opposite
role red to every upper predecessor of that successor. This rules out
a point whose successors in the block all have one role.
-/
@[expose] public section

namespace RACatalog.S0N2.RA79.Deletion.Split

variable {X : Type*} {M : code.Rep X} {b d : ℕ} {x h : X} {S : Split M b}

theorem lowerReturn (o : S.D x) (p : S.Role h d) (xh : M.L x h = b) :
    ∃ w, S.Lower w ∧ S.Role w (3-d) ∧ M.L h w = b ∧
      ∀ u, S.D u → M.L u h = b → Red (M.L u w) := by
  classical
  obtain ⟨t,⟨_,c,v,e⟩,q,m⟩ := S.lowRole p.red {h}
  have ht := (m h (by simp)).resolve_left (p.same q)
  have th := (flip M (br S.k) ht).trans (bd S.k)
  obtain ⟨w,l,a,u,hw,f,r,all⟩ :=
    bridgeReturn o p xh (fun _ z g ↦ tri S.k g e (S.cross v z)) th
  have roles := edgeRoles q.1 a r
  have eq := uniqueRole q roles.1
  exact ⟨w,⟨a,l,u,f⟩,by rw [eq,rd r]; exact roles.2,hw,all⟩

theorem notOnly (S : Split M b) (d : ℕ) (x : X) : ¬ S.Only d x := by
  intro o
  have r := o.red
  obtain ⟨z,v,e⟩ := localSigns o.1 (rr r)
  apply S.onlyIndependent d x z o _ (e.symm ▸ rr r)
  refine ⟨v,fun h a zh ↦ ?_⟩
  obtain ⟨l,s,m⟩ := S.block h a
  by_cases eq : l = d
  · exact ⟨a,r,eq ▸ m⟩
  obtain ⟨w,u,p,_,f⟩ := lowerReturn v (show S.Role h l from ⟨a,s,m⟩) zh
  rw [show 3-l = d by unfold Red at r s; omega] at p
  exact (comparable M (rr r) e (o.sign u p) (f z v zh)).elim

theorem successorRole (o : S.D x) (r : Red d) :
    ∃ h, S.Role h d ∧ M.L x h = b := by
  by_contra bad
  apply S.notOnly (3-d) x
  refine ⟨o,fun h a e ↦ ?_⟩
  obtain ⟨l,s,m⟩ := S.block h a
  have ne : l ≠ d := fun eq ↦ bad ⟨h,⟨a,r,eq ▸ m⟩,e⟩
  exact ⟨a,rr r,(show l = 3-d by unfold Red at r s; omega) ▸ m⟩

end RACatalog.S0N2.RA79.Deletion.Split
