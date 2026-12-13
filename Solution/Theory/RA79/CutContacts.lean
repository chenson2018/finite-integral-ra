/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutRoles

/-!
# Common successors across a cut in 79₈₃

Each point has neighbours of both signs within its own side of the cut.
Using one such neighbour as the point of contact gives simultaneous
blue successors across the cut.
-/
@[expose] public section

namespace RACatalog.S0N2.RA79.Deletion.Split

variable {X : Type*} {M : code.Rep X} {b d a : ℕ} {x y z t : X} {S : Split M b}

theorem localContact (o : S.D x) (p : S.Role y d) (n : ¬ Red (M.L y x)) (r : Red a) :
    ∃ z, S.D z ∧ M.L y z = d ∧ M.L x z = a := by
  obtain ⟨z,f,g⟩ := both p.red r (show y ≠ x from fun e ↦ S.right o (e ▸ p.1)) n
  exact ⟨z,((S.cover z).resolve_left (p.miss f)).resolve_left fun c ↦
    rb (reverseRed M (show Red (M.L x z) from g.symm ▸ r)) S.k (S.cross c o),f,g⟩

theorem localSigns (o : S.D x) (r : Red d) : ∃ z, S.D z ∧ M.L x z = d := by
  obtain ⟨c,v⟩ := S.lo
  obtain ⟨h,u,f,_⟩ := respond o v r
  obtain ⟨a,s,m⟩ := S.block h u
  obtain ⟨z,w,_,e⟩ := localContact o (show S.Role h a from ⟨u,s,m⟩)
    (fun k ↦ rb (reverseRed M k) S.k f) r
  exact ⟨z,w,e⟩

theorem joint (o : S.D x) (v : S.C y) :
    ∃ h, S.A h ∧ M.L x h = b ∧ M.L y h = b := by
  obtain ⟨z,w,e⟩ := localSigns (S := S.swap) v (.inl rfl)
  obtain ⟨h,u,p,q⟩ := respond o w (.inr rfl)
  exact ⟨h,u,p,step M S.k (S.cross v o) p (comparable M (.inr rfl) (rev (.inl rfl) e) q)⟩

theorem Only.excludes (o : S.Only d x) (v : S.swap.Only d y) : False := by
  obtain ⟨h,u,p,q⟩ := joint o.1 v.1
  exact rb (forcedCross o.1 v (o.2 _ u p) p) S.k q

theorem Only.sign (o : S.Only d x) (l : S.Lower t) (p : S.Role t d) :
    M.L x t = 3-d := by
  obtain ⟨_,c,v,e⟩ := l
  have r : Red (M.L x t) :=
    forcedCross (S := S.swap) v (show S.swap.swap.Only d x from
      ⟨o.1,fun h u f ↦ o.2 _ u (f.trans (bd S.k))⟩) p (flip M S.k e)
  obtain ⟨h,u,xh,ch⟩ := joint o.1 v
  have q := o.2 _ u xh
  have th := step M S.k e ch (p.same q)
  have n : M.L x t ≠ d := fun f ↦ force o.1 q xh v e (.inr (flip M S.k th)) f p
  have s := p.red
  unfold Red at *
  omega

theorem onlyIndependent (S : Split M b) (d : ℕ) : Independent M (S.Only d) := by
  intro x y u v r
  obtain ⟨c,e⟩ := S.lo
  obtain ⟨h,w,f,_⟩ := respond u.1 e r
  have k := (u.2 _ w f).red
  obtain ⟨t,l,p⟩ := S.lowerRole k
  exact sameRed M ((u.sign l p).symm ▸ rr k) ((u.sign l p).trans (v.sign l p).symm) r

theorem Only.red (o : S.Only d x) : Red d := by
  obtain ⟨c,v⟩ := S.lo
  obtain ⟨h,a,e,_⟩ := respond o.1 v (.inl rfl)
  exact (o.2 _ a e).red

end RACatalog.S0N2.RA79.Deletion.Split
