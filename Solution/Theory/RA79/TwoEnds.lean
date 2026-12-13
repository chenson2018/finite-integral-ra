/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
public import Solution.Theory.RA79.CutReturns

/-!
# No middle piece after deleting a block

Consider two cuts with the same deleted block. An intermediate point
would have to be on the upper side of the first and the lower side
of the second. The two cuts impose incompatible constraints on the
third point of a red triangle through an intermediate edge.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Deletion.Split

variable {X : Type*} {M : code.Rep X} {b d : ℕ}
  {S T : Split M b} {x y z t : X}

theorem stays (u : S.D x) (e : Red (M.L x y)) (v : ¬ S.A y) : S.D y :=
  ((S.cover y).resolve_left v).resolve_left fun c ↦ rb (reverseRed M e) S.k (S.cross c u)

/-- Every lower-side point is below arbitrarily high points of either
role in the block. Use a contact at a neighbour with matching sign. -/
theorem highAbove (v : T.C x) (r : Red d) (F : Finset X) :
    ∃ h, T.Role h d ∧ M.L x h = b ∧ ∀ y ∈ F, Red (M.L y h) ∨ M.L y h = b := by
  classical
  obtain ⟨y,a,e⟩ := localSigns (S := T.swap) v r
  obtain ⟨h,_,p,f,m,_,_⟩ := lowReturn (S := T.swap) a (rr r) (insert x F)
  rw [rd r] at p
  rw [bd T.k] at m
  have n := sameRed M (show Red (M.L x y) from e.symm ▸ r)
    (e.trans ((rev (rr r) f).trans (rd r)).symm)
  exact ⟨h,p,(m x (by simp)).resolve_left n,fun z i ↦ m z (Finset.mem_insert_of_mem i)⟩

theorem lowerSign (a : S.A = T.A) (u : S.D x) (v : T.C x)
    (l : S.Lower t) (p : S.Role t d) (e : Red (M.L x t)) : M.L x t = 3-d := by
  classical
  obtain ⟨h,q,f,m⟩ := highAbove v p.red {t}
  have i : S.Role h d := by unfold Role; rwa [a]
  obtain ⟨_,c,j,k⟩ := l
  have th := (m t (by simp)).resolve_left (p.same i)
  have ne : M.L x t ≠ d := fun g ↦ force u i f j k (.inr (flip M S.k th)) g p
  have := p.red
  unfold Red at *
  omega

/-- If x sees t by the missing sign at t, no same-sign red neighbour
of x can lie below t. -/
theorem notBelow (a : S.A = T.A) (u : S.D x) (v : T.C x) (j : S.D y)
    (p : S.Role t d) (xt : M.L x t = d) (xy : M.L x y = d) (yt : M.L y t = b) : False := by
  classical
  obtain ⟨h,q,f,m⟩ := highAbove v p.red {t}
  have i : S.Role h d := by unfold Role; rwa [a]
  have th := (m t (by simp)).resolve_left (p.same i)
  obtain ⟨w,l,k,hw,n⟩ := lowerReturn u i f
  have xw := (lowerSign a u v l k (n x u f)).trans (rd p.red)
  have tw := step M S.k th hw (comparable M p.red xt xw)
  have wy := step M S.k l.2.choose_spec.2 (S.cross l.2.choose_spec.1 j)
    (fun r ↦ comparable M p.red xy xw (reverseRed M r))
  exact tri S.k yt tw wy

theorem noContact (a : S.A = T.A) (u : S.D x) (v : T.C x)
    (p : S.Role t d) (xt : M.L x t = d) : False := by
  obtain ⟨y,j,e⟩ := localSigns u p.red
  have r := p.red
  have o := stays (S := T.swap) v (e.symm ▸ r) (show ¬ T.A y by rw [← a]; exact S.right j)
  have n := comparable M r e xt
  have ne : y ≠ t := fun h ↦ S.right j (h.symm ▸ p.1)
  have nz := mt (M.eq_zero_iff y t).mp ne
  have lt : M.L y t < 5 := M.lt y t
  have l : M.L y t ≠ b := notBelow a u v j p xt e
  have z : M.L y t = 7-b := by have := S.k; unfold Blue Red at *; omega
  have q : T.swap.Role t d := by change T.Role t d; unfold Role; rw [← a]; exact p
  exact notBelow (S := T.swap) (T := S.swap) a.symm v u o q xt e z

theorem noMiddle (a : S.A = T.A) (u : S.D x) (v : T.C x) : False := by
  obtain ⟨y,j,e⟩ := localSigns u (.inl rfl)
  have o := stays (S := T.swap) v (.inl e) (show ¬ T.A y by rw [← a]; exact S.right j)
  obtain ⟨z,f,g⟩ := complete (.inl rfl) e
  by_cases az : S.A z
  · obtain ⟨d,r,m⟩ := S.block z az
    rcases r with rfl|rfl
    · exact noContact a j o ⟨az,.inl rfl,m⟩ f
    exact noContact a u v ⟨az,.inr rfl,m⟩ (rev (.inl rfl) g)
  have k := stays j (.inl f) az
  have s := stays (S := T.swap) o (.inl f) (show ¬ T.A z by rwa [← a])
  obtain ⟨t,l,p,xt,_,_,_⟩ := lowReturn u (.inl rfl) ∅
  have above {r} (i : S.D r) (m : T.C r) (red : Red (M.L x r)) : M.L t r = b :=
    step M S.k l.2.choose_spec.2 (S.cross l.2.choose_spec.1 i) fun h ↦
      sameRed M (.inl xt) (xt.trans (lowerSign a i m l p (reverseRed M h)).symm) red
  have at' : T.swap.A t := show T.A t by rw [← a]; exact p.1
  exact belowIndependent (S := T.swap) at' y z ⟨o,flip M S.k (above j o (.inl e))⟩
    ⟨s,flip M S.k (above k s (reverseRed M (.inl g)))⟩ (.inl f)

end RACatalog.S0N2.RA79.Deletion.Split

namespace RACatalog.S0N2.RA79
open Deletion

variable {X : Type*} {M : code.Rep X} {A : X → Prop} {x y z : X}

theorem outsideEither (a : Block M A) (u : ¬ A x) (v : ¬ A y) (w : ¬ A z) :
    OutsidePath M A 3 x y ∨ OutsidePath M A 3 y z := by
  by_contra! n
  obtain ⟨T,p,_,c⟩ := splitOfFailure a u v n.1
  obtain ⟨S,q,d,_⟩ := splitOfFailure a v w n.2
  exact Split.noMiddle (q.trans p.symm) d c

/-- After any block deletion every remaining point belongs to a first
or last strong component. The components may coincide. -/
theorem twoEnds (a : Block M A) (u : ¬ A x) :
    x ∈ EndComponent M A 3 ∨ x ∈ EndComponent M A 4 := by
  by_cases h : ∀ y, ¬ A y → OutsidePath M A 3 x y
  · exact .inl ⟨u,h⟩
  push Not at h
  obtain ⟨z,w,n⟩ := h
  exact .inr ⟨u,fun _ v ↦ OutsidePath.reverse (.inl rfl) ((outsideEither a v u w).resolve_right n)⟩

end RACatalog.S0N2.RA79
