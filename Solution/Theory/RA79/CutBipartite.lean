/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutSides

/-!
# Points missing both cofinal roles at a cut of 79₈₃

A high contact with the same sign as its role gives cofinality of
the opposite role. Thus only points having exactly one cofinal role
can obstruct a two-colouring obtained from high contacts.
-/
@[expose] public section

namespace RACatalog.S0N2.RA79.Deletion.Split

open Filter

variable {X : Type*} {M : code.Rep X} {b d : ℕ} {S : Split M b} {x c h : X}

/-- A contact of the matching sign above the lower side gives blue
successors of the opposite role arbitrarily high. -/
theorem oppositeCofinal (v : S.C c) (p : S.Role h d) (e : M.L c h = b)
    (f : M.L x h = d) : S.CofinalRole x (3 - d) := by
  classical
  intro F
  obtain ⟨t,_,q,_,m,_,a⟩ := lowReturn (S := S.swap) v p.red (insert h (insert x F))
  rw [bd S.k] at m
  have g := a h (by simp) p (flip M S.k e)
  exact ⟨t,q,(m x (by simp)).resolve_left
    (sameRed M (show Red (M.L x h) from f.symm ▸ p.red) (f.trans g.symm)),
    fun z i ↦ m z (by simp [i])⟩

/-- Only points with the opposite role as their unique cofinal role
need be removed for the high test to yield two independent classes. -/
theorem partialBipartite (S : Split M b) (r : Red d) :
    ∃ B : X → Prop, Independent M (fun x ↦ S.D x ∧ ¬ B x) ∧
      Independent M (fun x ↦ S.D x ∧ B x ∧
        (S.CofinalRole x (3 - d) → S.CofinalRole x d)) := by
  classical
  obtain ⟨u,v,w,i,j,k,e,g⟩ := S.path
  have test (F : Finset X) : ∃ h, S.A h ∧ ∀ x ∈ F, S.D x →
      (S.CofinalRole x (3 - d) → S.CofinalRole x d) → M.L x h = 3 - d ∨ M.L x h = b := by
    obtain ⟨G,sub,t⟩ := S.cofinalTest r F
    obtain ⟨h,_,p,m⟩ := S.highRole r (insert u (insert v (insert w G)))
    simp only [Finset.forall_mem_insert] at m
    obtain ⟨c,a,l⟩ : ∃ c, S.C c ∧ M.L c h = b := by
      rcases m.1 with a|a
      · rcases m.2.1 with s|s
        · exact ⟨w,k,m.2.2.1.resolve_left (Sum.noPath e g a s)⟩
        exact ⟨v,j,s⟩
      exact ⟨u,i,a⟩
    have z := m.2.2.2
    refine ⟨h,p.1,fun x f o inc ↦ ?_⟩
    by_cases eq : M.L x h = d
    · exact t h p z x f o (inc (oppositeCofinal a p l eq))
    exact (z x (sub f)).imp_left fun s ↦ by unfold Red at *; omega
  choose h a m using test
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  let B (x) := ∀ᶠ F in f, M.L x (h F) ≠ b
  have blue (x) (n : ¬ B x) : ∀ᶠ F in f, M.L x (h F) = b :=
    Ultrafilter.frequently_iff_eventually.mp n
  have red (x) (o : S.D x) (y : B x) (inc : S.CofinalRole x (3 - d) → S.CofinalRole x d) :
      ∀ᶠ F in f, M.L x (h F) = 3 - d := by
    have z : ∀ᶠ F in f, {x} ⊆ F :=
      (eventually_ge_atTop ({x} : Finset X)).filter_mono (Ultrafilter.of_le _)
    exact (z.and y).mono fun F t ↦
      (m F x (t.1 (Finset.mem_singleton_self _)) o inc).resolve_right t.2
  refine ⟨B,?_,?_⟩
  · rintro x y ⟨o,n⟩ ⟨v,l⟩
    obtain ⟨F,s,t⟩ := ((blue x n).and (blue y l)).exists
    exact belowIndependent (S := S) (a F) x y ⟨o,s⟩ ⟨v,t⟩
  rintro x y ⟨o,n,inc⟩ ⟨v,l,jnc⟩
  obtain ⟨F,s,t⟩ := ((red x o n inc).and (red y v l jnc)).exists
  exact sameRed M (s.symm ▸ rr r) (s.trans t.symm)

theorem bipartite (S : Split M b) (r : Red d)
    (inc : ∀ x, S.D x → S.CofinalRole x (3 - d) → S.CofinalRole x d) :
    ∃ B : X → Prop, Independent M (fun x ↦ S.D x ∧ ¬ B x) ∧
      Independent M (fun x ↦ S.D x ∧ B x) := by
  obtain ⟨B,a,m⟩ := S.partialBipartite r
  exact ⟨B,a,fun x y u v ↦ m x y ⟨u.1,u.2,inc x u.1⟩ ⟨v.1,v.2,inc y v.1⟩⟩

end RACatalog.S0N2.RA79.Deletion.Split
