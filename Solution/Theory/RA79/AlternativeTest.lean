/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Alternatives

/-!
# A finite test for alternative completions in 79₈₃

For each return over the test, at one of its three vertices there
are two incident red edges with many pages in the test. Their other
endpoints are either red to each other or share all the selected pages.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

/-- The internal diagram is either a complete bipartite graph with
two points on one side, or two stars joined by their centres. -/
def Fans (D : Finset X) (n : ℕ) :=
  ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ ∃ I J : Finset X, I ⊆ D ∧ J ⊆ D ∧
    I.card = n ∧ J.card = n ∧ y ∉ I ∧ x ∉ J ∧
    (I = J ∨ Red (M.L x y)) ∧ (∀ t ∈ I, Red (M.L x t)) ∧ ∀ t ∈ J, Red (M.L y t)

theorem DensePair.sample {M : code.Rep X} {A : X → Prop} (d : DensePair M A) (n : ℕ) :
    ∃ D : Finset X, (∀ t ∈ D, A t) ∧ Fans M D n := by
  classical
  obtain ⟨x,y,ax,ay,ne,h⟩ := d
  have select' (I J : Finset X) (ci : I.card = n) (cj : J.card = n)
      (ii : ∀ t ∈ I, A t ∧ Red (M.L x t)) (jj : ∀ t ∈ J, A t ∧ Red (M.L y t))
      (yi : y ∉ I) (xj : x ∉ J) (link : I = J ∨ Red (M.L x y)) :
      ∃ D : Finset X, (∀ t ∈ D, A t) ∧ Fans M D n := by
    refine ⟨insert x (insert y (I ∪ J)),?_,x,by simp,y,by simp,ne,I,J,
      fun t m ↦ by simp [m],fun t m ↦ by simp [m],ci,cj,yi,xj,link,
      fun t m ↦ (ii t m).2,fun t m ↦ (jj t m).2⟩
    intro t m
    simp only [Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl | rfl | i | j
    · exact ax
    · exact ay
    · exact (ii _ i).1
    · exact (jj _ j).1
  rcases h with common | ⟨edge,ix,iy⟩
  · obtain ⟨I,sub,c⟩ := common.exists_subset_card_eq n
    have no (t) : ¬ Red (M.L t t) := by rw [M.L_self]; unfold Red; omega
    exact select' I I c c (fun _ m ↦ ⟨(sub m).1,(sub m).2.1⟩)
      (fun _ m ↦ ⟨(sub m).1,(sub m).2.2⟩) (fun m ↦ no y (sub m).2.2)
      (fun m ↦ no x (sub m).2.1) (.inl rfl)
  · have a : Set.Infinite {t | A t ∧ Red (M.L x t)} := ix
    have b : Set.Infinite {t | A t ∧ Red (M.L y t)} := iy
    obtain ⟨I,si,ci⟩ := (a.sdiff (Set.finite_singleton y)).exists_subset_card_eq n
    obtain ⟨J,sj,cj⟩ := (b.sdiff (Set.finite_singleton x)).exists_subset_card_eq n
    exact select' I J ci cj (fun _ m ↦ (si m).1) (fun _ m ↦ (sj m).1)
      (fun m ↦ (si m).2 rfl) (fun m ↦ (sj m).2 rfl) (.inr edge)

/-- All internal vertices and m other common completers are in the test.
The total set of common completers is infinite. -/
def CompletedFans (F : Finset X) (z : X) (m n : ℕ) :=
  ∃ D : Finset X, D ⊆ F ∧ Fans M D n ∧ (∀ t ∈ D, Red (M.L t z)) ∧
    Set.Infinite {u | ∀ t ∈ D, Red (M.L t u)} ∧
    ∃ U : Finset X, U ⊆ F ∧ U.card = m ∧ ∀ u ∈ U, ∀ t ∈ D, Red (M.L t u)

theorem alternativeTest [Nonempty X] (m n : ℕ) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w →
      CompletedFans M F w m n ∨
        (Nested M ∧ (CompletedFans M F l m n ∨ CompletedFans M F h m n)) := by
  classical
  by_contra! no
  choose l h w ret bad using no
  obtain ⟨P,hit⟩ := frameOfReturns M l h w ret
  have result {A : X → Prop} (r : Rich M A) (d : DensePair M A)
      (z : Finset X → X)
      (lab : ∀ F t, t ∈ F → M.L t (w F) = P.f t → A t → Red (M.L t (z F))) :
      ∃ F, CompletedFans M F (z F) m n := by
    obtain ⟨D,a,fans⟩ := d.sample n
    have inf : Set.Infinite {u | ∀ t ∈ D, Red (M.L t u)} := by
      intro fin
      obtain ⟨u,out,b⟩ := r (D ∪ fin.toFinset)
      exact out (Finset.mem_union_right _ (fin.mem_toFinset.mpr
        (fun t e ↦ b t (Finset.mem_union_left _ e) (a t e))))
    obtain ⟨U,s,c⟩ := inf.exists_subset_card_eq m
    obtain ⟨F,sub,eq⟩ := hit (D ∪ U)
    have inn := Finset.subset_union_left (s₁ := D) (s₂ := U)
    exact ⟨F,D,inn.trans sub,fans,fun t e ↦ lab F t (sub (inn e)) (eq t (inn e)) (a t e),
      inf,U,Finset.subset_union_right.trans sub,c,fun _ e ↦ s e⟩
  by_cases low : NestedIn M P.forward.L
  · have r := P.colourRich (.inl rfl)
    obtain ⟨F,c⟩ := result r (denseOfNested M low) l
      (fun F _ e q a ↦ ((ret F).sides e).1 (q.trans a))
    obtain ⟨T,t⟩ := low
    exact ((bad F).2 ⟨_,T,r,t⟩).1 c
  by_cases high : NestedIn M P.forward.H
  · have r := P.colourRich (.inr rfl)
    obtain ⟨F,c⟩ := result r (denseOfNested M high) h
      (fun F _ e q a ↦ ((ret F).sides e).2 (q.trans a))
    obtain ⟨T,t⟩ := high
    exact ((bad F).2 ⟨_,T,r,t⟩).2 c
  obtain ⟨F,c⟩ := result P.richW (P.denseWall low high) w
    (fun _ t _ e a ↦ by rw [e]; exact P.fw t a)
  exact (bad F).1 c

end RACatalog.S0N2.RA79
