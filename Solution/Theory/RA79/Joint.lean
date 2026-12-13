/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.AllEdges

/-!
# Simultaneous alternative completions for 79₈₃

For any finite selection from one fixed infinite set of vertices we
can demand as many alternatives as we want on all edges, retaining a
common infinite set of third vertices for the whole selection.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

/-- There are n other neighbours at each end of xy in A. -/
def Spokes (A : X → Prop) (x : X) (n : ℕ) :=
  ∃ y, A y ∧ Red (M.L x y) ∧ ∃ I J : Finset X, I.card = n ∧ J.card = n ∧
    y ∉ I ∧ x ∉ J ∧ (∀ t ∈ I, A t ∧ Red (M.L x t)) ∧ ∀ t ∈ J, A t ∧ Red (M.L y t)

theorem spokes [Nonempty X] :
    ∃ A, Rich M A ∧ Set.Infinite {x | A x ∧ ∀ n, Spokes M A x n} := by
  classical
  rcases linkedOrNested M with ⟨A,T,r,sub,i,w⟩ | ⟨A,r,i⟩
  · refine ⟨A,r,?_⟩
    apply i.mono
    intro x tx
    refine ⟨sub _ tx,fun n ↦ ?_⟩
    obtain ⟨J,sj,cj⟩ := (i.sdiff (Set.finite_singleton x)).exists_subset_card_eq n
    have more : Set.Infinite {y | A y ∧ Red (M.L x y) ∧ ∀ t ∈ J, Red (M.L t y)} := by
      intro fin
      obtain ⟨y,out,ay,t⟩ := w (insert x (J ∪ fin.toFinset))
      exact out (Finset.mem_insert_of_mem (Finset.mem_union_right _ (fin.mem_toFinset.mpr
        ⟨ay,t x (by simp) tx,fun u e ↦ t u (by simp [e]) (sj e).1⟩)))
    obtain ⟨y,ay,xy,b⟩ := more.nonempty
    obtain ⟨I,si,ci⟩ := (more.sdiff (Set.finite_singleton y)).exists_subset_card_eq n
    exact ⟨y,ay,xy,I,J,ci,cj,fun e ↦ (si e).2 rfl,fun e ↦ (sj e).2 rfl,
      fun _ e ↦ ⟨(si e).1.1,(si e).1.2.1⟩,
      fun t e ↦ ⟨sub _ (sj e).1,reverseRed M (b t e)⟩⟩
  · refine ⟨A,r,?_⟩
    apply i.mono
    rintro x ⟨⟨ax,dx⟩,y,⟨ay,dy⟩,xy⟩
    have ix : Set.Infinite {t | A t ∧ Red (M.L x t)} := dx
    have iy : Set.Infinite {t | A t ∧ Red (M.L y t)} := dy
    refine ⟨ax,fun n ↦ ?_⟩
    obtain ⟨I,si,ci⟩ := (ix.sdiff (Set.finite_singleton y)).exists_subset_card_eq n
    obtain ⟨J,sj,cj⟩ := (iy.sdiff (Set.finite_singleton x)).exists_subset_card_eq n
    exact ⟨y,ay,xy,I,J,ci,cj,fun e ↦ (si e).2 rfl,fun e ↦ (sj e).2 rfl,
      fun _ e ↦ (si e).1,fun _ e ↦ (sj e).1⟩

/-- The edge xy and the two sets of additional pages do not depend on
which z in U completes the triangle. -/
def JointAt (U : Set X) (x : X) (n : ℕ) :=
  ∃ y, Red (M.L x y) ∧ ∃ I J : Finset X, I.card = n ∧ J.card = n ∧ y ∉ I ∧ x ∉ J ∧
    ∀ z ∈ U, Page M x y z ∧ (∀ t ∈ I, Page M x z t) ∧ ∀ t ∈ J, Page M y z t

private theorem support {A : X → Prop} {x n} (ax : A x) (s : Spokes M A x n) :
    ∃ D : Finset X, ∀ U : Set X, (∀ z ∈ U, ∀ t ∈ D, A t → Red (M.L t z)) →
      JointAt M U x n := by
  classical
  obtain ⟨y,ay,xy,I,J,ci,cj,oi,oj,a,b⟩ := s
  refine ⟨insert x (insert y (I ∪ J)),fun U r ↦ ⟨y,xy,I,J,ci,cj,oi,oj,fun z e ↦ ?_⟩⟩
  exact ⟨⟨r z e _ (by simp) ax,r z e _ (by simp) ay⟩,
    fun t m ↦ ⟨(a t m).2,reverseRed M (r z e t (by simp [m]) (a t m).1)⟩,
    fun t m ↦ ⟨(b t m).2,reverseRed M (r z e t (by simp [m]) (b t m).1)⟩⟩

theorem jointAlternatives [Nonempty X] :
    ∃ S : Set X, S.Infinite ∧ ∀ (F : Finset X), ↑F ⊆ S → ∀ n,
      ∃ U : Set X, U.Infinite ∧ ∀ x ∈ F, JointAt M U x n := by
  classical
  obtain ⟨A,r,i⟩ := spokes M
  refine ⟨_,i,fun F sub n ↦ ?_⟩
  have pick (x : X) : ∃ D : Finset X, x ∈ F → ∀ U : Set X,
      (∀ z ∈ U, ∀ t ∈ D, A t → Red (M.L t z)) → JointAt M U x n := by
    by_cases h : x ∈ F
    · obtain ⟨D,d⟩ := support M (sub h).1 ((sub h).2 n)
      exact ⟨D,fun _ ↦ d⟩
    exact ⟨∅,fun e ↦ (h e).elim⟩
  choose D d using pick
  let G := F.biUnion D
  let U := {z | ∀ t ∈ G, A t → Red (M.L t z)}
  refine ⟨U,?_,fun x m ↦ d x m U fun z e t a ↦ e t (Finset.mem_biUnion.mpr ⟨x,m,a⟩)⟩
  intro fin
  obtain ⟨z,out,h⟩ := r (G ∪ fin.toFinset)
  exact out (Finset.mem_union_right _ (fin.mem_toFinset.mpr
    (fun t e ↦ h t (Finset.mem_union_left _ e))))

theorem catalogJointAlternatives {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    ∃ S : Set X, S.Infinite ∧ ∀ (F : Finset X), ↑F ⊆ S → ∀ n,
      ∃ U : Set X, U.Infinite ∧ ∀ x ∈ F, JointAt R U x n := by
  have : Nonempty X := ⟨root⟩
  exact jointAlternatives _

end RACatalog.S0N2.RA79
