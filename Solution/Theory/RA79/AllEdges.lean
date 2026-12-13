/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.UniversalPair

/-!
# Arbitrarily many alternative completions on every edge in 79₈₃

One vertex x works for all n. After choosing the second vertex y we
can prescribe n alternatives on each of the two remaining edges before
selecting the third vertex z from an infinite set. Without nesting the
same y works for every n.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

/-- The choices of I and J are uniform over infinitely many pages z. -/
def AlternativesAt (x y : X) (n : ℕ) :=
  Red (M.L x y) ∧ ∃ I J : Finset X, I.card = n ∧ J.card = n ∧ y ∉ I ∧ x ∉ J ∧
    Set.Infinite {z | Page M x y z ∧ (∀ t ∈ I, Page M x z t) ∧ ∀ t ∈ J, Page M y z t}

theorem alternativesIn {A : X → Prop} (r : Rich M A) {x y}
    (ax : A x) (ay : A y) (xy : Red (M.L x y)) {n : ℕ} {I J : Finset X}
    (ci : I.card = n) (cj : J.card = n) (oi : y ∉ I) (oj : x ∉ J)
    (a : ∀ t ∈ I, A t ∧ Red (M.L x t)) (b : ∀ t ∈ J, A t ∧ Red (M.L y t)) :
    AlternativesAt M x y n := by
  classical
  refine ⟨xy,I,J,ci,cj,oi,oj,fun fin ↦ ?_⟩
  obtain ⟨z,out,h⟩ := r (insert x (insert y (I ∪ J ∪ fin.toFinset)))
  have ok : Page M x y z ∧ (∀ t ∈ I, Page M x z t) ∧ ∀ t ∈ J, Page M y z t :=
    ⟨⟨h x (by simp) ax,h y (by simp) ay⟩,
      fun t e ↦ ⟨(a t e).2,reverseRed M (h t (by simp [e]) (a t e).1)⟩,
      fun t e ↦ ⟨(b t e).2,reverseRed M (h t (by simp [e]) (b t e).1)⟩⟩
  exact out (by simp [fin.mem_toFinset.mpr ok])

theorem fixedOfAdjacent {A : X → Prop} (r : Rich M A) (edge : AdjacentCentres M A) :
    ∃ x y, ∀ n, AlternativesAt M x y n := by
  obtain ⟨x,y,⟨ax,dx⟩,⟨ay,dy⟩,xy⟩ := edge
  have ix : Set.Infinite {t | A t ∧ Red (M.L x t)} := dx
  have iy : Set.Infinite {t | A t ∧ Red (M.L y t)} := dy
  refine ⟨x,y,fun n ↦ ?_⟩
  obtain ⟨I,si,ci⟩ := (ix.sdiff (Set.finite_singleton y)).exists_subset_card_eq n
  obtain ⟨J,sj,cj⟩ := (iy.sdiff (Set.finite_singleton x)).exists_subset_card_eq n
  exact alternativesIn M r ax ay xy ci cj (fun e ↦ (si e).2 rfl) (fun e ↦ (sj e).2 rfl)
    (fun _ e ↦ (si e).1) (fun _ e ↦ (sj e).1)

/-- In the nested case infinitely many possible first vertices work.
For each n the second vertex can also be chosen outside any finite set. -/
theorem variableOfNested (nest : Nested M) :
    Set.Infinite {x | ∀ n, Set.Infinite {y | AlternativesAt M x y n}} := by
  classical
  obtain ⟨A,T,r,sub,inf,w⟩ := nest
  apply inf.mono
  intro x tx n
  obtain ⟨J,sj,cj⟩ := (inf.sdiff (Set.finite_singleton x)).exists_subset_card_eq n
  have more : Set.Infinite {y | A y ∧ Red (M.L x y) ∧ ∀ t ∈ J, Red (M.L t y)} := by
    intro fin
    obtain ⟨y,out,ay,t⟩ := w (insert x (J ∪ fin.toFinset))
    exact out (Finset.mem_insert_of_mem (Finset.mem_union_right _ (fin.mem_toFinset.mpr
      ⟨ay,t x (by simp) tx,fun u e ↦ t u (by simp [e]) (sj e).1⟩)))
  apply more.mono
  rintro y ⟨ay,xy,b⟩
  obtain ⟨I,si,ci⟩ := (more.sdiff (Set.finite_singleton y)).exists_subset_card_eq n
  exact alternativesIn M r (sub _ tx) ay xy ci cj (fun e ↦ (si e).2 rfl) (fun e ↦ (sj e).2 rfl)
    (fun _ e ↦ ⟨(si e).1.1,(si e).1.2.1⟩)
    (fun t e ↦ ⟨sub _ (sj e).1,reverseRed M (b t e)⟩)

theorem allEdges [Nonempty X] : ∃ x, ∀ n, ∃ y, AlternativesAt M x y n := by
  rcases adjacentOrNested M with nest | ⟨_,r,e⟩
  · obtain ⟨x,a⟩ := (variableOfNested M nest).nonempty
    exact ⟨x,fun n ↦ (a n).nonempty⟩
  obtain ⟨x,y,t⟩ := fixedOfAdjacent M r e
  exact ⟨x,fun n ↦ ⟨y,t n⟩⟩

theorem catalogAllEdges {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    ∃ x, ∀ n, ∃ y, AlternativesAt R x y n := by
  have : Nonempty X := ⟨root⟩
  exact allEdges _

/-- There cannot be a uniform finite bound on the number of pages
on the least populated edge of each red triangle. -/
theorem catalogUnboundedMinimum {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X)
    (n : ℕ) :
    let R := sound.repOfNetwork sat
    ∃ x y z, Red (R.L x y) ∧ Page R x y z ∧
      (∃ K : Finset X, K.card = n ∧ z ∉ K ∧ ∀ t ∈ K, Page R x y t) ∧
      (∃ I : Finset X, I.card = n ∧ y ∉ I ∧ ∀ t ∈ I, Page R x z t) ∧
      (∃ J : Finset X, J.card = n ∧ x ∉ J ∧ ∀ t ∈ J, Page R y z t) := by
  obtain ⟨x,a⟩ := catalogAllEdges sat root
  obtain ⟨y,xy,I,J,ci,cj,oi,oj,inf⟩ := a n
  obtain ⟨z,p,b,c⟩ := inf.nonempty
  obtain ⟨K,s,k⟩ := (inf.sdiff (Set.finite_singleton z)).exists_subset_card_eq n
  exact ⟨x,y,z,xy,p,⟨K,k,fun e ↦ (s e).2 rfl,fun _ e ↦ (s e).1.1⟩,⟨I,ci,oi,b⟩,⟨J,cj,oj,c⟩⟩

end RACatalog.S0N2.RA79
