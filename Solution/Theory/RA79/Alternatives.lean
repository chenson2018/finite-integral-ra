/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Universal

/-!
# Alternative completions of a fixed edge in 79₈₃

There is a rich set in which either two points have infinitely many common neighbours
or an edge joins two points of infinite degree. In both cases we obtain
a fixed edge with many triangles, each admitting alternatives on every edge.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

/-- The two kinds of infinite configurations forced inside a rich set. -/
def DensePair (A : X → Prop) :=
  ∃ x y, A x ∧ A y ∧ x ≠ y ∧
    (Set.Infinite {t | A t ∧ Page M x y t} ∨
      (Red (M.L x y) ∧ ¬ SparseAt M A x ∧ ¬ SparseAt M A y))

theorem denseOfNested {A : X → Prop} (n : NestedIn M A) : DensePair M A := by
  classical
  obtain ⟨T,sub,i,w⟩ := n
  obtain ⟨x,tx⟩ := i.nonempty
  obtain ⟨y,ty,out⟩ := i.exists_notMem_finset {x}
  refine ⟨x,y,sub x tx,sub y ty,fun e ↦ out (by simp [e]),.inl fun fin ↦ ?_⟩
  obtain ⟨t,fresh,at',r⟩ := w (insert x (insert y fin.toFinset))
  exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (fin.mem_toFinset.mpr ⟨at',r x (by simp) tx,r y (by simp) ty⟩)))

theorem Frame.denseWall {M : code.Rep X} (P : Frame M) [Nonempty X]
    (lower : ¬ NestedIn M P.forward.L) (upper : ¬ NestedIn M P.forward.H) :
    DensePair M P.W := by
  by_contra no
  apply P.notSparse
  refine ⟨fun x y wx wy ne ↦ ?_,fun x y wx wy r ↦ ?_,lower,upper⟩
  · exact Classical.byContradiction fun inf ↦ no ⟨x,y,wx,wy,ne,.inl inf⟩
  · by_contra! t
    have ne : x ≠ y := by rintro rfl; rw [M.L_self] at r; unfold Red at r; omega
    exact no ⟨x,y,wx,wy,ne,.inr ⟨r,t⟩⟩

theorem richDensePair [Nonempty X] : ∃ A, Rich M A ∧ DensePair M A := by
  obtain ⟨root⟩ := ‹Nonempty X›
  obtain ⟨P,_⟩ := avoidSign M root (.inl rfl)
  by_cases l : NestedIn M P.forward.L
  · exact ⟨_,P.colourRich (.inl rfl),denseOfNested M l⟩
  by_cases h : NestedIn M P.forward.H
  · exact ⟨_,P.colourRich (.inr rfl),denseOfNested M h⟩
  exact ⟨_,P.richW,P.denseWall l h⟩

/-- A fixed red edge xy and a fixed alternative v to x on the edge yz.
For any n, we can prescribe n alternatives to y on the edge xz as well,
before choosing infinitely many different completions z of xy. -/
def Abundant :=
  ∃ x y v, Red (M.L x y) ∧ v ≠ x ∧
    ∀ n : ℕ, ∃ J : Finset X, J.card = n ∧ y ∉ J ∧
      Set.Infinite {z | Page M x y z ∧ Page M y z v ∧ ∀ t ∈ J, Page M x z t}

theorem abundantOfEdge {A : X → Prop} (rich : Rich M A) {x y v}
    (ax : A x) (ay : A y) (av : A v) (xy : Red (M.L x y)) (yv : Red (M.L y v))
    (ne : v ≠ x) (inf : Set.Infinite {t | A t ∧ Red (M.L x t)}) : Abundant M := by
  classical
  refine ⟨x,y,v,xy,ne,fun n ↦ ?_⟩
  obtain ⟨J,sub,c⟩ := (inf.sdiff (Set.finite_singleton y)).exists_subset_card_eq n
  refine ⟨J,c,fun m ↦ (sub m).2 rfl,fun fin ↦ ?_⟩
  obtain ⟨z,out,r⟩ := rich (insert x (insert y (insert v (J ∪ fin.toFinset))))
  have good : Page M x y z ∧ Page M y z v ∧ ∀ t ∈ J, Page M x z t :=
    ⟨⟨r x (by simp) ax,r y (by simp) ay⟩,⟨yv,reverseRed M (r v (by simp) av)⟩,
      fun t m ↦ ⟨(sub m).1.2,reverseRed M (r t (by simp [m]) (sub m).1.1)⟩⟩
  exact out (by simp [fin.mem_toFinset.mpr good])

theorem abundant [Nonempty X] : Abundant M := by
  classical
  obtain ⟨A,r,x,y,ax,ay,ne,common | ⟨xy,ix,iy⟩⟩ := richDensePair M
  · obtain ⟨u,au,xu,yu⟩ := common.nonempty
    exact abundantOfEdge M r ax au ay xu (reverseRed M yu) ne.symm
      (fun fin ↦ common (Set.Finite.subset fin fun _ h ↦ ⟨h.1,h.2.1⟩))
  · have inf : Set.Infinite {t | A t ∧ Red (M.L y t)} := iy
    obtain ⟨v,⟨av,yv⟩,out⟩ := inf.exists_notMem_finset {x}
    exact abundantOfEdge M r ax ay av xy yv (fun e ↦ out (by simp [e])) ix

theorem catalogAbundant {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    Abundant (sound.repOfNetwork sat) := by
  have : Nonempty X := ⟨root⟩
  exact abundant _

theorem catalogNotPrivate {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    ¬ PrivateTriangles (sound.repOfNetwork sat) := by
  have : Nonempty X := ⟨root⟩
  obtain ⟨P,_⟩ := avoidSign (sound.repOfNetwork sat) root (.inl rfl)
  exact P.notPrivate

/-- The first alternative of `catalogPrivateGrid` always holds. -/
theorem catalogAlternatives {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    ∃ x y z, Red (R.L x y) ∧ Page R x y z ∧ ¬ Private R x y z ∧
      ¬ Private R x z y ∧ ¬ Private R y z x := by
  have h := catalogNotPrivate sat root
  unfold PrivateTriangles at h
  push Not at h
  exact h

end RACatalog.S0N2.RA79
