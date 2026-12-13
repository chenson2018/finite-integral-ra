/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import Mathlib.Data.Finset.Order
public import Solution.Theory.RA79.PositiveLimits

/-! # Positive tests from a family of limiting neighbourhoods -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Filter
variable {X ι : Type*} {M : code.Rep X} {A : X → Prop} {P : ι → X → Prop}
  (free : ∀ x y a b, ¬ HalfGraph M x y a b)

/-- The neighbourhood A is in the pointwise closure of P. -/
def Approximates (P : ι → X → Prop) (A : X → Prop) :=
  ∀ F : Finset X, ∃ i, ∀ t ∈ F, A t ↔ P i t

theorem Approximates.lift {D} (h : Approximates P A) (a : ∀ i, From M (P i) D) :
    From M A D := by
  intro F
  obtain ⟨i,u⟩ := h F
  obtain ⟨z,o,d,t⟩ := a i F
  exact ⟨z,o,d,fun x m ↦ (u x m).trans (t x m)⟩

theorem Limit.allFrom (h : Limit M A) : From M A (fun _ ↦ True) := by
  intro F
  obtain ⟨z,o,p⟩ := h F
  exact ⟨z,o,trivial,p⟩

theorem Approximates.limit (h : Approximates P A) (a : ∀ i, Limit M (P i)) : Limit M A :=
  (h.lift fun i ↦ (a i).allFrom).limit

theorem Limit.both [Nonempty X] (h : Limit M A) : (∃ x, A x) ∧ ∃ y, ¬ A y := by
  obtain ⟨F,_,hit⟩ := dominatingAway M ∅
  obtain ⟨z,_,t⟩ := h F
  obtain ⟨x,m,r⟩ := hit z
  obtain ⟨y,_,n⟩ := blueOutside M (.inl rfl) h.allFrom.block z
  exact ⟨⟨x,(t x m).mpr (reverseRed M r)⟩,y,n⟩

variable {α : Type*} {f : Ultrafilter α} {x y : α → X}

private def Distinguishes (M : code.Rep X) (x y : α → X) (t : X) (i : α) :=
  Red (M.L (x i) t) ∧ ¬ Red (M.L (y i) t)

include free in
/-- If typical pairs do not separate on A, arbitrarily accurate realizations
of A can be chosen on which typical pairs still do not separate. -/
private theorem transfer [Nonempty X] (a : Limit M A)
    (bad : ∀ᶠ i in (f : Filter α), A (x i) → A (y i)) :
    From M A (fun t ↦ ∀ᶠ i in (f : Filter α), ¬ Distinguishes M x y t i) := by
  classical
  by_contra no
  let D (t) := ∀ᶠ i in (f : Filter α), Distinguishes M x y t i
  have hit : From M A D := by
    intro F
    by_contra none
    simp only [not_exists] at none
    apply no
    intro E
    obtain ⟨t,o,w⟩ := a (F ∪ E)
    have outside : t ∉ F := fun h ↦ o (Finset.mem_union_left _ h)
    have n := none t
    have nd : ¬ D t := fun h ↦ n ⟨outside,h,fun u m ↦ w u (Finset.mem_union_left _ m)⟩
    exact ⟨t,fun m ↦ o (Finset.mem_union_right _ m),
      Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp nd),
      fun u m ↦ w u (Finset.mem_union_right _ m)⟩
  obtain ⟨F,d,p⟩ := hit.positiveTest free
  have all : ∀ᶠ i in (f : Filter α), ∀ t ∈ F, Distinguishes M x y t i :=
    (eventually_all_finset F).mpr d
  obtain ⟨i,b,h⟩ := (bad.and all).exists
  obtain ⟨⟨u,au⟩,v,nv⟩ := a.both
  by_cases e : A (x i)
  · obtain ⟨t,m,r,_⟩ := p _ _ (b e) nv
    exact (h t m).2 r
  obtain ⟨t,m,_,n⟩ := p _ _ au e
  exact n (h t m).1

include free in
/-- A finite subfamily distinguishes all members of A from all nonmembers
in the positive direction. The family can consist entirely of limits. -/
theorem Approximates.positiveTest (h : Approximates P A) (a : ∀ i, Limit M (P i)) :
    ∃ S : Finset ι, ∀ u v, A u → ¬ A v → ∃ i ∈ S, P i u ∧ ¬ P i v := by
  classical
  by_contra! no
  choose x y yes miss bad using no
  have : Nonempty X := ⟨x ∅⟩
  let f := Ultrafilter.of (atTop : Filter (Finset ι))
  have b (i : ι) : ∀ᶠ J in (f : Filter (Finset ι)), P i (x J) → P i (y J) :=
    ((eventually_ge_atTop ({i} : Finset ι)).filter_mono (Ultrafilter.of_le _)).mono
      fun J sub ↦ bad J i (sub (Finset.mem_singleton_self _))
  obtain ⟨F,d,p⟩ := (h.lift fun i ↦ transfer free (a i) (b i)).positiveTest free
  have all : ∀ᶠ J in (f : Filter (Finset ι)), ∀ t ∈ F, ¬ Distinguishes M x y t J :=
    (eventually_all_finset F).mpr d
  obtain ⟨J,w⟩ := all.exists
  obtain ⟨t,m,r,n⟩ := p _ _ (yes J) (miss J)
  exact w t m ⟨r,n⟩

include free in
theorem directedMaximum [Nonempty ι] (a : ∀ i, Limit M (P i)) (d : Directed (· ≤ ·) P) :
    ∃ i, ∀ j, P j ≤ P i := by
  classical
  let U (x : X) := ∃ i, P i x
  have h : Approximates P U := by
    intro F
    choose! f g using (show ∀ x, U x → ∃ i, P i x from fun _ u ↦ u)
    obtain ⟨i,t⟩ := Directed.finset_le d (F.image f)
    exact ⟨i,fun x m ↦ ⟨fun u ↦ t _ (Finset.mem_image_of_mem _ m) _ (g x u),fun p ↦ ⟨i,p⟩⟩⟩
  obtain ⟨S,test⟩ := h.positiveTest free a
  obtain ⟨i,b⟩ := Directed.finset_le d S
  refine ⟨i,fun j x p ↦ ?_⟩
  have : Nonempty X := ⟨x⟩
  obtain ⟨y,no⟩ := ((h.limit a).both).2
  obtain ⟨k,m,u,_⟩ := test x y ⟨j,p⟩ no
  exact b k m x u

include free in
theorem directedMinimum [Nonempty ι] (a : ∀ i, Limit M (P i)) (d : Directed (· ≥ ·) P) :
    ∃ i, ∀ j, P i ≤ P j := by
  classical
  let I (x : X) := ∀ i, P i x
  have h : Approximates P I := by
    intro F
    choose! f g using (show ∀ x, ¬ I x → ∃ i, ¬ P i x from fun _ u ↦ not_forall.mp u)
    obtain ⟨i,t⟩ := Directed.finset_le d (F.image f)
    refine ⟨i,fun x m ↦ ⟨fun u ↦ u i,fun p ↦ ?_⟩⟩
    by_contra n
    exact g x n (t _ (Finset.mem_image_of_mem _ m) x p)
  obtain ⟨S,test⟩ := h.positiveTest free a
  obtain ⟨i,b⟩ := Directed.finset_le d S
  refine ⟨i,fun j x p ↦ ?_⟩
  have : Nonempty X := ⟨x⟩
  obtain ⟨y,yes⟩ := ((h.limit a).both).1
  by_contra n
  obtain ⟨k,m,_,u⟩ := test y x yes fun q ↦ n (q j)
  exact u (b k m x p)

end RACatalog.S0N2.RA79.PageCover
