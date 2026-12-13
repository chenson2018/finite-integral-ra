/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LocalContact

/-! # Internal directions with only one extreme endpoint -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C : Vertex M} {b c d : ℕ}

/-- Irreflexivity needs no half-graph restriction. Two samples in
the support contradict independence of the intersection. -/
theorem noSelf (A : Vertex M) : ¬ A.Adj A := by
  classical
  intro h
  obtain ⟨x,_,u,_⟩ := h ∅
  obtain ⟨y,_,v,t⟩ := h {x}
  exact From.independentIntersection h A.property x y ⟨u,u⟩ ⟨v,v⟩ ((t x (by simp)).mp u)

/-- The realization in B must also sample A at the specified end. -/
def EndInside (A B : Vertex M) (b d : ℕ) :=
  EndFrom M A.val (B.InternalAt d) b

theorem EndInside.inside (a : EndInside A B b d) : A.Inside B d :=
  EndFrom.fromSupport a

theorem EndInside.reverse (a : EndInside A B b d) (all : EndAgreement M) : B.Adj A := by
  have h : EndFrom M A.val B.val b := by
    intro F
    obtain ⟨x,o,u,t⟩ := a F
    exact ⟨x,o,u.1,t⟩
  exact (h.force all).fromLimit B.property

theorem EndInside.opposed (c : EndInside B A b d) (all : EndReflection M)
    (k : Blue b) (a : A.Inside B d) (r : Red d) : False := by
  classical
  obtain ⟨F,h,t⟩ := EndFrom.positiveCover all k c
  choose p g using fun y : ↥F ↦ (h y y.property).2
  obtain ⟨x,_,⟨_,z,bz,e⟩,u⟩ := a (F ∪ Finset.univ.image p)
  obtain ⟨y,m,zy⟩ := t z bz
  let i : ↥F := ⟨y,m⟩
  have yx := (u y (Finset.mem_union_left _ m)).mp (h y m).1
  have px := (u (p i) (Finset.mem_union_right _
    (Finset.mem_image_of_mem p (Finset.mem_univ i)))).mp (g i).1
  have s : M.L y x = 3 - d := (cyc r (g i).2 yx px).1
  exact comparable M r e ((rev (rr r) s).trans (rd r)) zy

/-- A direction realized at one end inside the middle support transfers
from the middle to the other end. Only the first realization is extreme. -/
theorem EndInside.across (h : EndInside B C b d) (all : EndAgreement M) (k : Blue b)
    (r : Red d) (cover : ∀ x, A.val x ∨ B.val x ∨ C.val x) (ca : C.Adj A)
    (a : A.EndAt c) (l : Blue c) (e : B.EndAt b) : C.Inside A d := by
  classical
  have n : ¬ C.Inside B d := fun t ↦ h.opposed all.reflect k t r
  obtain ⟨F,f⟩ := not_forall.mp n
  obtain ⟨E,g⟩ := (EndLimit.testOrdinary a all l C.property).both
    (EndLimit.testOrdinary e all k C.property)
  have s := C.property.finiteExceptions
  intro T
  obtain ⟨w,o,t⟩ := C.property (F ∪ E ∪ T ∪ s.toFinset)
  obtain ⟨aw,bw⟩ := g w (fun m ↦ o (by simp [m])) (fun x m ↦ t x (by simp [m]))
  have ext : External M C.val w := by
    by_contra bad
    exact o (Finset.mem_union_right _ (s.mem_toFinset.mpr bad))
  obtain ⟨p,cp,wp⟩ := ext d r
  have bp : ¬ B.val p := fun u ↦ f ⟨w,fun m ↦ o (by simp [m]),
    ⟨bw.mpr (h.reverse all),p,u,wp⟩,fun x m ↦ t x (by simp [m])⟩
  exact ⟨w,fun m ↦ o (by simp [m]),⟨aw.mpr ca,p,
    (cover p).resolve_right (fun u ↦ u.elim bp cp),wp⟩,fun x m ↦ t x (by simp [m])⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
