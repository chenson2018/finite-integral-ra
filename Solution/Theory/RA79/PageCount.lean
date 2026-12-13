/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PageMinimum

/-! # At least six pages in any cover of a nonempty representation -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion

variable {X ι : Type*} {M : code.Rep X} {d : ℕ} {u v : ι → X} {F : Finset ι}
  {i j k : ι} {x : X}

/-- A list of edges in either red orientation. Repetition is allowed. -/
structure Family (M : code.Rep X) (d : ℕ) (F : Finset ι) (u v : ι → X) : Prop where
  red : Red d
  edge : ∀ i ∈ F, M.L (u i) (v i) = d
  cover : ∀ x, ∃ i ∈ F, OnPage M d (u i) (v i) x

namespace Family

variable (a : Family M d F u v)
include a

theorem reverse : Family M (3 - d) F v u := by
  refine ⟨rr a.red,fun i m ↦ rev a.red (a.edge i m),fun x ↦ ?_⟩
  obtain ⟨i,m,p⟩ := a.cover x
  exact ⟨i,m,OnPage.reverse a.red p⟩

/-- Any collection of pages accounting for the entire signed
neighbourhood of one point contains three distinct indices. -/
theorem three (x : X) :
    ∃ i j k, i ∈ F ∧ j ∈ F ∧ k ∈ F ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ l, l = i ∨ l = j ∨ l = k → ¬ Red (M.L x (v l)) ∧ M.L x (u l) ≠ d := by
  classical
  obtain ⟨y,xy,_⟩ := extreme M a.red (.inl rfl) x ∅
  obtain ⟨i,m,p⟩ := a.cover y
  obtain ⟨z,xz,n⟩ := missPage a.red (a.edge i m) x
  obtain ⟨j,g,q⟩ := a.cover z
  have further : ¬ ∀ z, M.L x z = d → OnPage M d (u i) (v i) z ∨ OnPage M d (u j) (v j) z :=
    noTwo a.red (a.edge i m) (a.edge j g)
  push Not at further
  obtain ⟨w,xw,b,c⟩ := further
  obtain ⟨k,h,t⟩ := a.cover w
  refine ⟨i,j,k,m,g,h,fun e ↦ n (e.symm ▸ q),fun e ↦ b (e.symm ▸ t),
    fun e ↦ c (e.symm ▸ t),fun l e ↦ ?_⟩
  rcases e with rfl|rfl|rfl
  · exact OnPage.avoids a.red p xy
  · exact OnPage.avoids a.red q xz
  exact OnPage.avoids a.red t xw

/-- Count in the opposite orientation. For each point there are
three tails nonred to it whose heads do not point to it. -/
theorem free (x : X) :
    ∃ E : Finset ι, E ⊆ F ∧ E.card = 3 ∧
      ∀ i ∈ E, ¬ Red (M.L (u i) x) ∧ M.L (v i) x ≠ d := by
  classical
  obtain ⟨i,j,k,m,g,h,e,f,t,r⟩ := a.reverse.three x
  refine ⟨{i,j,k},by simp [Finset.insert_subset_iff,m,g,h],by simp [e,f,t],fun l s ↦ ?_⟩
  obtain ⟨n,b⟩ := r l (by simpa using s)
  exact ⟨fun p ↦ n (reverseRed M p),fun p ↦ b (rev a.red p)⟩

theorem bound (x : X) (S : Finset ι) (sub : S ⊆ F)
    (hit : ∀ i ∈ S, Red (M.L (u i) x) ∨ M.L (v i) x = d) :
    S.card + 3 ≤ F.card := by
  classical
  obtain ⟨E,e,size,ok⟩ := a.free x
  have dis : Disjoint S E := Finset.disjoint_left.mpr fun i h k ↦
    (hit i h).elim (ok i k).1 (ok i k).2
  rw [← size,← Finset.card_union_of_disjoint dis]
  exact Finset.card_le_card (Finset.union_subset sub e)

/-- A common target of two tails lies on a third page. -/
theorem target (nr : ¬ Red (M.L (u i) (u j))) :
    ∃ x k, k ∈ F ∧ k ≠ i ∧ k ≠ j ∧ M.L (u i) x = d ∧ M.L (u j) x = d ∧
      OnPage M d (u k) (v k) x := by
  obtain ⟨x,p,q⟩ := commonTarget a.red nr
  obtain ⟨k,h,t⟩ := a.cover x
  have miss : M.L (u k) x ≠ d := by
    have := rev a.red t.2
    have r := a.red
    unfold Red at r
    omega
  exact ⟨x,k,h,fun e ↦ miss (e.symm ▸ p),fun e ↦ miss (e.symm ▸ q),p,q,t⟩

theorem six [Nonempty X] : 6 ≤ F.card := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,h,_⟩ := a.cover x
  obtain ⟨E,sub,size,ok⟩ := a.free (u i)
  obtain ⟨j,g,n⟩ : ∃ j ∈ E, j ≠ i := by
    by_contra! bad
    have one : E ⊆ {i} := fun j m ↦ Finset.mem_singleton.mpr (bad j m)
    have := Finset.card_le_card one
    rw [size,Finset.card_singleton] at this
    omega
  obtain ⟨y,k,m,e,f,p,q,t⟩ := a.target (ok j g).1
  have b := a.bound y {k,j,i} (by simp [Finset.insert_subset_iff,m,sub g,h]) (by
    intro l a'
    simp only [Finset.mem_insert,Finset.mem_singleton] at a'
    rcases a' with rfl|rfl|rfl
    · exact .inr t.1
    · exact .inl (p.symm ▸ a.red)
    exact .inl (q.symm ▸ a.red))
  simpa [e,f,n] using b

end Family
end RACatalog.S0N2.RA79.PageCover
