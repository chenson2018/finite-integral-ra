/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PageGrid

/-! # Edges of a page cover avoiding two signed neighbourhoods -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {F : Finset X} {x y z i j : X} {d e : ℕ}

def Avoids (M : code.Rep X) (x : X) (d : ℕ) (i j : X) :=
  M.L x i ≠ d ∧ M.L x j ≠ d ∧
    (d = 1 → ¬ Red (M.L x j)) ∧ (d = 2 → ¬ Red (M.L x i))

theorem Avoids.ofContact (r : Red d) (xz : M.L x z = d) (jz : M.L j z = 1)
    (zi : M.L z i = 1) : Avoids M x d i j := by
  rcases r with rfl|rfl
  · have no := sameRed M (.inl xz) (xz.trans jz.symm)
    exact ⟨fun h ↦ comparable M (.inl rfl) xz h (.inl zi),fun h ↦ no (.inl h),
      fun _ ↦ no,by simp⟩
  have no := sameRed M (.inr xz) (xz.trans (rev (.inl rfl) zi).symm)
  exact ⟨fun h ↦ no (.inr h),fun h ↦ comparable M (.inr rfl) h xz (.inl jz),
    by simp,fun _ ↦ no⟩

variable (cover : ∀ z, ∃ i ∈ F, ∃ j ∈ F, M.L i j = 1 ∧ M.L j z = 1 ∧ M.L z i = 1)
include cover

theorem escape (ne : x ≠ y) (nr : ¬ Red (M.L x y)) (r : Red d) (s : Red e) :
    ∃ i ∈ F, ∃ j ∈ F, M.L i j = 1 ∧ Avoids M x d i j ∧ Avoids M y e i j := by
  obtain ⟨z,h,g⟩ := both r s ne nr
  obtain ⟨i,a,j,c,p,q,t⟩ := cover z
  exact ⟨i,a,j,c,p,Avoids.ofContact r h q t,Avoids.ofContact s g q t⟩

theorem unionRed (cov : ∀ t ∈ F, Red (M.L x t) ∨ Red (M.L y t)) : Red (M.L x y) := by
  by_contra nr
  obtain ⟨z,h,g⟩ : ∃ z, M.L x z = 1 ∧ M.L y z = 1 := by
    by_cases eq : x = y
    · subst y
      obtain ⟨z,h,_⟩ := extreme M (.inl rfl) (.inl rfl) x ∅
      exact ⟨z,h,h⟩
    exact both (.inl rfl) (.inl rfl) eq nr
  obtain ⟨_,_,j,c,_,q,_⟩ := cover z
  exact (cov j c).elim (sameRed M (.inl h) (h.trans q.symm))
    (sameRed M (.inl g) (g.trans q.symm))

/-- Any point seeing the portion of the cover outside a limit
belongs to that limit. -/
theorem forced {A : X → Prop} (a : Limit M A)
    (hit : ∀ t ∈ F, ¬ A t → Red (M.L x t)) : A x := by
  classical
  obtain ⟨y,_,m⟩ := a (insert x F)
  apply (m x (by simp)).mpr
  apply unionRed cover
  intro t h
  by_cases u : A t
  · exact .inr (reverseRed M ((m t (by simp [h])).mp u))
  exact .inl (hit _ h u)

end RACatalog.S0N2.RA79.PageCover
