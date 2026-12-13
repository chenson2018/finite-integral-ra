/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PageEscape

/-! # Two pages covering a signed red neighbourhood -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion

variable {X : Type*} {M : code.Rep X} {d : ℕ} {x u v s t z : X}

/-- Page belonging to the directed edge u,v in orientation d. -/
def OnPage (M : code.Rep X) (d : ℕ) (u v z : X) :=
  M.L v z = d ∧ M.L z u = d

theorem OnPage.reverse (r : Red d) (h : OnPage M d u v z) :
    OnPage M (3 - d) v u z := ⟨rev r h.2,rev r h.1⟩

theorem OnPage.avoids (r : Red d) (h : OnPage M d u v z) (xz : M.L x z = d) :
    ¬ Red (M.L x v) ∧ M.L x u ≠ d :=
  ⟨sameRed M (xz.symm ▸ r) (xz.trans h.1.symm),
    fun xu ↦ comparable M r xz xu (h.2.symm ▸ r)⟩

theorem missPage (r : Red d) (uv : M.L u v = d) (x : X) :
    ∃ z, M.L x z = d ∧ ¬ OnPage M d u v z := by
  by_cases e : x = u
  · subst x
    obtain ⟨z,uz,_⟩ := extreme M r (.inl rfl) u ∅
    exact ⟨z,uz,fun h ↦ (OnPage.avoids r h uz).1 (uv.symm ▸ r)⟩
  obtain ⟨z,xz,q⟩ := bracket M r (.inl rfl) e
  exact ⟨z,xz,fun h ↦ rb (rr r) (.inl rfl) ((rev r h.2).symm.trans q)⟩

theorem twoPageCross (r : Red d) (uv : M.L u v = d) (st : M.L s t = d)
    (cover : ∀ z, M.L x z = d → OnPage M d u v z ∨ OnPage M d s t z) :
    M.L v s ≠ d ∧ M.L t v ≠ d := by
  obtain ⟨y,xy,n⟩ := missPage r st x
  have nr := (OnPage.avoids r ((cover y xy).resolve_right n) xy).1
  by_cases e : x = v
  · subst v
    obtain ⟨z,xz,m⟩ := missPage r uv x
    obtain ⟨a,c⟩ := OnPage.avoids r ((cover z xz).resolve_left m) xz
    exact ⟨c,fun h ↦ a (reverseRed M (h.symm ▸ r))⟩
  obtain ⟨z,xz,vz⟩ := both r (rr r) e nr
  have zv := (rev (rr r) vz).trans (rd r)
  have p := (cover z xz).resolve_left fun a ↦ by have := a.1; unfold Red at r; omega
  exact ⟨fun vs ↦ comparable M r zv p.2 (vs.symm ▸ r),
    fun tv ↦ comparable M r p.1 tv (zv.symm ▸ r)⟩

/-- No endpoint of either covering edge completes the other edge. -/
theorem twoPages (r : Red d) (uv : M.L u v = d) (st : M.L s t = d)
    (cover : ∀ z, M.L x z = d → OnPage M d u v z ∨ OnPage M d s t z) :
    ¬ OnPage M d s t u ∧ ¬ OnPage M d s t v ∧
    ¬ OnPage M d u v s ∧ ¬ OnPage M d u v t := by
  obtain ⟨a,b⟩ := twoPageCross r uv st cover
  obtain ⟨c,e⟩ := twoPageCross r st uv (fun z h ↦ (cover z h).symm)
  exact ⟨fun h ↦ c h.1,fun h ↦ b h.1,fun h ↦ a h.1,fun h ↦ e h.1⟩

end RACatalog.S0N2.RA79.PageCover
