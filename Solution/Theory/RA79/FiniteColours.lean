/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Disjoint
public import Solution.Theory.RA79.OffPoint
public import Solution.Theory.RA79.Colours
public import Solution.Theory.RA79.Deletion

/-! # Three colours outside a finite set of 79₈₃ -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion

/-- The values assigned on E are immaterial. -/
def OffFinite {X : Type*} (M : code.Rep X) (E : Finset X) (k : X → Fin 3) :=
  ∀ ⦃x y⦄, x ∉ E → y ∉ E → Red (M.L x y) → k x ≠ k y

namespace OffFinite
variable {X : Type*} {M : code.Rep X} {E : Finset X} {x y : X} {k : X → Fin 3} {i j : Fin 3}
  {d : ℕ} (p : OffFinite M E k)
include p

theorem mono (i : Fin 3) : Block M (fun t ↦ t ∉ E ∧ k t = i) :=
  fun _ u ↦ ⟨1,.inl rfl,fun _ v r ↦ p u.1 v.1 (.inl r) (u.2.trans v.2.symm)⟩

/-- At only finitely many points can one sign miss another colour. -/
theorem few (i : Fin 3) :
    Set.Finite {x | x ∉ E ∧ k x ≠ i ∧
      ∃ d, Red d ∧ ∀ y, y ∉ E → k y = i → M.L x y ≠ d} := by
  classical
  have small (j : Fin 3) : Set.Finite {x | ∃ d, Red d ∧
      ∀ y, M.L x y = d → y ∈ E ∨ y ∉ E ∧ k y = j} :=
    finiteSide M E (fun _ t ↦ t) (p.mono j)
  apply (Set.finite_iUnion small).subset
  rintro x ⟨o,n,d,r,a⟩
  obtain ⟨j,u,v⟩ := (show ∀ i k : Fin 3, ∃ j, j ≠ i ∧ j ≠ k by decide) i (k x)
  refine Set.mem_iUnion.mpr ⟨j,d,r,fun y xy ↦ ?_⟩
  by_cases b : y ∈ E
  · exact .inl b
  have := p o b (xy.symm ▸ r)
  have : k y ≠ i := fun f ↦ a y b f xy
  exact .inr ⟨b,by omega⟩

omit p in
theorem extreme_ne {G : Finset X} {b : ℕ} {x : X} (mem : E ⊆ G)
    (blue : b = 3 ∨ b = 4) (s : Extreme M G b x) : x ∉ E := by
  intro m
  have := s x (mem m)
  rw [M.L_self] at this
  unfold Red at this
  omega

omit p in
theorem return_ne {G : Finset X} {l h w : X} (mem : E ⊆ G) (r : Return M G l h w) :
    l ∉ E ∧ h ∉ E ∧ w ∉ E := by
  refine ⟨extreme_ne mem (.inr rfl) r.low,extreme_ne mem (.inl rfl) r.high,?_⟩
  intro m
  have t := r.high w (mem m)
  rw [flip M (.inl rfl) r.up] at t
  unfold Red at t
  omega

def Cuts (M : code.Rep X) (E : Finset X) (k : X → Fin 3) :=
  ∀ T : Finset X,
    ∃ F G : Finset X, (∀ ⦃x⦄, x ∈ T → x ∉ E → x ∈ F) ∧ T ⊆ G ∧
      (∀ ⦃x⦄, x ∈ F → x ∉ E) ∧ E ⊆ G ∧ F ⊆ G ∧ (∀ i, ∃ x ∈ F, k x = i) ∧
      ∀ l h w, Return M G l h w →
        (k w = k h ∧ Mixed M k F h ∧ Pure M k F l (k h)) ∨
        (k w = k l ∧ Mixed M k F l ∧ Pure M k F h (k l))

theorem enlarge {F : Finset X} (sub : E ⊆ F) : OffFinite M F k :=
  fun _ _ x y ↦ p (fun m ↦ x (sub m)) (fun m ↦ y (sub m))

def Signed (M : code.Rep X) (E : Finset X) (k : X → Fin 3) (x : X) :=
  ∀ i, k x ≠ i → ∀ d, Red d → ∃ y, y ∉ E ∧ k y = i ∧ M.L x y = d

theorem signs : ∃ F : Finset X, E ⊆ F ∧ ∀ ⦃x⦄, x ∉ F → Signed M E k x := by
  classical
  let S := Finset.univ.biUnion fun i ↦ (p.few i).toFinset
  refine ⟨E ∪ S,Finset.subset_union_left,fun x n i h d rd ↦ ?_⟩
  by_contra! no
  exact n (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    (p.few i).mem_toFinset.mpr ⟨fun a ↦ n (Finset.mem_union_left _ a),h,d,rd,no⟩⟩))

theorem blueTest :
    ∃ F : Finset X, E ⊆ F ∧ ∀ ⦃x⦄, x ∉ F → ∀ i, k x ≠ i →
      ∃ y, y ∉ E ∧ k y = i ∧ ¬ Red (M.L x y) := by
  obtain ⟨A,s,a⟩ := p.signs
  obtain ⟨F,t,f⟩ := (p.enlarge s).signs
  refine ⟨F,s.trans t,fun x o i n ↦ ?_⟩
  obtain ⟨j,u,v⟩ := (show ∀ i k : Fin 3, ∃ j, j ≠ i ∧ j ≠ k by decide) i (k x)
  obtain ⟨z,oz,hz,xz⟩ := f o j v.symm 2 (.inr rfl)
  obtain ⟨y,oy,hy,zy⟩ := a oz i (hz ▸ u : k z ≠ i) 1 (.inl rfl)
  have zx : M.L z x = 1 := rev (d := 2) (.inr rfl) xz
  exact ⟨y,oy,hy,comparable M (.inl rfl) zx zy⟩

end OffFinite
end RACatalog.S0N2.RA79
