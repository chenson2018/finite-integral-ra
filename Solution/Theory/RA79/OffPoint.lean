/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Signed
public import Solution.Theory.RA79.Deletion

/-! # Three colours off one vertex of 79₈₃ -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion

/-- The value assigned to e is immaterial. -/
def OffPoint {X : Type*} (M : code.Rep X) (e : X) (k : X → Fin 3) :=
  ∀ ⦃x y⦄, x ≠ e → y ≠ e → Red (M.L x y) → k x ≠ k y

namespace OffPoint
variable {X : Type*} {M : code.Rep X} {e x y : X} {k : X → Fin 3} {i j : Fin 3}
  {d : ℕ} (p : OffPoint M e k)
include p

theorem mono (i : Fin 3) : Block M (fun t ↦ t ≠ e ∧ k t = i) :=
  fun _ u ↦ ⟨1,.inl rfl,fun _ v r ↦ p u.1 v.1 (.inl r) (u.2.trans v.2.symm)⟩

/-- At only finitely many points can one sign miss another colour. -/
theorem few (i : Fin 3) :
    Set.Finite {x | x ≠ e ∧ k x ≠ i ∧
      ∃ d, Red d ∧ ∀ y, y ≠ e → k y = i → M.L x y ≠ d} := by
  classical
  have small (j : Fin 3) : Set.Finite {x | ∃ d, Red d ∧
      ∀ y, M.L x y = d → y ∈ ({e} : Finset X) ∨ y ≠ e ∧ k y = j} :=
    finiteSide M {e} (fun _ t ↦ t) (p.mono j)
  apply (Set.finite_iUnion small).subset
  rintro x ⟨o,n,d,r,a⟩
  obtain ⟨j,u,v⟩ := (show ∀ i k : Fin 3, ∃ j, j ≠ i ∧ j ≠ k by decide) i (k x)
  refine Set.mem_iUnion.mpr ⟨j,d,r,fun y xy ↦ ?_⟩
  by_cases b : y = e
  · exact .inl (Finset.mem_singleton.mpr b)
  have := p o b (xy.symm ▸ r)
  have : k y ≠ i := fun f ↦ a y b f xy
  exact .inr ⟨b,by omega⟩

/-- If x misses a sign to i, it is red to the entire third class j.
A blue pair with j would need two different exceptional witnesses. -/
private theorem full (o : x ≠ e) (n : k x ≠ i) (r : Red d)
    (a : ∀ y, y ≠ e → k y = i → M.L x y ≠ d)
    (b : y ≠ e) (u : k y ≠ k x) (v : k y ≠ i) : Red (M.L x y) := by
  by_contra nr
  have ne : x ≠ y := fun f ↦ u (congrArg k f.symm)
  have only {z} (xz : M.L x z = d) (yz : Red (M.L y z)) : z = e := by
    by_contra h
    have := p o h (xz.symm ▸ r)
    have := p b h yz
    exact a z h (by omega) xz
  obtain ⟨s,g,h⟩ := both r (.inl rfl) ne nr
  obtain ⟨t,l,m⟩ := both r (.inr rfl) ne nr
  rw [only g (.inl h)] at h
  rw [only l (.inr m)] at m
  omega

private theorem scarce (o : x ≠ e) (n : k x ≠ i) (r : Red d)
    (a : ∀ y, y ≠ e → k y = i → M.L x y ≠ d) :
    Set.Finite {y | y ≠ e ∧ k y = i ∧ Red (M.L x y)} := by
  obtain ⟨j,u,v⟩ := (show ∀ i k : Fin 3, ∃ j, j ≠ i ∧ j ≠ k by decide) i (k x)
  apply (p.few j).subset
  rintro y ⟨b,t,h⟩
  obtain ⟨f,q,miss⟩ := neighbourhood M x y (reverseRed M h)
  exact ⟨b,by omega,f,q,fun z c l ↦
    miss z (reverseRed M (p.full o n r a c (by omega) (by omega)))⟩

/-- Every ordinary vertex sees both signs in each of the other two
ordinary colours. The exception cannot supply both kinds of triangle. -/
theorem signed (o : x ≠ e) (n : k x ≠ i) (r : Red d) :
    ∃ y, y ≠ e ∧ k y = i ∧ M.L x y = d := by
  classical
  by_contra! a
  obtain ⟨j,u,v⟩ := (show ∀ i k : Fin 3, ∃ j, j ≠ i ∧ j ≠ k by decide) i (k x)
  let I : Set X := {y | y ≠ e ∧ k y = i ∧ Red (M.L x y)}
  have fin : I.Finite := p.scarce o n r a
  let J (y : X) : Set X := {z | z ≠ e ∧ k z = j ∧ Red (M.L y z)}
  have tails (y) (hy : y ∈ I) : (J y).Finite := by
    obtain ⟨b,t,h⟩ := hy
    obtain ⟨f,q,miss⟩ := neighbourhood M x y (reverseRed M h)
    exact p.scarce b (by omega : k y ≠ j) q fun z c l ↦
      miss z (reverseRed M (p.full o n r a c (by omega) (by omega)))
  let E := insert e (fin.toFinset ∪ (fin.biUnion tails).toFinset)
  have force (c) (s : Red c) : M.L x e = 3-c := by
    obtain ⟨z,xz,hi⟩ := extreme M s (.inl rfl) x E
    have out : z ∉ E := by
      intro m
      have := hi z m
      rw [M.L_self] at this
      unfold Red at this
      omega
    have ze : z ≠ e := fun h ↦ out (by simp [E,h])
    have ni : k z ≠ i := fun t ↦ out (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (fin.mem_toFinset.mpr ⟨ze,t,xz.symm ▸ s⟩)))
    have := p o ze (xz.symm ▸ s)
    obtain ⟨y,zy,yx⟩ := complete s xz
    have ye : y = e := by
      by_contra m
      have := p ze m (zy.symm ▸ s)
      have := p m o (yx.symm ▸ s)
      have yi : y ∈ I := ⟨m,by omega,reverseRed M (yx.symm ▸ s)⟩
      apply out
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      exact (fin.biUnion tails).mem_toFinset.mpr
        (Set.mem_biUnion yi (show z ∈ J y from ⟨ze,by omega,reverseRed M (zy.symm ▸ s)⟩))
    exact ye ▸ rev s yx
  have := force 1 (.inl rfl)
  have := force 2 (.inr rfl)
  omega

end OffPoint
end RACatalog.S0N2.RA79
