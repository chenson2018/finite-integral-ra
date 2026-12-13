/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import Mathlib.Order.Zorn
public import Solution.Theory.RA79.LimitIsolation

/-! # Maximal red supports selected by finitely many positive tests -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
variable {X : Type*} {M : code.Rep X} {A : X → Prop}
  (free : ∀ x y a b, ¬ HalfGraph M x y a b)

include free in
theorem maximalAbove (a : Limit M A) : ∃ B, A ≤ B ∧ Maximal (Limit M) B := by
  refine zorn_le_nonempty₀ {B | Limit M B} ?_ A a
  intro c sub h t m
  have : Nonempty c := ⟨⟨t,m⟩⟩
  obtain ⟨i,top⟩ := directedMaximum free (P := fun j : c ↦ j.val)
    (fun j ↦ sub j.property) h.directedOn.directed_val
  exact ⟨i.val,sub i.property,fun z p ↦ top ⟨z,p⟩⟩

/-- At a maximal support each negative observation can be forced by
finitely many positive observations, uniformly over all limits. -/
theorem forbid (a : Maximal (Limit M) A) {x : X} (n : ¬ A x) :
    ∃ F : Finset X, (∀ t ∈ F, A t) ∧
      ∀ B, Limit M B → (∀ t ∈ F, B t) → ¬ B x := by
  classical
  by_contra! no
  have rich : Rich M (fun y ↦ A y ∨ y = x) := by
    intro G
    obtain ⟨B,b,all,h⟩ := no (G.filter A) fun _ m ↦ (Finset.mem_filter.mp m).2
    obtain ⟨z,o,e⟩ := b G
    refine ⟨z,o,fun t m u ↦ (e t m).mp ?_⟩
    rcases u with v|rfl
    · exact all t (Finset.mem_filter.mpr ⟨m,v⟩)
    exact h
  obtain ⟨B,b,w⟩ := extend rich
  exact n (a.2 b (fun t m ↦ w t (.inl m)) x (w x (.inr rfl)))

include free in
/-- Starting with any finite sample with arbitrarily many common red neighbours,
one can enlarge it to select exactly one maximal limiting neighbourhood. -/
theorem selectMaximum {E : Finset X} (seed : ∃ D, Limit M D ∧ ∀ t ∈ E, D t) :
    ∃ A, Maximal (Limit M) A ∧ ∃ F : Finset X, E ⊆ F ∧ (∀ t ∈ F, A t) ∧
      ∀ B, Limit M B → (∀ t ∈ F, B t) → B ≤ A := by
  classical
  let I := {D : X → Prop // Maximal (Limit M) D ∧ ∀ t ∈ E, D t}
  obtain ⟨D,h,e⟩ := seed
  obtain ⟨C,sub,m⟩ := maximalAbove free h
  have : Nonempty I := ⟨⟨C,m,fun t f ↦ sub t (e t f)⟩⟩
  obtain ⟨i,G,unique⟩ := isolatedLimit free (P := fun j : I ↦ j.val) fun j ↦ j.property.1.1
  have test (x : X) : ∃ U : Finset X, (∀ t ∈ U, i.val t) ∧
      ∀ B, Limit M B → (∀ t ∈ U, B t) → (i.val x ↔ B x) := by
    by_cases p : i.val x
    · exact ⟨{x},by simpa,fun _ _ u ↦ iff_of_true p (u x (by simp))⟩
    obtain ⟨U,q,r⟩ := forbid i.property.1 p
    exact ⟨U,q,fun B b v ↦ iff_of_false p (r B b v)⟩
  choose U yes hit using test
  refine ⟨i.val,i.property.1,E ∪ G.biUnion U,Finset.subset_union_left,?_,?_⟩
  · intro t m
    rcases Finset.mem_union.mp m with l|r
    · exact i.property.2 t l
    obtain ⟨x,_,u⟩ := Finset.mem_biUnion.mp r
    exact yes x t u
  intro B b v
  obtain ⟨T,s,w⟩ := maximalAbove free b
  let j : I := ⟨T,w,fun t m ↦ s t (v t (Finset.mem_union_left _ m))⟩
  have eq : i.val = T := unique j fun x m ↦ hit x T w.1 fun t f ↦
    s t (v t (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,m,f⟩)))
  rwa [eq]

include free in
/-- Membership in the selected support is exactly infinite red degree
among the common red neighbours of the enlarged finite sample. -/
theorem infiniteDegreeTest {E : Finset X} (seed : ∃ D, Limit M D ∧ ∀ t ∈ E, D t) :
    ∃ A, Maximal (Limit M) A ∧ ∃ F : Finset X, E ⊆ F ∧ (∀ t ∈ F, A t) ∧
      ∀ x, A x ↔ Set.Infinite {z | Red (M.L x z) ∧ ∀ t ∈ F, Red (M.L t z)} := by
  classical
  obtain ⟨A,a,F,sub,m,h⟩ := selectMaximum free seed
  refine ⟨A,a,F,sub,m,fun x ↦ ⟨fun ax fin ↦ ?_,fun inf ↦ ?_⟩⟩
  · obtain ⟨z,o,r⟩ := a.1 (insert x (F ∪ fin.toFinset))
    exact o (Finset.mem_insert_of_mem (Finset.mem_union_right _ (fin.mem_toFinset.mpr
      ⟨(r x (by simp)).mp ax,fun t f ↦ (r t (by simp [f])).mp (m t f)⟩)))
  have rich : Rich M (fun y ↦ y = x ∨ y ∈ F) := by
    intro G
    obtain ⟨z,⟨p,q⟩,o⟩ := inf.exists_notMem_finset G
    refine ⟨z,o,fun t _ u ↦ ?_⟩
    rcases u with rfl|f
    · exact p
    exact q t f
  obtain ⟨B,b,w⟩ := extend rich
  exact h B b (fun t f ↦ w t (.inr f)) x (w x (.inl rfl))

end RACatalog.S0N2.RA79.PageCover
