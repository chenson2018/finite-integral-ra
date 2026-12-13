/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MiddleSigns
public import Solution.Theory.RA79.PageEquality
public import Solution.Theory.RA79.SixPages

/-! # Two middle pages with distinct tails and heads for either return sign -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X ι : Type*} {M : code.Rep X} {d e : ℕ} {F : Finset ι} {u v : ι → X}

/-- The sign e is measured from the low point to the high point. -/
def MiddlePage (M : code.Rep X) (d e : ℕ) (u v : X) :=
  ∀ D : Finset X, ∃ l h w, Return M D l h w ∧ M.L l h = e ∧ OnPage M d u v w

namespace Family
variable (a : Family M d F u v)
include a

/-- For each signed neighbourhood there is a fixed recurring middle
page whose two defining neighbourhoods both miss the prescribed high
points in a recurring triple. -/
theorem middleAvoid (r : Red e) (x : X) {c : ℕ} (s : Red c) :
    ∃ k ∈ F, MiddlePage M d e (u k) (v k) ∧
      (c = d → v k ≠ x) ∧ (c = 3 - d → u k ≠ x) := by
  classical
  have : Nonempty X := ⟨x⟩
  obtain ⟨G,g⟩ := window M {x}
  obtain ⟨i,_,j,_,k,m,p,_⟩ := a.recurring
    (P := fun _ l h _ ↦ M.L x h = c ∧ M.L l h = e) (by
      intro D
      obtain ⟨h,xh,hi⟩ := extreme M s (.inl rfl) x D
      obtain ⟨l,w,ret,hl⟩ := fromHigh hi (rr r)
      exact ⟨l,h,w,ret,fun _ _ ↦ ⟨xh,(rev (rr r) hl).trans (rd r)⟩⟩)
  have get (D : Finset X) : ∃ l h w, Return M D l h w ∧ M.L l h = e ∧
      OnPage M d (u k) (v k) w ∧ M.L x h = c := by
    obtain ⟨l,h,w,t,_,_,q,a⟩ := p (insert x D)
    obtain ⟨xh,lh⟩ := a x (Finset.mem_insert_self _ _)
    exact ⟨l,h,w,smallerReturn t (Finset.subset_insert _ _),lh,q,xh⟩
  obtain ⟨l,h,w,t,_,q,xh⟩ := get G
  have miss : M.L x w ≠ c := by
    intro xw
    have z := (g.beyond (Finset.mem_singleton_self _) s xh (.inl rfl) t.high).2 l h w t xw
    rw [flip M (.inl rfl) t.up] at z
    contradiction
  refine ⟨k,m,fun D ↦ ?_,fun b f ↦ miss ?_,fun b f ↦ miss ?_⟩
  · obtain ⟨l,h,w,t,e,q,_⟩ := get D
    exact ⟨l,h,w,t,e,q⟩
  · rw [← f,b,q.1]
  rw [← f,b,rev a.red q.2]

theorem middleMatching [Nonempty X] (r : Red e) :
    ∃ i ∈ F, ∃ j ∈ F, u i ≠ u j ∧ v i ≠ v j ∧
      MiddlePage M d e (u i) (v i) ∧ MiddlePage M d e (u j) (v j) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,m,p,_⟩ := a.middleAvoid r x a.red
  obtain ⟨j,n,q,_,f⟩ := a.middleAvoid r (u i) (rr a.red)
  obtain ⟨k,g,t,b,_⟩ := a.middleAvoid r (v i) a.red
  by_cases h : v j = v i
  · by_cases c : u k = u i
    · exact ⟨j,n,k,g,by rw [c]; exact f rfl,by rw [h]; exact (b rfl).symm,q,t⟩
    exact ⟨k,g,i,m,c,b rfl,t,p⟩
  exact ⟨j,n,i,m,f rfl,h,q,p⟩

end Family

theorem family (p : PageCover M) :
    ∃ E : Finset (X × X), Family M 1 E Prod.fst Prod.snd := by
  classical
  obtain ⟨A,h⟩ := p
  refine ⟨(A ×ˢ A).filter (fun e ↦ M.L e.1 e.2 = 1),.inl rfl,
    fun _ m ↦ (Finset.mem_filter.mp m).2,fun x ↦ ?_⟩
  obtain ⟨i,m,j,n,a,b,c⟩ := h x
  exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨m,n⟩,a⟩,b,c⟩

/-- A single finite set of edges supplies both end matchings and
both signed middle matchings. -/
theorem matchingsOfSix [Nonempty X] (s : ExactPalette M 6) :
    ∃ F : Finset (X × X), Family M 1 F Prod.fst Prod.snd ∧ 6 ≤ F.card ∧
      (∀ b, Blue b → ∃ E : Finset (X × X), E ⊆ F ∧ E.card = 3 ∧
        Set.InjOn Prod.fst (E : Set (X × X)) ∧ Set.InjOn Prod.snd (E : Set (X × X)) ∧
        ∀ i ∈ E, Persistent M 1 b i.1 i.2) ∧
      ∀ e, Red e → ∃ i ∈ F, ∃ j ∈ F, i.1 ≠ j.1 ∧ i.2 ≠ j.2 ∧
        MiddlePage M 1 e i.1 i.2 ∧ MiddlePage M 1 e j.1 j.2 := by
  obtain ⟨F,a⟩ := family (pageCoverOfSix s)
  exact ⟨F,a,a.six,fun _ k ↦ a.matching k,fun _ r ↦ a.middleMatching r⟩

end RACatalog.S0N2.RA79.PageCover
