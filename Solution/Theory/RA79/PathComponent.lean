/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathOrdering
public import Solution.Theory.RA79.PathTreeLengths

/-!
# Canonical shapes of components in the forest

Any longest path orders its component, after a possible reversal.
The resulting list gives the exact vertex, edge and sign data.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion SimpleGraph
variable {X : Type*} {M : code.Rep X} {b n m : ℕ} {p q : ℕ → Node M b}
  {c : Part M b} {extra : Bool} {y : Node M b}

namespace Longest

theorem congr (a : Longest p n) (eq : ∀ i ≤ n, q i = p i) : Longest q n := by
  refine ⟨⟨?_,?_⟩,fun t u ↦ a.maximal t (by rwa [eq 0 (Nat.zero_le _)] at u)⟩
  · intro i hi j hj h
    rw [eq i hi,eq j hj] at h
    exact a.distinct hi hj h
  intro i hi
  rw [eq i hi.le,eq _ hi]
  exact a.edge i hi

private theorem withExtra (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (e : Extra p n 3 y) (start : (graph M b).connectedComponentMk (p 0) = c) :
    ∃ v, PathOrder c (n + 1) true v ∧ ∀ i ≤ n, v i = p i := by
  let v i := if i ≤ n then p i else y
  have eq (i) (hi : i ≤ n) : v i = p i := ite_eq_left hi
  have endEq : v (n + 1) = y := ite_eq_right (by omega)
  have pos := a.positive k
  refine ⟨v,⟨by omega,a.congr eq,by rw [eq 0 (by omega),start],?_,?_⟩,eq⟩
  · intro _
    refine ⟨e.1,by rw [endEq,eq 3 e.1]; exact e.2.1,fun i hi ↦ ?_⟩
    rw [endEq,eq i hi]
    exact e.2.2 i hi
  intro x h
  have reach := ConnectedComponent.eq.mp (start.trans h.symm)
  rcases a.covers k no reach with ⟨i,t,rfl⟩|⟨i,t⟩
  · exact ⟨i,by omega,eq i t⟩
  exact ⟨n + 1,by simp,endEq.trans (a.extraUnique k no e t)⟩

theorem order (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (start : (graph M b).connectedComponentMk (p 0) = c) :
    ∃ extra v, PathOrder c (n + 1) extra v ∧
      ((∀ i ≤ n, v i = p i) ∨ (∀ i ≤ n, v i = p (n - i))) := by
  by_cases has : ∃ i y, Extra p n i y
  · obtain ⟨i,y,e⟩ := has
    rcases a.extraPosition k no e with l|r
    · obtain ⟨v,s,t⟩ := a.withExtra k no l start
      exact ⟨true,v,s,.inl t⟩
    have u := (ConnectedComponent.sound (a.reach (show n - 0 ≤ n by omega))).symm.trans start
    obtain ⟨v,s,t⟩ := a.reverse.withExtra k no r u
    exact ⟨true,v,s,.inr t⟩
  have pos := a.positive k
  refine ⟨false,p,⟨by omega,a,start,by simp,?_⟩,.inl fun i _ ↦ rfl⟩
  intro x h
  rcases a.covers k no (ConnectedComponent.eq.mp (start.trans h.symm)) with ⟨i,t,rfl⟩|⟨i,t⟩
  · exact ⟨i,by omega,rfl⟩
  exact (has ⟨i,x,t⟩).elim

end Longest

theorem component_order (k : Blue b) (no : ¬ HasSix M b) (c : Part M b) :
    ∃ m extra v, PathOrder c m extra v := by
  obtain ⟨n,p,t,u⟩ := component_path k c
  obtain ⟨e,v,h,_⟩ := t.order k no u
  exact ⟨_,e,v,h⟩

namespace PathOrder
variable (a : PathOrder c m extra p)
include a

theorem single (k : Blue b) (no : ¬ HasSix M b) : Single c ↔ m = 2 := by
  rw [← a.start,a.main.single_iff k no]
  have := a.length
  omega

theorem shapes (k : Blue b) (no : ¬ HasSix M b) :
    (m = 2 ∨ 5 ≤ m) ∧ m ≤ 8 ∧ (extra = true → 7 ≤ m) := by
  have := a.length
  have := a.main.lengths k no
  have := a.main.upper k no
  refine ⟨by omega,by omega,fun h ↦ ?_⟩
  have := a.main.extraIndex k no (a.leaf h)
  omega

theorem size (k : Blue b) (no : ¬ HasSix M b) :
    m + extra.toNat ≤ 9 ∧ (Single c → m + extra.toNat = 2) := by
  have h := a.shapes k no
  rw [a.single k no]
  cases extra <;> simp_all <;> omega

end PathOrder
end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
