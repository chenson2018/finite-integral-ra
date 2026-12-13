/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathSides
public import Solution.Theory.RA79.TwoTrees55
public import Solution.Theory.RA79.TwoTrees65
public import Solution.Theory.RA79.TwoTrees75
public import Solution.Theory.RA79.TwoTrees75d
public import Solution.Theory.RA79.TwoTrees76
public import Solution.Theory.RA79.TwoTrees77
public import Solution.Theory.RA79.TwoTrees77d
public import Solution.Theory.RA79.TwoTrees85
public import Solution.Theory.RA79.TwoTrees86
public import Solution.Theory.RA79.TwoTrees87
public import Solution.Theory.RA79.TwoTrees88
public import Solution.Theory.RA79.TwoTrees55d2
public import Solution.Theory.RA79.TwoTrees661
public import Solution.Theory.RA79.PathComponent

/-!
# Two components larger than a single edge

Two such components must both be paths on six vertices, exhausting
the graph, or both paths on five vertices with leaves at opposite ends.
In the latter case at most one single edge may remain.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion SimpleGraph
variable {X : Type*} [Nonempty X] {M : code.Rep X} {b z m n : ℕ}
  {p q : ℕ → Node M b} {c d : Part M b} {e f : Bool} {u v : Node M b}

namespace TwoTrees

omit [Nonempty X] in
theorem different (a : (graph M b).connectedComponentMk u = c)
    (h : (graph M b).connectedComponentMk v = d) (ne : c ≠ d) :
    ¬ (graph M b).Reachable u v :=
  fun r ↦ ne (a.symm.trans ((ConnectedComponent.sound r).trans h))

private theorem sameStart (k : Blue b) (no : ¬ HasSix M b) (A : Longest p m)
    (B : Longest q n) (s : ¬ (graph M b).Reachable (p 0) (q 0)) (lo : 4 ≤ n)
    (hi : m ≤ 7) (h : n ≤ m) (a : side (q 0) = side (p 0)) : m = 5 ∧ n = 5 := by
  have cases : (m = 4 ∧ n = 4) ∨ (m = 5 ∧ n = 4) ∨ (m = 5 ∧ n = 5) ∨
      (m = 6 ∧ n = 4) ∨ (m = 6 ∧ n = 5) ∨ (m = 6 ∧ n = 6) ∨
      (m = 7 ∧ n = 4) ∨ (m = 7 ∧ n = 5) ∨ (m = 7 ∧ n = 6) ∨ (m = 7 ∧ n = 7) := by
    omega
  rcases cases with g|g|g|g|g|g|g|g|g|g <;> obtain ⟨rfl,rfl⟩ := g
  · exact (fail55 k no A B s a).elim
  · exact (fail65 k no A B s a).elim
  · exact ⟨rfl,rfl⟩
  · exact (fail75 k no A B s a).elim
  · exact (fail76 k no A B s a).elim
  · exact (fail77 k no A B s a).elim
  · exact (fail85 k no A B s a).elim
  · exact (fail86 k no A B s a).elim
  · exact (fail87 k no A B s a).elim
  exact (fail88 k no A B s a).elim

private theorem ordered (k : Blue b) (no : ¬ HasSix M b) (A : Longest p m)
    (B : Longest q n) (s : ¬ (graph M b).Reachable (p 0) (q 0)) (lo : 4 ≤ n)
    (hi : m ≤ 7) (h : n ≤ m) :
    (m = 4 ∧ n = 4 ∧ side (q 0) = 7 - side (p 0)) ∨ (m = 5 ∧ n = 5) := by
  by_cases j : m % 2 = 1
  · obtain ⟨r,a,g,t⟩ := A.orient k (side_blue k (q 0)) j
    exact .inr (sameStart k no a B
      (fun w ↦ s ((ConnectedComponent.eq.mp t.symm).trans w)) lo hi h g.symm)
  by_cases i : n % 2 = 1
  · obtain ⟨r,a,g,t⟩ := B.orient k (side_blue k (p 0)) i
    exact .inr (sameStart k no A a
      (fun w ↦ s (w.trans (ConnectedComponent.eq.mp t))) lo hi h g)
  by_cases a : side (q 0) = side (p 0)
  · exact .inr (sameStart k no A B s lo hi h a)
  have t : side (q 0) = 7 - side (p 0) := by
    have u := side_blue k (q 0)
    have v := side_blue k (p 0)
    unfold Blue at u v
    omega
  have cases : (m = 4 ∧ n = 4) ∨ (m = 6 ∧ n = 4) ∨ (m = 6 ∧ n = 6) := by omega
  rcases cases with g|g|g <;> obtain ⟨rfl,rfl⟩ := g
  · exact .inl ⟨rfl,rfl,t⟩
  · exact (fail75d k no A B s t).elim
  exact (fail77d k no A B s t).elim

omit [Nonempty X] in
theorem orientedTip (k : Blue b) (no : ¬ HasSix M b) (l : Blue z) (x : Part M b) :
    ∃ i j : Node M b, (Tip i j ∨ Tip j i) ∧ side i = z ∧
      (graph M b).connectedComponentMk i = x := by
  obtain ⟨_,r,a,h⟩ := component_path k x
  have f := a.startTip k no
  by_cases t : side (r 0) = z
  · exact ⟨_,_,.inl f,t,h⟩
  refine ⟨_,_,.inr f,?_,(ConnectedComponent.sound f.1.reachable.symm).trans h⟩
  rw [opposite k f.1]
  have := side_blue k (r 0)
  unfold Blue at this l
  omega

end TwoTrees

namespace PathOrder
open TwoTrees

theorem two (A : PathOrder c m e p) (B : PathOrder d n f q)
    (k : Blue b) (no : ¬ HasSix M b) (split : c ≠ d) (u : ¬ Single c) (v : ¬ Single d) :
    e = false ∧ f = false ∧ ((m = 5 ∧ n = 5 ∧ side (q 0) = 7 - side (p 0)) ∨
      (m = 6 ∧ n = 6)) := by
  have a := A.shapes k no
  have h := B.shapes k no
  rw [A.single k no] at u
  rw [B.single k no] at v
  have g : (m = 5 ∧ n = 5 ∧ side (q 0) = 7 - side (p 0)) ∨ (m = 6 ∧ n = 6) := by
    rcases le_total n m with t|t
    · have := ordered k no A.main B.main (different A.start B.start split)
        (by omega) (by omega) (by omega)
      omega
    have r := ordered k no B.main A.main (different B.start A.start split.symm)
      (by omega) (by omega) (by omega)
    have := side_blue k (q 0)
    unfold Blue at this
    omega
  exact ⟨Bool.eq_false_iff.mpr (by intro t; have := a.2.2 t; omega),
    Bool.eq_false_iff.mpr (by intro t; have := h.2.2 t; omega),g⟩

theorem fiveRest (A : PathOrder c 5 e p) (B : PathOrder d 5 f q)
    (k : Blue b) (no : ¬ HasSix M b) (split : c ≠ d)
    (x : Part M b) (xc : x ≠ c) (xd : x ≠ d) :
    Single x ∧ ∀ y : Part M b, y ≠ c → y ≠ d → y = x := by
  have u : ¬ Single c := by rw [A.single k no]; decide
  have v : ¬ Single d := by rw [B.single k no]; decide
  have s := (A.two B k no split u v).2.2
  have t : side (q 0) = 7 - side (p 0) := by omega
  constructor
  · by_contra h
    obtain ⟨_,_,r,C⟩ := component_order k no x
    have a := (A.two C k no xc.symm u h).2.2
    have g := (B.two C k no xd.symm v h).2.2
    have := side_blue k (p 0)
    unfold Blue at this
    omega
  intro y yc yd
  by_contra ne
  obtain ⟨i,j,l,z,h⟩ := orientedTip k no (side_blue k (p 0)) x
  obtain ⟨i',j',l',z',h'⟩ := orientedTip k no (side_blue k (p 0)) y
  exact fail55d2 k no A.main B.main (different A.start B.start split) t
    l z (different A.start h xc.symm) (different B.start h xd.symm)
    l' z' (different A.start h' yc.symm) (different B.start h' yd.symm)
    (different h h' (Ne.symm ne))

theorem sixRest (A : PathOrder c 6 e p) (B : PathOrder d 6 f q)
    (k : Blue b) (no : ¬ HasSix M b) (split : c ≠ d) (x : Part M b) :
    x = c ∨ x = d := by
  by_contra! h
  obtain ⟨r,C,t,g⟩ := B.main.orient k (side_blue k (p 0)) (by decide)
  have j := g.trans B.start
  obtain ⟨i,l,u,z,y⟩ := orientedTip k no (side_blue k (p 0)) x
  exact fail661 k no A.main C (different A.start j split) t
    u z (different A.start y h.1.symm) (different j y h.2.symm)

end PathOrder
end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
