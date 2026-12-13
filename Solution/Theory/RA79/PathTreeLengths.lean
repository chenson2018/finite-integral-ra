/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathLiftLongest
public import Solution.Theory.RA79.ParallelLengths9
public import Solution.Theory.RA79.ParallelLengths10
public import Solution.Theory.RA79.ParallelLengths11
public import Solution.Theory.RA79.PathTreeShape

/-!
# Length restrictions in the forest

A longest path has one edge or four through seven edges. There
can be at most one extra vertex. On reversing the path when
necessary, that extra vertex is a leaf attached to vertex 3.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph.Longest
open Deletion
variable {X : Type*} {M : code.Rep X} {b n i j : ℕ} {p : ℕ → Node M b} {y z : Node M b}

theorem upper (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b) : n ≤ 7 := by
  by_contra! big
  obtain ⟨q,_,v,f,g⟩ := a.lift k no
  have blue := side_blue k (p 0)
  obtain ⟨d,r,s,t,u,w⟩ := v.signs blue (by omega) f
  have cases : n = 8 ∨ n = 9 ∨ 10 ≤ n := by omega
  rcases cases with rfl|rfl|h
  · exact v.fail9 blue r f g s t u w
  · exact v.fail10 blue r f g s t u w
  exact (v.prefix (show 11 ≤ n + 1 by omega)).fail11 blue r f s t u w

theorem extraUnique (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (e : Extra p n i y) (f : Extra p n j z) : y = z := by
  have := a.upper k no
  have := a.extraIndex k no e
  have := a.extraIndex k no f
  by_contra bad
  rcases le_total i j with h|h
  · have := a.extrasApart k no e f h bad
    omega
  have := a.extrasApart k no f e h (Ne.symm bad)
  omega

theorem extraPosition (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (e : Extra p n i y) : Extra p n 3 y ∨ Extra (fun j ↦ p (n - j)) n 3 y := by
  have := a.upper k no
  have := a.extraIndex k no e
  by_cases h : i = 3
  · exact .inl (h ▸ e)
  exact .inr ((show n - i = 3 by omega) ▸ e.reverse)

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph.Longest
