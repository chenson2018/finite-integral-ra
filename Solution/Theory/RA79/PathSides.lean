/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathComponent

/-!
# Choice of the initial side in path tests

The colour at vertex 0 serves as the high label. When there are
evenly many path vertices and no extra leaf to keep at vertex 3,
the numbering can also be reversed to match a prescribed high label.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion SimpleGraph
variable {X : Type*} {M : code.Rep X} {b z n m : ℕ} {p : ℕ → Node M b}
  {c : Part M b} {extra : Bool}

theorem Segment.lastSide (a : Segment p n) (k : Blue b) (l : Blue z)
    (odd : n % 2 = 1) (ne : side (p 0) ≠ z) : side (p n) = z := by
  rw [a.parity k le_rfl,directedEnd,ite_eq_right (by omega)]
  have := side_blue k (p 0)
  unfold Blue at *
  omega

theorem Longest.orient (a : Longest p n) (k : Blue b) (l : Blue z) (odd : n % 2 = 1) :
    ∃ q, Longest q n ∧ side (q 0) = z ∧
      (graph M b).connectedComponentMk (q 0) = (graph M b).connectedComponentMk (p 0) := by
  by_cases h : side (p 0) = z
  · exact ⟨p,a,h,rfl⟩
  exact ⟨_,a.reverse,a.lastSide k l odd h,(ConnectedComponent.sound (a.reach le_rfl)).symm⟩

theorem PathOrder.reverse (a : PathOrder c m false p) :
    PathOrder c m false (fun i ↦ p (m - 1 - i)) := by
  have := a.length
  refine ⟨a.length,a.main.reverse,a.part (by omega),by simp,?_⟩
  intro x h
  obtain ⟨i,hi,rfl⟩ := a.covers x h
  simp only [Bool.toNat_false,Nat.add_zero] at hi ⊢
  exact ⟨m - 1 - i,by omega,congrArg p (by omega)⟩

theorem PathOrder.orient (a : PathOrder c m false p) (k : Blue b) (l : Blue z)
    (even : m % 2 = 0) : ∃ q, PathOrder c m false q ∧ side (q 0) = z := by
  by_cases h : side (p 0) = z
  · exact ⟨p,a,h⟩
  have := a.length
  exact ⟨_,a.reverse,a.main.lastSide k l (by omega) h⟩

/-- The side pattern used in an ordinary profile, with the initial
side as the high label. The extra leaf, when present, is high. -/
theorem PathOrder.high (a : PathOrder c m extra p) (k : Blue b)
    {i : ℕ} (hi : i < m + extra.toNat) :
    side (p i) = side (p 0) ↔ i = m ∨ i % 2 = 0 := by
  rw [a.sides k hi,pathSide]
  have := side_blue k (p 0)
  unfold Blue at this
  unfold directedEnd
  split_ifs <;> omega

theorem PathOrder.low (a : PathOrder c m extra p) (k : Blue b)
    {i : ℕ} (hi : i < m + extra.toNat) :
    side (p i) = 7 - side (p 0) ↔ i < m ∧ i % 2 = 1 := by
  have := a.index hi
  rw [a.sides k hi,pathSide]
  have u := side_blue k (p 0)
  unfold Blue at u
  unfold directedEnd
  split_ifs <;> omega

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
