/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathFixed

/-!
# Numbering the vertices of a component

Here m counts path vertices, indexed from 0 to m − 1. If there is
an extra leaf it receives index m and has sole neighbour 3.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion SimpleGraph
variable {X : Type*} {M : code.Rep X} {b m i j : ℕ} {v : ℕ → Node M b}
  {c : Part M b} {extra : Bool}

structure PathOrder (c : Part M b) (m : ℕ) (extra : Bool) (v : ℕ → Node M b) : Prop where
  length : 2 ≤ m
  main : Longest v (m - 1)
  start : (graph M b).connectedComponentMk (v 0) = c
  leaf : extra = true → Longest.Extra v (m - 1) 3 (v m)
  covers : ∀ x, (graph M b).connectedComponentMk x = c → ∃ i < m + extra.toNat, v i = x

def pathAdj (m i j : ℕ) :=
  (i < m ∧ j < m ∧ (i + 1 = j ∨ j + 1 = i)) ∨ (i = m ∧ j = 3) ∨ (i = 3 ∧ j = m)

def pathSide (b m i : ℕ) := if i = m then b else directedEnd b i

namespace PathOrder
variable (a : PathOrder c m extra v)
include a

theorem index (h : i < m + extra.toNat) : i < m ∨ i = m ∧ extra = true := by
  cases extra <;> simp_all
  omega

theorem part (h : i < m + extra.toNat) : (graph M b).connectedComponentMk (v i) = c := by
  rw [← a.start,eq_comm]
  apply ConnectedComponent.sound
  rcases a.index h with t|⟨rfl,e⟩
  · exact a.main.reach (by omega)
  exact (a.main.reach (a.leaf e).1).trans (a.leaf e).2.1.reachable

theorem inj (hi : i < m + extra.toNat) (hj : j < m + extra.toNat) (eq : v i = v j) :
    i = j := by
  rcases a.index hi with t|⟨rfl,e⟩ <;> rcases a.index hj with u|⟨rfl,f⟩
  · exact a.main.distinct (show i ≤ m - 1 by omega) (show j ≤ m - 1 by omega) eq
  · exact ((a.leaf f).2.2 i (by omega) eq.symm).elim
  · exact ((a.leaf e).2.2 j (by omega) eq).elim
  rfl

theorem bijective : Set.BijOn v (Set.Iio (m + extra.toNat))
    {x | (graph M b).connectedComponentMk x = c} :=
  ⟨fun _ h ↦ a.part h,fun _ hi _ hj ↦ a.inj hi hj,fun x h ↦ a.covers x h⟩

theorem sides (k : Blue b) (hi : i < m + extra.toNat) :
    side (v i) = pathSide (side (v 0)) m i := by
  rcases a.index hi with h|⟨rfl,e⟩
  · rw [pathSide,ite_eq_right (by omega)]
    exact a.main.parity k (by omega)
  rw [pathSide,ite_eq_left rfl,opposite k (a.leaf e).2.1,a.main.parity k (a.leaf e).1]
  exact bd (side_blue k (v 0))

theorem adj (k : Blue b) (no : ¬ HasSix M b) (hi : i < m + extra.toNat)
    (hj : j < m + extra.toNat) : (graph M b).Adj (v i) (v j) ↔ pathAdj m i j := by
  have h := a.length
  have single (e : extra = true) {u : ℕ} (hu : u < m) :
      (graph M b).Adj (v m) (v u) ↔ u = 3 := by
    have f := a.leaf e
    refine ⟨fun t ↦ a.main.distinct (show u ≤ m - 1 by omega) f.1
      (a.main.extraLeaf k no f _ _ t f.2.1.symm),?_⟩
    rintro rfl
    exact f.2.1.symm
  unfold pathAdj
  rcases a.index hi with t|⟨rfl,e⟩ <;> rcases a.index hj with u|⟨rfl,f⟩
  · constructor
    · exact fun q ↦ .inl ⟨t,u,a.main.adjacent k no (by omega) (by omega) q⟩
    intro q
    have cases : i + 1 = j ∨ j + 1 = i := by omega
    rcases cases with rfl|rfl
    · exact a.main.edge i (by omega)
    exact (a.main.edge j (by omega)).symm
  · rw [SimpleGraph.adj_comm,single f t]
    omega
  · rw [single e u]
    omega
  have := (a.leaf e).1
  refine ⟨fun t ↦ (t.ne rfl).elim,?_⟩
  intro t
  omega

theorem signs (k : Blue b) (no : ¬ HasSix M b) (big : 5 ≤ m) :
    ∃ d e, Red d ∧ Red e ∧ (m ≤ 6 → d = e) ∧
      Fixed (v 1) (v 2) d ∧ Fixed (v 2) (v 3) d ∧
      Fixed (v (m - 4)) (v (m - 3)) e ∧ Fixed (v (m - 3)) (v (m - 2)) e := by
  obtain ⟨d,e,r,s,t,u⟩ := a.main.signs k no (by omega)
  exact ⟨d,e,r,s,fun h ↦ t (by omega),by simpa only [Nat.sub_sub] using u⟩

end PathOrder
end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
