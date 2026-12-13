/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathShort5
public import Solution.Theory.RA79.PathShort6
public import Solution.Theory.RA79.PathShort7
public import Solution.Theory.RA79.PathShort7R
public import Solution.Theory.RA79.PathShort7X
public import Solution.Theory.RA79.PathShort7XR
public import Solution.Theory.RA79.PathShort8
public import Solution.Theory.RA79.PathShort8R
public import Solution.Theory.RA79.PathShort8X
public import Solution.Theory.RA79.PathShort8XR
public import Solution.Theory.RA79.CheckedForest

/-!
# A representation requires more than one component

A single edge cannot accommodate the red targets of an ordinary point
at both ends. A larger connected graph would realize one of the ten
excluded profile tables.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion SimpleGraph
variable {X : Type*} {M : code.Rep X} {b : ℕ}

theorem connected_single (k : Blue b) (c : Part M b) (all : ∀ t : Part M b, t = c) :
    Single c := by
  by_contra big
  obtain ⟨m,extra,same,lo,hi,h,s,p⟩ := connected_short k (no_six M k) c big all
  have sizes : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases sizes with rfl|rfl|rfl|rfl
  · have e : extra = false := by cases extra <;> simp_all
    rw [e,s (by decide)] at p
    exact ProfileTable.fail5 p
  · have e : extra = false := by cases extra <;> simp_all
    rw [e,s (by decide)] at p
    exact ProfileTable.fail6 p
  · cases extra <;> cases same
    · exact ProfileTable.fail7R p
    · exact ProfileTable.fail7 p
    · exact ProfileTable.fail7XR p
    exact ProfileTable.fail7X p
  cases extra <;> cases same
  · exact ProfileTable.fail8R p
  · exact ProfileTable.fail8 p
  · exact ProfileTable.fail8XR p
  exact ProfileTable.fail8X p

theorem other_component (k : Blue b) (c : Part M b) : ∃ t : Part M b, t ≠ c := by
  by_contra! all
  obtain ⟨m,extra,v,a⟩ := component_order k (no_six M k) c
  obtain rfl := (a.single k (no_six M k)).mp (connected_single k c all)
  have size := (a.size k (no_six M k)).2 (connected_single k c all)
  have sideOnly (i : ℕ) (hi : i < 2) (x : Node M b) (eq : side x = side (v i)) :
      x = v i := by
    obtain ⟨j,t,rfl⟩ := a.covers x (all _)
    have : j = i := by
      by_contra ne
      exact a.main.parity_ne k (show j ≤ 1 by omega) (show i ≤ 1 by omega) (by omega) eq
    rw [this]
  obtain ⟨P,_⟩ := represents.exists (v 0)
  have r : Red 1 := .inl rfl
  have target (i) (hi : i < 2) : Occurs P (v i) 1 := by
    obtain ⟨x,h,t⟩ := Occurs.covers (M := M) k (side_blue k (v i)) r P
    rwa [sideOnly i hi x h] at t
  have h := (Occurs.local_signs k (a.main.edge 0 (by decide)) r r
    (target 0 (by decide)) (target 1 (by decide))).1
  contradiction

theorem disconnected (M : code.Rep X) (k : Blue b) : ¬ (graph M b).Connected := by
  intro h
  obtain ⟨x⟩ := h.nonempty
  obtain ⟨t,ne⟩ := other_component k ((graph M b).connectedComponentMk x)
  induction t using ConnectedComponent.ind with
  | h y => exact ne (ConnectedComponent.sound (h y x))

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
