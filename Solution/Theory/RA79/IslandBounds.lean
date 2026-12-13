/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathCellOrder
public import Solution.Theory.RA79.Island7L
public import Solution.Theory.RA79.Island8L
public import Solution.Theory.RA79.Island72
public import Solution.Theory.RA79.Island82
public import Solution.Theory.RA79.Island63

/-!
# Isolated edges alongside long paths
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion Islands
variable {X : Type*} [Nonempty X] {M : code.Rep X} {b m : ℕ}
    {e : Bool} {c : Part M b} {p : ℕ → Node M b}

def oneCell (x : {x : Part M b // Single x}) : Fin 1 ↪ {x : Part M b // Single x} :=
  ⟨fun _ ↦ x,fun _ _ _ ↦ Subsingleton.elim _ _⟩

theorem PathOrder.islandBounds (A : PathOrder c m e p) (k : Blue b) :
    (m = 6 → Nat.card {x : Part M b // Single x} ≤ 2) ∧
    (7 ≤ m → Nat.card {x : Part M b // Single x} ≤ 1) ∧
    (7 ≤ m → (∃ x : Part M b, Single x) → e = false) := by
  classical
  have t := A.shapes k (no_six M k)
  have := node_finite M k
  let singles : Fintype {x : Part M b // Single x} := Fintype.ofFinite _
  have bare (h : 7 ≤ m) (x : {x : Part M b // Single x}) : e = false := by
    by_contra! g
    have : e = true := by cases e <;> simp_all
    subst e
    obtain ⟨V,z,_⟩ := A.withCells k (by omega) (oneCell x)
    have cases : m = 7 ∨ m = 8 := by omega
    rcases cases with rfl|rfl
    · exact test7L k z
    exact test8L k z
  rw [Nat.card_eq_fintype_card]
  refine ⟨?_,?_,fun h ⟨x,s⟩ ↦ bare h ⟨x,s⟩⟩
  · rintro rfl
    by_contra! g
    obtain ⟨f⟩ : Nonempty (Fin 3 ↪ {x : Part M b // Single x}) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
    have q : e = false := Bool.eq_false_iff.mpr (by intro u; have := t.2.2 u; omega)
    subst e
    obtain ⟨V,z,_⟩ := A.withCells k (by decide) f
    exact test63 k z
  intro h
  by_contra! g
  obtain ⟨f⟩ : Nonempty (Fin 2 ↪ {x : Part M b // Single x}) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  have := bare h (f 0)
  subst e
  obtain ⟨V,z,_⟩ := A.withCells k (by omega) f
  have cases : m = 7 ∨ m = 8 := by omega
  rcases cases with rfl|rfl
  · exact test72 k z
  exact test82 k z

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
