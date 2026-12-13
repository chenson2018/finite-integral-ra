/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CheckLabels
public import Solution.Theory.RA79.HexagonProfiles
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-!
# Elimination of impossible comparisons between profiles

A profile records all possible labels in each coordinate. Comparing two
realized profiles in either direction must match each recorded label to
one on the other side. Each legal triangle also supplies a third realized
profile with both required comparisons.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon
open Checks

variable {T I : Type*} {F : T → I → Label → Prop} {E : T → Label → T → Prop}

structure Viable (F : T → I → Label → Prop) (E : T → Label → T → Prop) : Prop where
  left : ∀ x d y, E x d y → ∀ i a, F x i a → ∃ b, F y i b ∧ legal d b a = true
  right : ∀ x d y, E x d y → ∀ i b, F y i b → ∃ a, F x i a ∧ legal d b a = true
  demand : ∀ x d y, E x d y → ∀ a b, legal d b a = true → ∃ z, E x a z ∧ E y b z

namespace Viable

theorem rejectLeft (h : Viable F E) (x : T) (d : Label) (y : T) (i : I) (a : Label)
    (seen : F x i a) (none : ¬ ∃ b, F y i b ∧ legal d b a = true) : ¬ E x d y :=
  fun e ↦ none (h.left x d y e i a seen)

theorem rejectRight (h : Viable F E) (x : T) (d : Label) (y : T) (i : I) (b : Label)
    (seen : F y i b) (none : ¬ ∃ a, F x i a ∧ legal d b a = true) : ¬ E x d y :=
  fun e ↦ none (h.right x d y e i b seen)

theorem rejectDemand (h : Viable F E) (x : T) (d : Label) (y : T) (a b : Label)
    (ok : legal d b a = true) (none : ∀ z, ¬ E x a z ∨ ¬ E y b z) : ¬ E x d y := by
  intro e
  obtain ⟨z,u,v⟩ := h.demand x d y e a b ok
  exact (none z).elim (fun n ↦ n u) (fun n ↦ n v)

/-- Transfer the three requirements to any list of profiles covering the
ordinary points. Distinct profile representatives need not be unique. -/
theorem project {X : Type*} {Seen : X → I → Label → Prop} {Edge : X → Label → X → Prop}
    (h : Viable Seen Edge) (profiles : ∀ x, ∃ t, ∀ i a, Seen x i a ↔ F t i a)
    (existsEdge : ∃ x d y, Edge x d y) :
    ∃ E, Viable F E ∧ ∃ x d y, E x d y := by
  choose f eq using profiles
  let E (s : T) (d : Label) (t : T) := ∃ x y, f x = s ∧ f y = t ∧ Edge x d y
  obtain ⟨x,d,y,e⟩ := existsEdge
  refine ⟨E,⟨?_,?_,?_⟩,_,_,_,x,y,rfl,rfl,e⟩
  · rintro _ d _ ⟨x,y,rfl,rfl,p⟩ i a q
    obtain ⟨b,u,v⟩ := h.left x d y p i a ((eq x i a).mpr q)
    exact ⟨b,(eq y i b).mp u,v⟩
  · rintro _ d _ ⟨x,y,rfl,rfl,p⟩ i b q
    obtain ⟨a,u,v⟩ := h.right x d y p i b ((eq y i b).mpr q)
    exact ⟨a,(eq x i a).mp u,v⟩
  rintro _ d _ ⟨x,y,rfl,rfl,p⟩ a b q
  obtain ⟨z,u,v⟩ := h.demand x d y p a b q
  exact ⟨f z,⟨x,z,rfl,rfl,u⟩,y,z,rfl,rfl,v⟩

end Viable

theorem all4 {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

theorem all18 {P : Fin 18 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) :
    ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

end RACatalog.S0N2.RA79.PairSamples.Hexagon
