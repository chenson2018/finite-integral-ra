/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathShort
public import Mathlib.Tactic.FinCases

/-!
# Clauses for a profile, a generic target and a witness

On a red comparison, a coordinate in the source with the same
red sign requires a blue label in the target. A coordinate with
the other red sign allows the target to have either blue or the
first red sign. These are the two matching clauses below.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph.ProfileTable
open Checks
variable {I : Type*} {T : ProfileTable I} {p q : Profile I} {i : I}

instance (d : Label) : Decidable (red d) := by unfold red; infer_instance

instance [Fintype I] [DecidableRel T.edge] (i j : I) : Decidable (similar T i j) := by
  unfold similar
  infer_instance

instance (m : ℕ) (leaf same : Bool) : DecidableRel (short m leaf same).edge := by
  intro i j
  change Decidable (pathAdj m i.val j.val)
  unfold pathAdj
  infer_instance

instance (m : ℕ) (leaf same : Bool) (i j : Fin (m + leaf.toNat)) (z : Label) :
    Decidable ((short m leaf same).sign i j z) := by
  change Decidable (pathSign m same i j z ∨ ∃ w, pathSign m same j i w ∧ z = rev w)
  unfold pathSign
  infer_instance

theorem present (a : Allowed T p) (i : I) :
    0 ∉ p i → 1 ∉ p i → T.arm i ∉ p i → False := by
  intro z o b
  obtain ⟨t,h⟩ := a.present i
  rcases a.range i t h with (rfl|rfl)|rfl
  · exact z h
  · exact o h
  exact b h

theorem sameSign (a : Allowed T p) (i j : I) (d : Label)
    (t : T.edge i j) (r : red d) : d ∈ p i → d ∈ p j → False := by
  intro h l
  have u := (a.pair i j t d d r r h l).1
  rcases r with rfl|rfl <;> contradiction

theorem wrongSign (a : Allowed T p) (i j : I) (d e z : Label)
    (t : T.edge i j) (s : T.sign i j z) (r : red d) (w : red e) (n : d ≠ z) :
    d ∈ p i → e ∈ p j → False := fun h l ↦ n ((a.pair i j t d e r w h l).2 z s)

theorem blocked (a : Allowed T p) (i j x y : I) (t : T.edge i j)
    (s : T.similar i x ∨ T.similar j x) (w : T.similar i y ∨ T.similar j y) :
    T.arm i ∈ p i → T.arm j ∈ p j → 0 ∈ p x → 1 ∈ p y → False := by
  intro h l u v
  obtain ⟨d,r,f⟩ := a.blocked i j t h l
  rcases r with rfl|rfl
  · exact f x s u
  exact f y w v

theorem unit {P : Prop} (h : P) : ¬ P → False := fun n ↦ n h

theorem absent (g : Generic T i p) (j : I) (ne : T.arm i ≠ T.arm j) (t : ¬ T.edge i j) :
    T.arm j ∉ p j → False := unit ((g.blue j ne).mpr t)

theorem adjacent (g : Generic T i p) (j : I) (ne : T.arm i ≠ T.arm j) (t : T.edge i j) :
    T.arm j ∈ p j → False := fun h ↦ (g.blue j ne).mp h t

theorem wrong (g : Generic T i p) (j : I) (z d : Label)
    (s : T.sign i j z) (n : d ≠ z) : d ∈ p j → False :=
  fun h ↦ n (g.fixed j z s d h)

theorem need (g : Allowed T q) (d : Label) (r : red d)
    (h : matched p d q) (i : I) : d ∈ p i → T.arm i ∉ q i → False := by
  intro u n
  obtain ⟨e,v,t⟩ := (h i).1 d u
  rcases g.range i e v with l|rfl
  · rcases r with rfl|rfl <;> rcases l with rfl|rfl <;> contradiction
  exact n v

theorem either (g : Allowed T q) (d : Label) (r : red d)
    (h : matched p d q) (i : I) : rev d ∈ p i → T.arm i ∉ q i → d ∉ q i → False := by
  intro u n m
  obtain ⟨e,v,t⟩ := (h i).1 _ u
  rcases g.range i e v with l|rfl
  · rcases r with rfl|rfl <;> rcases l with rfl|rfl <;> first | exact m v | contradiction
  exact n v

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph.ProfileTable
