/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IsolatedThree
public import Solution.Theory.RA79.TwoTrees

/-!
# Size bounds after comparing different components

If two components are larger than one edge, their main paths have the
same length and neither has an extra leaf. No third large component
can coexist with them. With only isolated edges, at least four are needed.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}

theorem pair_cases [Nonempty X] (k : Blue b) {c d : Part M b} (cd : c ≠ d)
    (u : ¬ Single c) (v : ¬ Single d) :
    (∃ p q, PathOrder c 5 false p ∧ PathOrder d 5 false q ∧
      side (q 0) = 7 - side (p 0) ∧
      ∀ x : Part M b, x ≠ c → x ≠ d → Single x ∧
        ∀ y : Part M b, y ≠ c → y ≠ d → y = x) ∨
    (∃ p q, PathOrder c 6 false p ∧ PathOrder d 6 false q ∧
      ∀ x : Part M b, x = c ∨ x = d) := by
  have no := no_six M k
  obtain ⟨m,e,p,A⟩ := component_order k no c
  obtain ⟨n,f,q,B⟩ := component_order k no d
  obtain ⟨rfl,rfl,w⟩ := A.two B k no cd u v
  rcases w with ⟨rfl,rfl,t⟩|⟨rfl,rfl⟩
  · exact .inl ⟨p,q,A,B,t,A.fiveRest B k no cd⟩
  exact .inr ⟨p,q,A,B,A.sixRest B k no cd⟩

variable [Nonempty X]

theorem isolated_range (k : Blue b) (s : ∀ c : Part M b, Single c) :
    4 ≤ Nat.card (Cell M b) ∧ Nat.card (Cell M b) ≤ 6 := by
  have := Cell.finite M k
  let := Fintype.ofFinite (Cell M b)
  rw [Nat.card_eq_fintype_card]
  refine ⟨?_,Cell.card M k⟩
  by_contra! few
  have supplied := Cell.supplied k s
  obtain ⟨T⟩ := Cell.chooseTriple k supplied (by omega)
  exact Cell.noTriple k supplied T

theorem large_bound (M : code.Rep X) (k : Blue b) :
    Nat.card {c : Part M b // ¬ Single c} ≤ 2 := by
  classical
  have := node_finite M k
  let L := {c : Part M b // ¬ Single c}
  by_cases h : Nat.card L ≤ 1
  · exact h.trans (by decide)
  have : Nontrivial L := by
    let := Fintype.ofFinite L
    rw [Nat.card_eq_fintype_card] at h
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c,d,n⟩ := exists_pair_ne L
  have cd : c.val ≠ d.val := fun e ↦ n (Subtype.ext e)
  have two (x : L) : x = c ∨ x = d := by
    rcases pair_cases k cd c.property d.property with ⟨_,_,_,_,_,t⟩|⟨_,_,_,_,t⟩
    · by_contra! f
      exact x.property (t x.val (mt Subtype.ext f.1) (mt Subtype.ext f.2)).1
    exact (t x.val).imp Subtype.ext Subtype.ext
  let f (x : L) : Bool := decide (x = c)
  have inj : Function.Injective f := by
    intro x y e
    rcases two x with rfl|rfl <;> rcases two y with rfl|rfl <;> simp_all [f]
  have cb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  exact (Nat.card_le_card_of_injective _ inj).trans_eq cb

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
