/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DeletionExclusion
import Mathlib.Order.Comparable

/-!
# An end component survives every block deletion

Order the strong components of the remaining graph by reachability,
allowing either red direction but only forward blue steps. Ordered sums
with neither a first nor a last component are impossible.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion

variable {X I : Type*} [LinearOrder I] {M : code.Rep X} {A : X → Prop} {x y z : X}
  {b : ℕ}

theorem outsideExists [Nonempty X] (h : Block M A) : ∃ x, ¬ A x := by
  by_contra! n
  exact noCofiniteCover M ∅ (fun t _ ↦ .inl (n t)) h h

/-- Every ordered sum of the complement of a block has an end piece.
Only comparisons of indices of points outside A matter. -/
theorem orderedEnd [Nonempty X] (h : Block M A) (i : X → I)
    (cross : ∀ {x y}, ¬ A x → ¬ A y → i x < i y → M.L x y = 3) :
    ∃ x, ¬ A x ∧ ((∀ y, ¬ A y → i x ≤ i y) ∨ (∀ y, ¬ A y → i y ≤ i x)) := by
  classical
  by_contra! bad
  obtain ⟨o,u⟩ := outsideExists h
  let J := {j : I // ∃ x, ¬ A x ∧ i x = j}
  let top : J := ⟨i o,o,u,rfl⟩
  let f (x : X) : J := if n : ¬ A x then ⟨i x,x,n,rfl⟩ else top
  have eq {x} (v : ¬ A x) : (f x).val = i x := by simp [f,v]
  have cmp {x y} (v : ¬ A x) (w : ¬ A y) (e : f x < f y) : M.L x y = 3 :=
    cross v w (by rw [← eq v,← eq w]; exact e)
  have move (j : J) {b} (k : Blue b) : ∃ x, ¬ A x ∧ Before b j (f x) := by
    obtain ⟨x,v,r⟩ := j.property
    have p : f x = j := Subtype.ext ((eq v).trans r)
    obtain ⟨⟨y,w,s⟩,z,t,l⟩ := bad x v
    rcases k with rfl|rfl
    · exact ⟨z,t,.inl ⟨rfl,by rw [← p]; change (f x).val < (f z).val; rwa [eq v,eq t]⟩⟩
    · exact ⟨y,w,.inr ⟨rfl,by rw [← p]; change (f y).val < (f x).val; rwa [eq w,eq v]⟩⟩
  have roles (x) : ∃ d, Red d ∧ (A x → ∀ y, A y → M.L x y ≠ d) := by
    by_cases a : A x
    · obtain ⟨d,r,n⟩ := h x a
      exact ⟨d,r,fun _ ↦ n⟩
    exact ⟨1,.inl rfl,fun e ↦ (a e).elim⟩
  choose role red miss using roles
  apply Deletion.Sum.impossible (M := M) (I := J)
    ⟨A,role,red,fun {_ _} v w ↦ miss _ v _ w,f,fun v w r ↦ cmp v w r,?_⟩ top
  intro j b k
  obtain ⟨x,v,p⟩ := move j k
  obtain ⟨y,w,q⟩ := move (f x) k
  have ne : x ≠ y := by
    rintro rfl
    rcases q with ⟨_,t⟩|⟨_,t⟩ <;> exact lt_irrefl _ t
  obtain ⟨c,t,m,a⟩ : ∃ c, ¬ A c ∧ Before b j (f c) ∧
      ∀ d, Red d → ∃ z, ¬ A z ∧ M.L c z = d := by
    by_contra! n
    obtain ⟨d,r,nd⟩ := n x v p
    obtain ⟨e,s,ns⟩ := n y w (p.trans q)
    exact ne (confinedCentre M h r s
      (fun z l ↦ by_contra fun o ↦ nd z o l)
      (fun z l ↦ by_contra fun o ↦ ns z o l))
  obtain ⟨s,v₁,l⟩ := a 2 (.inr rfl)
  obtain ⟨r,v₂,n⟩ := a 1 (.inl rfl)
  have sc : M.L s c = 1 := rev (.inr rfl) l
  have same : f s = f c := by
    rcases lt_trichotomy (f s) (f c) with g|g|g
    · exact (by have := cmp v₁ t g; omega)
    · exact g
    · exact (by have := cmp t v₁ g; omega)
  exact ⟨s,c,r,v₁,t,v₂,by rw [same]; exact m,sc,n⟩

/-- Paths in the complement of A. Each step is either red, in either
direction, or blue in direction b. The empty path is permitted. -/
def OutsidePath (M : code.Rep X) (A : X → Prop) (b : ℕ) :=
  Relation.ReflTransGen (fun x y ↦ ¬ A x ∧ ¬ A y ∧
    (Red (M.L x y) ∨ M.L x y = b))

/-- The set of all roots from which the entire complement can be reached. -/
def EndComponent (M : code.Rep X) (A : X → Prop) (b : ℕ) : Set X :=
  {x | ¬ A x ∧ ∀ y, ¬ A y → OutsidePath M A b x y}

namespace OutsidePath

theorem step (u : ¬ A x) (v : ¬ A y) (p : Red (M.L x y) ∨ M.L x y = b) :
    OutsidePath M A b x y := .single ⟨u,v,p⟩

theorem reverse (k : Blue b) (p : OutsidePath M A b x y) :
    OutsidePath M A (7-b) y x := by
  induction p with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨u,v,e⟩ := edge
    exact Relation.ReflTransGen.head ⟨v,u,e.imp (reverseRed M) (flip M k)⟩ ih

theorem strict (k : Blue b) (u : ¬ A x) (v : ¬ A y)
    (n : ¬ OutsidePath M A b y x) : M.L x y = b := by
  have r : ¬ Red (M.L y x) := fun p ↦ n (step v u (.inl p))
  have m : M.L y x ≠ b := fun p ↦ n (step v u (.inr p))
  have z : M.L y x ≠ 0 := fun p ↦ n (by rw [(M.eq_zero_iff _ _).mp p]; exact .refl)
  have t : M.L y x < 5 := M.lt _ _
  have e : M.L y x = 7-b := by unfold Red Blue at *; omega
  rw [flip M (br k) e,bd k]

end OutsidePath

theorem endExists [Nonempty X] (h : Block M A) :
    ∃ b, Blue b ∧ (EndComponent M A b).Nonempty := by
  classical
  obtain ⟨o,u⟩ := outsideExists h
  let past (x : X) : Set X := {y | OutsidePath M A 3 y x}
  let J := {s : Set X // ∃ x, ¬ A x ∧ past x = s}
  have sub {x y} (p : OutsidePath M A 3 x y) : past x ⊆ past y :=
    fun _ t ↦ Relation.ReflTransGen.trans t p
  have total (a b : J) : a ≤ b ∨ b ≤ a := by
    obtain ⟨x,v,t⟩ := a.property
    obtain ⟨y,w,s⟩ := b.property
    change a.val ⊆ b.val ∨ b.val ⊆ a.val
    rw [← t,← s]
    by_cases p : OutsidePath M A 3 y x
    · exact .inr (sub p)
    exact .inl (sub (OutsidePath.step v w (.inr (OutsidePath.strict (.inl rfl) v w p))))
  let : LinearOrder J := Relation.linearOrderOfSymmGen total
  let i (x) : J := if v : ¬ A x then ⟨past x,x,v,rfl⟩ else ⟨past o,o,u,rfl⟩
  have eq {x} (v : ¬ A x) : (i x).val = past x := by simp [i,v]
  have le {x y} (v : ¬ A x) (w : ¬ A y) :
      i x ≤ i y ↔ OutsidePath M A 3 x y := by
    change (i x).val ⊆ (i y).val ↔ _
    rw [eq v,eq w]
    exact ⟨fun p ↦ p (show x ∈ past x from Relation.ReflTransGen.refl),sub⟩
  obtain ⟨x,v,t|t⟩ := orderedEnd h i (fun v w r ↦
    OutsidePath.strict (.inl rfl) v w (fun p ↦ r.not_ge ((le w v).mpr p)))
  · exact ⟨3,.inl rfl,x,v,fun y w ↦ (le v w).mp (t y w)⟩
  · exact ⟨4,.inr rfl,x,v,fun y w ↦ OutsidePath.reverse (.inl rfl) ((le w v).mp (t y w))⟩

end RACatalog.S0N2.RA79
