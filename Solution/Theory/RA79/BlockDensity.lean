/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TwelvePoints
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A strict density bound for finite families of blocks

A block contains at most two vertices of any directed red four-cycle.
For each block there is a four-cycle on which it contains at most one.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion
variable {X : Type*} {M : code.Rep X} {A : X → Prop} {x y z t : X}

namespace Block

theorem forbids (h : Block M A) (xy : M.L x y = 1) (yz : M.L y z = 1)
    (a : A x) (b : A y) (c : A z) : False := by
  obtain ⟨_,r,n⟩ := h y b
  rcases r with rfl|rfl
  · exact n _ c yz
  · exact n _ a (rev (.inl rfl) xy)

private theorem outside [Nonempty X] (h : Block M A) :
    ∃ x y, ¬ A x ∧ ¬ A y ∧ M.L x y = 1 := by
  by_contra! no
  have c : Block M (fun x ↦ ¬ A x) :=
    fun x e ↦ ⟨1,.inl rfl,fun y f ↦ no x y e f⟩
  obtain ⟨_,test⟩ := blockTest M
  obtain ⟨_,_,a,b⟩ := test _ _ h c
  exact b a

private theorem sparse [Nonempty X] (h : Block M A) :
    ∃ x y z t, M.L x y = 1 ∧ M.L y z = 1 ∧ M.L z t = 1 ∧ M.L t x = 1 ∧
      ¬ A x ∧ ¬ A y ∧ ¬ A z := by
  obtain ⟨x,y,a,b,xy⟩ := outside h
  have n : x ≠ y := by rintro rfl; rw [M.L_self] at xy; contradiction
  obtain ⟨p,xp,yp⟩ := bracket M (.inr rfl) (.inl rfl) n
  have px : M.L p x = 1 := rev (.inr rfl) xp
  have d : y ≠ p := by rintro rfl; rw [M.L_self] at yp; contradiction
  have m : ¬ Red (M.L y p) := by rw [yp]; unfold Red; omega
  obtain ⟨q,yq,pq⟩ := both (.inl rfl) (.inr rfl) d m
  have qp : M.L q p = 1 := rev (.inr rfl) pq
  by_cases u : A p
  · by_cases v : A q
    · obtain ⟨z,yz,pz⟩ := both (.inl rfl) (.inl rfl) d m
      have e : x ≠ z := by
        intro eq
        rw [← eq,rev (.inl rfl) xy] at yz
        contradiction
      obtain ⟨t,xt,zt⟩ := both (.inr rfl) (.inl rfl) e (comparable M (.inl rfl) px pz)
      exact ⟨x,y,z,t,xy,yz,zt,rev (.inr rfl) xt,a,b,h.forbids qp pz v u⟩
    exact ⟨x,y,q,p,xy,yq,qp,px,a,b,v⟩
  exact ⟨p,x,y,q,px,xy,yq,qp,u,a,b⟩

open Classical in
private theorem atMostTwo (h : Block M A) (xy : M.L x y = 1) (yz : M.L y z = 1)
    (zt : M.L z t = 1) (tx : M.L t x = 1) :
    (if A x then 1 else 0) + (if A y then 1 else 0) +
      (if A z then 1 else 0) + (if A t then 1 else 0) ≤ 2 := by
  have a := h.forbids xy yz
  have b := h.forbids yz zt
  have c := h.forbids zt tx
  have d := h.forbids tx xy
  split_ifs <;> first | decide | tauto

open Classical in
/-- For any nonempty finite family of blocks, some point occurs in
strictly fewer than half of them. Repetitions are allowed. -/
theorem belowHalf [Nonempty X] {I : Type*} [Fintype I] [Nonempty I]
    (B : I → X → Prop) (h : ∀ i, Block M (B i)) :
    ∃ x, 2 * (Finset.univ.filter fun i ↦ B i x).card < Fintype.card I := by
  obtain ⟨j⟩ := ‹Nonempty I›
  obtain ⟨x,y,z,t,xy,yz,zt,tx,a,b,c⟩ := sparse (h j)
  have l : (∑ i, ((if B i x then 1 else 0) + (if B i y then 1 else 0) +
      (if B i z then 1 else 0) + (if B i t then 1 else 0))) < ∑ _i : I, 2 := by
    apply Finset.sum_lt_sum (fun i _ ↦ atMostTwo (h i) xy yz zt tx)
    exact ⟨j,Finset.mem_univ _,by by_cases e : B j t <;> simp [a,b,c,e]⟩
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,Finset.sum_const,
    Finset.card_univ,smul_eq_mul] at l
  by_contra! no
  have := no x
  have := no y
  have := no z
  have := no t
  omega

end Block
end RACatalog.S0N2.RA79
