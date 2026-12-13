/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IncidenceCount

/-!
# A multigraph obstruction on eleven indices

The two low targets of a high index are the endpoints of an edge.
A repeated endpoint counts twice towards the degree bound. The
six-point construction would place each edge in a set of four vertices
containing at least seven edges, and more for a repeated edge.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Finset
variable {I J : Type*} [Fintype I] [DecidableEq J]

def internalRows (A : I → Finset J) (S : Finset J) := univ.filter fun i ↦ A i ⊆ S
def parallelRows (A : I → Finset J) (a : I) := univ.filter fun i ↦ A i = A a

/-- The weight of a singleton edge at its sole vertex is two. -/
def incidence (A : I → Finset J) (i : I) (j : J) :=
  (if j ∈ A i then 1 else 0) + (if A i = {j} then 1 else 0)

structure DenseFour (A : I → Finset J) : Prop where
  eleven : Fintype.card I = 11
  size : ∀ i, (A i).Nonempty ∧ (A i).card ≤ 2
  degree : ∀ j, (∑ i, incidence A i j) ≤ 4
  dense : ∀ a, ∃ S, A a ⊆ S ∧ S.card ≤ (A a).card + 2 ∧
    6 + (parallelRows A a).card ≤ (internalRows A S).card

namespace DenseFour
variable {A : I → Finset J} (h : DenseFour A)
include h

private theorem two {S : Finset J} {i : I} (m : A i ⊆ S) :
    (∑ j ∈ S, incidence A i j) = 2 := by
  have z := (h.size i).1.card_pos
  have small := (h.size i).2
  simp only [incidence,sum_add_distrib,sum_boole,Nat.cast_id,filter_mem_eq_inter,
    inter_eq_right.mpr m]
  by_cases one : (A i).card = 1
  · obtain ⟨j,e⟩ := card_eq_one.mp one
    have u := m (e.symm ▸ mem_singleton_self j)
    have t : (S.filter fun x ↦ j = x) = {j} := by ext x; simp; grind
    simp [e,t]
  have empty : S.filter (fun j ↦ A i = {j}) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j c
    exact one (card_eq_one.mpr ⟨j,(mem_filter.mp c).2⟩)
  rw [empty,card_empty]
  omega

private theorem sumBound (S : Finset J) :
    (∑ i, ∑ j ∈ S, incidence A i j) ≤ 4 * S.card := by
  rw [sum_comm,mul_comm]
  simpa only [smul_eq_mul] using
    sum_le_card_nsmul S (fun j ↦ ∑ i, incidence A i j) 4 (fun j _ ↦ h.degree j)

private theorem inside (S : Finset J) :
    (internalRows A S).card ≤ 2 * S.card := by
  have c : (∑ i ∈ internalRows A S, ∑ j ∈ S, incidence A i j) =
      ∑ _i ∈ internalRows A S, 2 :=
    sum_congr rfl fun _ m ↦ h.two (mem_filter.mp m).2
  have b := (sum_le_sum_of_subset (f := fun i ↦ ∑ j ∈ S, incidence A i j)
    (subset_univ (internalRows A S))).trans (h.sumBound S)
  rw [c,sum_const,smul_eq_mul] at b
  omega

private theorem sizes (i : I) :
    (A i).card = 2 ∧ (parallelRows A i).card ≤ 2 ∧
    ∃ S, A i ⊆ S ∧ S.card = 4 ∧ 6 + (parallelRows A i).card ≤ (internalRows A S).card := by
  obtain ⟨S,m,u,v⟩ := h.dense i
  have pos : 0 < (parallelRows A i).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have := h.inside S
  have := (h.size i).2
  exact ⟨by omega,by omega,S,m,by omega,v⟩

private theorem closed {S : Finset J} (s : S.card = 4) (eight : (internalRows A S).card = 8)
    {i : I} (m : i ∉ internalRows A S) : Disjoint (A i) S := by
  classical
  apply disjoint_left.mpr
  intro j u v
  have pos : 0 < ∑ j ∈ S, incidence A i j := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := incidence A i) (fun _ _ ↦ Nat.zero_le _) v)
    simp [incidence,u]
  have l := (sum_le_sum_of_subset (f := fun i ↦ ∑ j ∈ S, incidence A i j)
    (subset_univ (insert i (internalRows A S)))).trans (h.sumBound S)
  have c : (∑ i ∈ internalRows A S, ∑ j ∈ S, incidence A i j) =
      ∑ _i ∈ internalRows A S, 2 :=
    sum_congr rfl fun _ p ↦ h.two (mem_filter.mp p).2
  rw [sum_insert m,c,sum_const,smul_eq_mul,eight,s] at l
  omega

private theorem repeated : ∃ a, 2 ≤ (parallelRows A a).card := by
  classical
  have n := h.eleven
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨_,_,S,_,s,d⟩ := h.sizes a
  have p : 0 < (parallelRows A a).card := card_pos.mpr ⟨a,by simp [parallelRows]⟩
  have small : (S.powersetCard 2).card < (internalRows A S).card := by
    rw [card_powersetCard,s]
    exact lt_of_le_of_lt (show Nat.choose 4 2 ≤ 6 by decide) (by omega)
  have maps : Set.MapsTo A (internalRows A S) (S.powersetCard 2) :=
    fun i m ↦ mem_powersetCard.mpr ⟨(mem_filter.mp m).2,(h.sizes i).1⟩
  obtain ⟨i,_,j,_,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to small maps
  exact ⟨j,one_lt_card.mpr ⟨i,by simp [parallelRows,e],j,by simp [parallelRows],ne⟩⟩

/-- No such graph exists. A parallel pair forces a four-vertex
component with eight edges, stranding the three remaining edges. -/
theorem impossible : False := by
  classical
  have n := h.eleven
  obtain ⟨a,v⟩ := h.repeated
  obtain ⟨_,_,S,_,s,d⟩ := h.sizes a
  have eight : (internalRows A S).card = 8 := by
    have := h.inside S
    omega
  obtain ⟨i,_,e⟩ := exists_mem_notMem_of_card_lt_card
    (show (internalRows A S).card < univ.card by rw [card_univ]; omega)
  obtain ⟨two,_,T,sub,t,u⟩ := h.sizes i
  have p : 0 < (parallelRows A i).card := card_pos.mpr ⟨i,by simp [parallelRows]⟩
  have inter : (S ∩ T).card ≤ 2 := by
    have dis : Disjoint (A i) (S ∩ T) := (h.closed s eight e).mono_right inter_subset_left
    have bound := card_le_card (union_subset sub (inter_subset_right (s₁ := S) (s₂ := T)))
    rw [card_union_of_disjoint dis,two,t] at bound
    omega
  let U := internalRows A S ∩ internalRows A T
  have big : 4 ≤ U.card := by
    have l := card_union_add_card_inter (internalRows A S) (internalRows A T)
    have r := card_le_univ (internalRows A S ∪ internalRows A T)
    unfold U
    omega
  have all (j) (m : j ∈ U) : A j = S ∩ T := by
    obtain ⟨b,c⟩ := mem_inter.mp m
    apply eq_of_subset_of_card_le (subset_inter (mem_filter.mp b).2 (mem_filter.mp c).2)
    rw [(h.sizes j).1]
    exact inter
  obtain ⟨j,m⟩ := card_pos.mp (show U.card > 0 by omega)
  have le : U ⊆ parallelRows A j := fun k q ↦
    mem_filter.mpr ⟨mem_univ _,(all k q).trans (all j m).symm⟩
  have := (card_le_card le).trans (h.sizes j).2.1
  omega

end DenseFour
end RACatalog.S0N2.RA79.UnsignedEnd
