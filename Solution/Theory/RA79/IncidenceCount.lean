/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IncidenceCut

/-!
# A finite incidence bound for the return cuts at one low support

Each high index i has a set B i of at most two indices including itself.
For every a the B i missing a fit into two sets of sizes one and two,
with each B i contained in a single set.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd

structure IncidenceCount (I : Type*) where
  B : I → Finset I
  self : ∀ i, i ∈ B i
  size : ∀ i, (B i).card ≤ 2
  row : ∀ a, ∃ P T : Finset I, P.card ≤ 1 ∧ T.card ≤ 2 ∧
    ∀ i, a ∈ B i ∨ B i ⊆ P ∨ B i ⊆ T

namespace IncidenceCount
variable {I : Type*} [Fintype I] (C : IncidenceCount I)
open Finset

include C

theorem four : Fintype.card I ≤ 4 := by
  classical
  let F (a : I) := univ.filter fun i ↦ a ∈ C.B i
  have total : (∑ a, (F a).card) = ∑ i, (C.B i).card := by
    calc
      _ = ∑ a, ∑ i, if a ∈ C.B i then 1 else 0 := by simp [F]
      _ = _ := by rw [sum_comm]; simp
  by_contra! many
  have lower (a) : 2 ≤ (F a).card ∧
      ((∀ i, 2 ≤ (C.B i).card) → 2 < (F a).card) := by
    obtain ⟨P,T,p,t,r⟩ := C.row a
    have sub : univ ⊆ F a ∪ P ∪ T := by
      intro i _
      rcases r i with m|m|m
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,m⟩))
      · exact mem_union_left _ (mem_union_right _ (m (C.self i)))
      exact mem_union_right _ (m (C.self i))
    have le := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) t))
    rw [card_univ] at le
    refine ⟨by omega,fun high ↦ ?_⟩
    have smaller : univ ⊆ F a ∪ T := by
      intro i _
      rcases r i with m|m|m
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,m⟩)
      · exact (not_lt_of_ge (high i) ((card_le_card m).trans_lt (by omega))).elim
      exact mem_union_right _ (m (C.self i))
    have h := (card_le_card smaller).trans (card_union_le _ _)
    rw [card_univ] at h
    omega
  have tight (i) : 2 ≤ (C.B i).card := by
    by_contra! bad
    have l := sum_lt_sum (s := univ) (fun j _ ↦ (C.size j).trans (lower j).1)
      ⟨i,mem_univ _,bad.trans_le (lower i).1⟩
    exact (ne_of_lt l) total.symm
  have ne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  exact (ne_of_lt (sum_lt_sum_of_nonempty univ_nonempty
    (fun i _ ↦ (C.size i).trans_lt ((lower i).2 tight)))) total.symm

/-- Each row which belongs to every B i counts a second time. -/
theorem capacity (D : Finset I) (h : ∀ a ∈ D, ∀ i, a ∈ C.B i) :
    Fintype.card I + D.card ≤ 4 := by
  classical
  by_cases le : Fintype.card I ≤ 2
  · have := card_le_univ D
    omega
  have small : D.card ≤ 1 := by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have sub (i) : D ⊆ C.B i := fun x e ↦ h x e i
    obtain ⟨i,_,miss⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < (univ : Finset I).card by
        rw [card_univ]; exact ((card_le_card (sub a)).trans (C.size a)).trans_lt (by omega))
    have strict : D ⊂ C.B i := ⟨sub i,fun r ↦ miss (r (C.self i))⟩
    exact Nat.le_of_lt_succ ((card_lt_card strict).trans_le (C.size i))
  by_cases empty : D = ∅
  · simpa [empty] using C.four
  obtain ⟨d,hd⟩ := ne_empty_iff_nonempty.mp empty
  obtain ⟨a,_,ad⟩ := exists_mem_ne (show 1 < (univ : Finset I).card by
    rw [card_univ]; omega) d
  obtain ⟨P,T,p,t,r⟩ := C.row a
  have take (i) (ai : a ≠ i) (id' : i ≠ d) : i ∈ T ∧ d ∈ T := by
    have sub : {i,d} ⊆ C.B i := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact C.self _
      exact h _ hd _
    have eq := eq_of_subset_of_card_le sub ((C.size i).trans (card_pair id').ge)
    rcases r i with m|m|m
    · rw [← eq] at m
      simp [ai,ad] at m
    · have f := (card_le_card (sub.trans m)).trans p
      rw [card_pair id'] at f
      omega
    exact ⟨m (C.self i),m (h d hd i)⟩
  obtain ⟨i,_,m⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,d} : Finset I).card < univ.card by rw [card_pair ad,card_univ]; omega)
  simp only [mem_insert,mem_singleton,not_or] at m
  have dt := (take i (Ne.symm m.1) m.2).2
  have sub : univ ⊆ insert a T := by
    intro j _
    by_cases e : j = a
    · exact mem_insert.mpr (.inl e)
    by_cases f : j = d
    · exact mem_insert.mpr (.inr (f.symm ▸ dt))
    exact mem_insert.mpr (.inr (take j (Ne.symm e) f).1)
  have v := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_univ] at v
  omega

end IncidenceCount
end RACatalog.S0N2.RA79.UnsignedEnd
