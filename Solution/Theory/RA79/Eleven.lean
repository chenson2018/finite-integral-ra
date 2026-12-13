/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndWeights
public import Solution.Theory.RA79.UnsignedTargets

/-!
# Excluding twelve supports by counting repeated returns

Take two returns per high support, using the low targets of the two
red signs. No low support occurs more than four times. The middle
blocks would therefore cover every point at least half the time.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal Filter
variable {X : Type*} {M : code.Rep X} {b : ℕ} [Nonempty X]
variable (k : Blue b) (no : ¬ FixedAnchor M b)

section
variable [Fintype (Index M b)] [Fintype (Index M (7 - b))]

private noncomputable def partner (e : Index M b × Bool) : Index M (7 - b) :=
  if e.2 then aim (br k) (.inl rfl) (pick e.1) else aim (br k) (.inr rfl) (pick e.1)

omit [Nonempty X] [Fintype (Index M b)] in
private theorem aimed (e : Index M b × Bool) : Hits e.1 (partner k e) := by
  have hit {d : ℕ} (r : Red d) : Hits e.1 (aim (br k) r (pick e.1)) := by
    apply (aim_eq (br k) r (pick e.1)).mono
    intro i h
    rw [← h]
    exact targetMem _ _ _
  unfold partner
  split <;> apply hit

include k no

open Classical in
private theorem weight (n : Fintype.card (Index M b) = 12) (j : Index M (7 - b)) :
    (Finset.univ.filter fun e : Index M b × Bool ↦ partner k e = j).card ≤ 4 := by
  let S := Finset.univ.filter fun i : Index M b ↦ Hits i j
  let T := Finset.univ.filter fun e : Index M b × Bool ↦ partner k e = j
  have proj (e) (m : e ∈ T) : e.1 ∈ S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2 ▸ aimed k e⟩
  by_cases single : ∃ a, (a,true) ∈ T ∧ (a,false) ∈ T
  · obtain ⟨a,u,v⟩ := single
    have p : aim (br k) (.inl rfl) (pick a) = j := (Finset.mem_filter.mp u).2
    have q : aim (br k) (.inr rfl) (pick a) = j := (Finset.mem_filter.mp v).2
    have one : ∀ᶠ r in U X, ∀ y, Red (M.L ((pick a).val r) y) → ¬ j.val y := by
      apply ((aim_eq (br k) (.inl rfl) (pick a)).and (aim_eq (br k) (.inr rfl) (pick a))).mono
      rintro r ⟨g,h⟩ y (e|e)
      · rw [← g.trans p]
        exact miss _ _ e
      rw [← h.trans q]
      exact miss _ _ e
    obtain ⟨t,all⟩ := singletonRow k no n j a one
    have count : S.card ≤ 2 := by
      have bound := countSupports k no t
      simp only [Finset.sum_boole,Nat.cast_id] at bound
      exact (Finset.card_le_card fun i e ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,all i (Finset.mem_filter.mp e).2⟩).trans bound
    have sub : T ⊆ S ×ˢ (Finset.univ : Finset Bool) :=
      fun e m ↦ Finset.mem_product.mpr ⟨proj e m,Finset.mem_univ _⟩
    refine (Finset.card_le_card sub).trans ?_
    rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
    omega
  refine (Finset.card_le_card_of_injOn Prod.fst proj ?_).trans (atMostFourHits k no n j)
  rintro ⟨a,u⟩ p ⟨c,v⟩ q e
  change a = c at e
  subst c
  cases u <;> cases v
  · rfl
  · exact (single ⟨a,q,p⟩).elim
  · exact (single ⟨a,p,q⟩).elim
  rfl

omit [Fintype (Index M (7 - b))] in
private theorem noTwelve (low : ¬ FixedAnchor M (7 - b))
    (n : Fintype.card (Index M b) = 12) : False := by
  have := finiteOfNoFixed (br k) low
  let := Fintype.ofFinite (Index M (7 - b))
  classical
  let E := Index M b × Bool
  have size : Fintype.card E = 24 := by
    rw [Fintype.card_prod,Fintype.card_bool,n]
  have : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  let f : E → Index M (7 - b) := partner k
  choose B z block cover _ using fun e : E ↦ (aimed k e).cut k
  obtain ⟨x,lt⟩ := Block.belowHalf B block
  have highCount : (∑ e : E, if e.1.val x then 1 else 0) ≤ 4 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,Finset.sum_add_distrib]
    exact Nat.add_le_add (countSupports k no x) (countSupports k no x)
  have lowCount : (∑ e : E, if (f e).val x then 1 else 0) ≤ 8 := by
    rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.univ)
      (g := f) (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ if j.val x then 1 else 0)]
    have u : (∑ j : Index M (7 - b), 4 * (if j.val x then 1 else 0)) ≤ 8 := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left 4 (countSupports (br k) low x)
    refine (Finset.sum_le_sum ?_).trans u
    intro j _
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (weight k no n j)
  have all : (∑ _e : E, 1) ≤ ∑ e : E, ((if e.1.val x then 1 else 0) +
      (if (f e).val x then 1 else 0) + (if B e x then 1 else 0)) := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have h : e.1.val x ∨ (f e).val x ∨ B e x := cover e x
    grind only
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at all highCount lowCount
  omega

end

include k no in
/-- Without a fixed anchor at either end, each end has at most eleven
unsigned supports. -/
theorem atMostEleven (low : ¬ FixedAnchor M (7 - b)) :
    Finite (Index M b) ∧ Nat.card (Index M b) ≤ 11 := by
  obtain ⟨fin,bound⟩ := atMostTwelve k no
  let := Fintype.ofFinite (Index M b)
  refine ⟨fin,?_⟩
  by_contra! bad
  exact noTwelve k no low (by rw [← Nat.card_eq_fintype_card]; omega)

end RACatalog.S0N2.RA79.UnsignedEnd
