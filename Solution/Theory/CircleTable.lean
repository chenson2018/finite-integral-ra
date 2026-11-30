/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.TreeTable
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Representations from trees of circles

This file gives trees of tables, in the sense of `Solution.Theory.TreeTable`, with infinitely many
digits. The digits are the rational numbers, and the digit `q` stands for the point `q * √2` of
the circle of the real numbers modulo `1`, scaled to the circumference `m`: these points are
dense, no two of them are equal, and the clockwise distance between two of them is not an
integer. The atom of two distinct digits is given by the integer part of the clockwise distance
from the first to the second, a number below `m`, the *sector* of the pair: a list `A` gives the
atom of each sector.

Whether this is a tree of tables is a finite condition on `A`, `CycleCode.IsCircleTable`, which
is decidable: the sectors of the three pairs of a triangle are `p`, `q` and `p + q` or
`p + q + 1` modulo `m`, and conversely a pair with the sector `p + q` or `p + q + 1` modulo `m`
has a third digit with the sectors `p` and `q`. A cyclic group of digits with the atoms given by
intervals lacks the second property at the ends of the intervals.

The main result is `IntegralAtom.representable_of_circleTable`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace CircleDigit

variable {m : ℕ} {q q₁ q₂ : ℚ}

/-- The position of the digit `q` on the circle of circumference `m`, as a real number from `0`
up to `m`. -/
noncomputable def pos (m : ℕ) (q : ℚ) : ℝ := m * Int.fract ((q : ℝ) * √2)

theorem pos_nonneg (m : ℕ) (q : ℚ) : 0 ≤ pos m q :=
  mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg _)

theorem pos_lt (hm : 0 < m) (q : ℚ) : pos m q < m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have := Int.fract_lt_one ((q : ℝ) * √2)
  calc pos m q < m * 1 := mul_lt_mul_of_pos_left this hm'
    _ = m := mul_one _

theorem pos_zero (m : ℕ) : pos m 0 = 0 := by simp [pos]

/-- The position of a digit other than `0` is not an integer. -/
theorem pos_ne_intCast (hm : 0 < m) (hq : q ≠ 0) (z : ℤ) : pos m q ≠ z := by
  intro h
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfr : Int.fract ((q : ℝ) * √2) = z / m := by
    rw [eq_div_iff hm', mul_comm]
    exact h
  have hx := Int.floor_add_fract ((q : ℝ) * √2)
  rw [hfr] at hx
  refine (irrational_sqrt_two.ratCast_mul hq).ne_rat
    ((⌊(q : ℝ) * √2⌋ : ℚ) + (z : ℚ) / (m : ℚ)) ?_
  push_cast
  exact hx.symm

theorem pos_ne_natCast (hm : 0 < m) (hq : q ≠ 0) (p : ℕ) : pos m q ≠ p :=
  mod_cast pos_ne_intCast hm hq p

/-- The position of a sum is the sum of the positions, once around the circle or not. -/
theorem pos_add (m : ℕ) (q₁ q₂ : ℚ) :
    pos m (q₁ + q₂) = pos m q₁ + pos m q₂ ∨ pos m (q₁ + q₂) = pos m q₁ + pos m q₂ - m := by
  obtain ⟨z, hz⟩ := Int.fract_add ((q₁ : ℝ) * √2) ((q₂ : ℝ) * √2)
  have h₀ := Int.fract_nonneg ((q₁ : ℝ) * √2 + (q₂ : ℝ) * √2)
  have h₁ := Int.fract_lt_one ((q₁ : ℝ) * √2 + (q₂ : ℝ) * √2)
  have h₂ := Int.fract_nonneg ((q₁ : ℝ) * √2)
  have h₃ := Int.fract_lt_one ((q₁ : ℝ) * √2)
  have h₄ := Int.fract_nonneg ((q₂ : ℝ) * √2)
  have h₅ := Int.fract_lt_one ((q₂ : ℝ) * √2)
  have hlo : (-2 : ℝ) < z := by rw [← hz]; linarith
  have hhi : (z : ℝ) < 1 := by rw [← hz]; linarith
  have hz' : z = 0 ∨ z = -1 := by
    have h₆ : -2 < z := by exact_mod_cast hlo
    have h₇ : z < 1 := by exact_mod_cast hhi
    omega
  have hsum : ((q₁ + q₂ : ℚ) : ℝ) * √2 = (q₁ : ℝ) * √2 + (q₂ : ℝ) * √2 := by
    push_cast
    ring
  unfold pos
  rw [hsum]
  rcases hz' with rfl | rfl
  · left
    have : Int.fract ((q₁ : ℝ) * √2 + (q₂ : ℝ) * √2) =
        Int.fract ((q₁ : ℝ) * √2) + Int.fract ((q₂ : ℝ) * √2) := by
      push_cast at hz
      linarith
    rw [this]
    ring
  · right
    have : Int.fract ((q₁ : ℝ) * √2 + (q₂ : ℝ) * √2) =
        Int.fract ((q₁ : ℝ) * √2) + Int.fract ((q₂ : ℝ) * √2) - 1 := by
      push_cast at hz
      linarith
    rw [this]
    ring

theorem pos_pos (hm : 0 < m) (hq : q ≠ 0) : 0 < pos m q :=
  lt_of_le_of_ne (pos_nonneg m q) fun h => pos_ne_natCast hm hq 0 (by rw [← h, Nat.cast_zero])

theorem pos_neg (hm : 0 < m) (hq : q ≠ 0) : pos m (-q) = m - pos m q := by
  have h₀ := pos_pos hm hq
  have h₁ := pos_pos hm (neg_ne_zero.mpr hq)
  rcases pos_add m q (-q) with h | h
  · rw [add_neg_cancel, pos_zero] at h
    linarith
  · rw [add_neg_cancel, pos_zero] at h
    linarith

/-- A digit with its position in a given interval. -/
theorem exists_pos (hm : 0 < m) {lo hi : ℝ} (hlo : 0 ≤ lo) (h : lo < hi) (hhi : hi ≤ m) :
    ∃ q : ℚ, lo < pos m q ∧ pos m q < hi := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs : (0 : ℝ) < √2 := by positivity
  have hd : (0 : ℝ) < m * √2 := mul_pos hm' hs
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (div_lt_div_of_pos_right h hd)
  have h₃ : lo < m * ((q : ℝ) * √2) := by
    have := (div_lt_iff₀ hd).mp h₁
    linarith
  have h₄ : m * ((q : ℝ) * √2) < hi := by
    have := (lt_div_iff₀ hd).mp h₂
    linarith
  have hfr : Int.fract ((q : ℝ) * √2) = (q : ℝ) * √2 := by
    refine Int.fract_eq_self.mpr ⟨?_, ?_⟩
    · by_contra hneg
      have := mul_neg_of_pos_of_neg hm' (not_le.mp hneg)
      linarith
    · by_contra hge
      have := mul_le_mul_of_nonneg_left (not_lt.mp hge) hm'.le
      linarith
  exact ⟨q, by rw [pos, hfr]; exact h₃, by rw [pos, hfr]; exact h₄⟩

/-- The sector of a digit: the integer part of its position. -/
noncomputable def sector (m : ℕ) (q : ℚ) : ℕ := ⌊pos m q⌋₊

theorem sector_lt (hm : 0 < m) (q : ℚ) : sector m q < m :=
  (Nat.floor_lt (pos_nonneg m q)).mpr (pos_lt hm q)

theorem sector_lt_pos (hm : 0 < m) (hq : q ≠ 0) : (sector m q : ℝ) < pos m q :=
  lt_of_le_of_ne (Nat.floor_le (pos_nonneg m q)) fun h => pos_ne_natCast hm hq _ h.symm

theorem pos_lt_sector (m : ℕ) (q : ℚ) : pos m q < sector m q + 1 := Nat.lt_floor_add_one _

theorem sector_eq {p : ℕ} (h₁ : (p : ℝ) < pos m q) (h₂ : pos m q < p + 1) : sector m q = p :=
  (Nat.floor_eq_iff (pos_nonneg m q)).mpr ⟨h₁.le, h₂⟩

theorem sector_neg (hm : 0 < m) (hq : q ≠ 0) : sector m (-q) = m - 1 - sector m q := by
  have h₁ := sector_lt_pos hm hq
  have h₂ := pos_lt_sector m q
  have h₃ := sector_lt hm q
  have hc : ((m - 1 - sector m q : ℕ) : ℝ) = m - 1 - sector m q := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  refine sector_eq ?_ ?_
  · rw [hc, pos_neg hm hq]
    linarith
  · rw [hc, pos_neg hm hq]
    linarith

/-- The sector of a sum is the sum of the sectors, or one more, modulo `m`. -/
theorem sector_add (hm : 0 < m) (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) (h : q₁ + q₂ ≠ 0) :
    sector m (q₁ + q₂) = (sector m q₁ + sector m q₂) % m ∨
      sector m (q₁ + q₂) = (sector m q₁ + sector m q₂ + 1) % m := by
  have a₁ := sector_lt_pos hm h₁
  have a₂ := pos_lt_sector m q₁
  have b₁ := sector_lt_pos hm h₂
  have b₂ := pos_lt_sector m q₂
  have c₁ := sector_lt_pos hm h
  have c₂ := pos_lt_sector m (q₁ + q₂)
  have hn := sector_lt hm (q₁ + q₂)
  rcases pos_add m q₁ q₂ with hp | hp
  · have e₁ : sector m (q₁ + q₂) < sector m q₁ + sector m q₂ + 2 := by
      have : (sector m (q₁ + q₂) : ℝ) < sector m q₁ + sector m q₂ + 2 := by linarith
      exact_mod_cast this
    have e₂ : sector m q₁ + sector m q₂ < sector m (q₁ + q₂) + 1 := by
      have : (sector m q₁ : ℝ) + sector m q₂ < sector m (q₁ + q₂) + 1 := by linarith
      exact_mod_cast this
    rcases (by omega : sector m (q₁ + q₂) = sector m q₁ + sector m q₂ ∨
      sector m (q₁ + q₂) = sector m q₁ + sector m q₂ + 1) with e | e
    · exact Or.inl (by rw [← e, Nat.mod_eq_of_lt hn])
    · exact Or.inr (by rw [← e, Nat.mod_eq_of_lt hn])
  · have e₁ : sector m (q₁ + q₂) + m < sector m q₁ + sector m q₂ + 2 := by
      have : (sector m (q₁ + q₂) : ℝ) + m < sector m q₁ + sector m q₂ + 2 := by linarith
      exact_mod_cast this
    have e₂ : sector m q₁ + sector m q₂ < sector m (q₁ + q₂) + m + 1 := by
      have : (sector m q₁ : ℝ) + sector m q₂ < sector m (q₁ + q₂) + m + 1 := by linarith
      exact_mod_cast this
    rcases (by omega : sector m (q₁ + q₂) + m = sector m q₁ + sector m q₂ ∨
      sector m (q₁ + q₂) + m = sector m q₁ + sector m q₂ + 1) with e | e
    · exact Or.inl (by rw [← e, Nat.add_mod_right, Nat.mod_eq_of_lt hn])
    · exact Or.inr (by rw [← e, Nat.add_mod_right, Nat.mod_eq_of_lt hn])

/-- A digit with a given sector. -/
theorem exists_sector (hm : 0 < m) {p : ℕ} (hp : p < m) : ∃ q : ℚ, q ≠ 0 ∧ sector m q = p := by
  obtain ⟨q, h₁, h₂⟩ := exists_pos hm (lo := p) (hi := p + 1) (Nat.cast_nonneg p) (by linarith)
    (by exact_mod_cast hp)
  refine ⟨q, fun h0 => ?_, sector_eq h₁ h₂⟩
  rw [h0, pos_zero] at h₁
  exact absurd h₁ (not_lt.mpr (Nat.cast_nonneg p))

/-- A digit whose sector is `p + q` or `p + q + 1` modulo `m` is the sum of a digit with the
sector `p` and a digit with the sector `q`. -/
theorem exists_sector_split (hm : 0 < m) {q₀ : ℚ} (h₀ : q₀ ≠ 0) {p q : ℕ} (hp : p < m)
    (hq : q < m) (h : sector m q₀ = (p + q) % m ∨ sector m q₀ = (p + q + 1) % m) :
    ∃ q₁ : ℚ, q₁ ≠ 0 ∧ q₁ ≠ q₀ ∧ sector m q₁ = p ∧ sector m (q₀ - q₁) = q := by
  have c₁ := sector_lt_pos hm h₀
  have c₂ := pos_lt_sector m q₀
  have hc := sector_lt hm q₀
  -- the position of `q₀`, once more around the circle or not, is between `p + q` and `p + q + 2`
  obtain ⟨k, hk, hlo, hhi⟩ : ∃ k : ℕ, k ≤ 1 ∧ (p : ℝ) + q < pos m q₀ + m * k ∧
      pos m q₀ + m * k < p + q + 2 := by
    have key : ∀ t : ℕ, t < 2 * m → sector m q₀ = t % m → ∃ k : ℕ, k ≤ 1 ∧
        sector m q₀ + m * k = t := fun t ht e => by
      by_cases htm : t < m
      · exact ⟨0, by omega, by rw [e, Nat.mod_eq_of_lt htm]; omega⟩
      · refine ⟨1, le_rfl, ?_⟩
        have : t % m = t - m := by
          rw [Nat.mod_eq_sub_mod (not_lt.mp htm), Nat.mod_eq_of_lt (by omega)]
        omega
    rcases h with e | e
    · obtain ⟨k, hk, hke⟩ := key (p + q) (by omega) e
      have hke' : (sector m q₀ : ℝ) + m * k = p + q := by exact_mod_cast hke
      exact ⟨k, hk, by linarith, by linarith⟩
    · obtain ⟨k, hk, hke⟩ := key (p + q + 1) (by omega) e
      have hke' : (sector m q₀ : ℝ) + m * k = p + q + 1 := by exact_mod_cast hke
      exact ⟨k, hk, by linarith, by linarith⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = pos m q₀ + m * k := ⟨_, rfl⟩
  rw [← hv] at hlo hhi
  have hpm : (p : ℝ) + 1 ≤ m := by exact_mod_cast hp
  have hqm : (q : ℝ) + 1 ≤ m := by exact_mod_cast hq
  obtain ⟨q₁, h₁, h₂⟩ := exists_pos hm (lo := max p (v - q - 1)) (hi := min (p + 1) (v - q))
    (le_max_of_le_left (Nat.cast_nonneg p))
    (max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
    ((min_le_left _ _).trans hpm)
  have u₁ : (p : ℝ) < pos m q₁ := (le_max_left _ _).trans_lt h₁
  have u₂ : v - q - 1 < pos m q₁ := (le_max_right _ _).trans_lt h₁
  have u₃ : pos m q₁ < p + 1 := h₂.trans_le (min_le_left _ _)
  have u₄ : pos m q₁ < v - q := h₂.trans_le (min_le_right _ _)
  have hq₁ : q₁ ≠ 0 := fun h0 => by
    rw [h0, pos_zero] at u₁
    exact absurd u₁ (not_lt.mpr (Nat.cast_nonneg p))
  -- the position of the difference is `v` minus the position of `q₁`
  have hdiff : pos m (q₀ - q₁) = v - pos m q₁ := by
    have w₀ := pos_nonneg m (q₀ - q₁)
    have w₁ := pos_lt hm (q₀ - q₁)
    have hv' : v = pos m q₀ ∨ v = pos m q₀ + m := by
      rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
      · exact Or.inl (by rw [hv, hk0, Nat.cast_zero, mul_zero, add_zero])
      · exact Or.inr (by rw [hv, hk1, Nat.cast_one, mul_one])
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    rcases pos_add m q₀ (-q₁) with hp' | hp' <;> rw [← sub_eq_add_neg, pos_neg hm hq₁] at hp' <;>
      rcases hv' with hv' | hv' <;> linarith
  refine ⟨q₁, hq₁, fun e => ?_, sector_eq u₁ u₃, sector_eq (by rw [hdiff]; linarith)
    (by rw [hdiff]; linarith)⟩
  subst e
  rw [sub_self, pos_zero] at hdiff
  linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

end CircleDigit

namespace CycleCode

variable {C : CycleCode} {m : ℕ} {A : ℕ → ℕ}

/-- The table of a tree of circles: the atom of two digits is the atom of the sector of their
difference. -/
noncomputable def circleTab (m : ℕ) (A : ℕ → ℕ) (d e : ℚ) : ℕ := A (CircleDigit.sector m (e - d))

/-- The conditions on the atoms of the `m` sectors of a circle under which the circle is a tree
of tables: the sectors of converse pairs have converse atoms; the triangles of the circle are
cycles, and atoms at different indices are compatible; every atom belongs to a sector; and a cycle
on the atom of a sector has two sectors for its two other atoms that add up to the sector,
unless one of the two other atoms is the atom of the sector or they are converses. -/
def IsCircleTable (C : CycleCode) (m : ℕ) (A : ℕ → ℕ) : Prop :=
  0 < m ∧
  (∀ p < m, A p ≠ 0 ∧ A p < C.k ∧ A (m - 1 - p) = C.conv (A p)) ∧
  (∀ p < m, ∀ q < m, C.cyc (A p) (A q) (A ((p + q) % m)) = true ∧
    C.cyc (A p) (A q) (A ((p + q + 1) % m)) = true ∧ C.cyc (A p) (A q) (A p) = true ∧
    C.cyc (A p) (A q) (A q) = true ∧ C.cyc (A p) (C.conv (A p)) (A q) = true) ∧
  (∀ a < C.k, a = 0 ∨ ∃ p < m, A p = a) ∧
  ∀ c < m, ∀ a < C.k, ∀ b < C.k, a = 0 ∨ b = 0 ∨ C.cyc a b (A c) = false ∨ a = A c ∨ b = A c ∨
    b = C.conv a ∨ ∃ p < m, ∃ q < m, A p = a ∧ A q = b ∧ (c = (p + q) % m ∨ c = (p + q + 1) % m)

instance (C : CycleCode) (m : ℕ) (A : ℕ → ℕ) : Decidable (IsCircleTable C m A) := by
  unfold IsCircleTable
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals first
    | infer_instance
    | exact @Nat.decidableBallLT _ _ fun _ _ => @Nat.decidableBallLT _ _ fun _ _ =>
        @Nat.decidableBallLT _ _ fun _ _ =>
          @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ <|
          @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ inferInstance

open CircleDigit in
/-- A circle whose sectors satisfy `IsCircleTable` is a tree of tables on the rational numbers. -/
theorem IsCircleTable.isTreeTableOn (h : IsCircleTable C m A) :
    IsTreeTableOn C (fun _ : ℚ => True) (circleTab m A) := by
  obtain ⟨hm, hlab, htri, hout, hwit⟩ := h
  have sub_ne {d e : ℚ} (hde : d ≠ e) : e - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hde)
  refine ⟨trivial, fun d _ e _ => ?_, fun d _ e _ g _ => ?_, fun d _ e _ d' _ e' _ => ?_,
    fun a ha => ?_, fun d _ e _ a ha b hb => ?_⟩
  · by_cases hde : d = e
    · exact Or.inl hde
    · have hl := hlab _ (sector_lt hm (e - d))
      refine Or.inr ⟨hl.1, hl.2.1, ?_⟩
      rw [circleTab, circleTab, ← neg_sub e d, sector_neg hm (sub_ne hde)]
      exact hl.2.2
  · by_cases hde : d = e
    · exact Or.inl hde
    by_cases hgd : g = d
    · exact Or.inr (Or.inl hgd)
    by_cases hge : g = e
    · exact Or.inr (Or.inr (Or.inl hge))
    have hsum : e - d = (g - d) + (e - g) := by ring
    have ht := htri _ (sector_lt hm (g - d)) _ (sector_lt hm (e - g))
    refine Or.inr (Or.inr (Or.inr ?_))
    rw [circleTab, circleTab, circleTab, hsum]
    rcases sector_add hm (sub_ne (Ne.symm hgd)) (sub_ne hge) (hsum ▸ sub_ne hde) with hs | hs
    · rw [hs]
      exact ht.1
    · rw [hs]
      exact ht.2.1
  · by_cases hde : d = e
    · exact Or.inl hde
    by_cases hde' : d' = e'
    · exact Or.inr (Or.inl hde')
    have ht := htri _ (sector_lt hm (e - d)) _ (sector_lt hm (e' - d'))
    exact Or.inr (Or.inr ⟨ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩)
  · rcases hout a ha with ha0 | ⟨p, hp, hpa⟩
    · exact Or.inl ha0
    · obtain ⟨q, hq, hqp⟩ := exists_sector hm hp
      exact Or.inr ⟨q, trivial, hq, by rw [circleTab, sub_zero, hqp, hpa]⟩
  · by_cases hde : d = e
    · exact Or.inl hde
    rcases hwit _ (sector_lt hm (e - d)) a ha b hb with h | h | h | h | h | h |
      ⟨p, hp, q, hq, hpa, hqb, hc⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · obtain ⟨q₁, h₁, h₂, hs₁, hs₂⟩ := exists_sector_split hm (sub_ne hde) hp hq hc
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨d + q₁, trivial, fun e₁ => h₁ (by linarith), fun e₁ => h₂ (by linarith), ?_, ?_⟩))))))
      · rw [circleTab, add_sub_cancel_left, hs₁, hpa]
      · rw [circleTab, show e - (d + q₁) = e - d - q₁ by ring, hs₂, hqb]

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when there is a list of the atoms of the
sectors of a circle that satisfies `CycleCode.IsCircleTable`. -/
theorem representable_of_circleTable {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (A : List ℕ)
    (h : decide (CycleCode.IsCircleTable (cycleCode g) A.length (fun p => A.getD p 0)) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  have h := of_decide_eq_true h
  exact (cycleCodeSound g).representable_iff.mpr
    ⟨TreeSeq fun _ : ℚ => True, ⟨⟨fun _ => 0, fun _ => trivial, 0, 0, fun _ _ => rfl⟩⟩,
      ⟨CycleCode.treeRepOn (cycleCodeSound g).lawful h.isTreeTableOn⟩⟩

end IntegralAtom

end Cslib.RelationAlgebra
