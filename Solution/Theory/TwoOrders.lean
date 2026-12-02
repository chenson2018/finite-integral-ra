/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.LevelTable
public import Solution.Theory.FiniteRep
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith

/-!
# Representations on two independent dense orders divided into classes

This file generalizes `Solution.Theory.ClassOrder` to two linear orders. The points of the
representations are points of the plane, compared by their first and by their second coordinate,
no two with the same first or the same second coordinate, and divided into `m` classes, each of
which is dense in the plane: every open box contains a point of every class. The atom of two
points `x` and `y` with `x` below `y` in the first order depends only on the classes `i` of `x`
and `j` of `y` and on whether `x` is also below `y` in the second order, through a matrix: it is
the entry `M i j q`, where `q` is that comparison, and the atom of `y` and `x` is its converse.

The point with the rational coordinates `(a, b)` is at `(a + b * √2, a - b * √2)`, and its class
is the 2-adic class of `b` of `Solution.Theory.LevelTable`; the classes below `m` are used. The
witnesses of a cycle on a pair lie in one of the nine boxes cut out by the two coordinates of the
two points, in any class, so whether this is a network is a finite condition on the matrix,
`CycleCode.IsTwoOrders`, which is decidable. The representation is `CycleCode.IsTwoOrders.rep`,
and the main result is `IntegralAtom.representable_of_twoOrders`. A matrix that does not depend
on the second comparison is a matrix of `Solution.Theory.ClassOrder`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

/-- Whether three comparisons of three distinct points of a linear order are consistent: `b` says
that the first point is below the second, `p` that the first is below the third, and `q` that
the third is below the second. -/
def Fits (b p q : Bool) : Bool := p != q || p == b

/-- The comparisons of three distinct real numbers are consistent. -/
theorem fits_decide {α β γ : ℝ} (h₁ : α ≠ γ) (h₂ : γ ≠ β) :
    Fits (decide (α < β)) (decide (α < γ)) (decide (γ < β)) = true := by
  rcases lt_or_gt_of_ne h₁ with h₃ | h₃ <;> rcases lt_or_gt_of_ne h₂ with h₄ | h₄
  · simp [Fits, h₃, h₄, h₃.trans h₄]
  · simp [Fits, h₃, not_lt.mpr h₄.le]
  · simp [Fits, not_lt.mpr h₃.le, h₄]
  · simp [Fits, not_lt.mpr h₃.le, not_lt.mpr h₄.le, not_lt.mpr (h₄.trans h₃).le]

/-- For two distinct real numbers and consistent comparisons with a third, an interval of
third numbers with these comparisons. -/
theorem exists_interval {α β : ℝ} (hαβ : α ≠ β) {p q : Bool}
    (h : Fits (decide (α < β)) p q = true) :
    ∃ lo hi : ℝ, lo < hi ∧ ∀ γ, lo < γ → γ < hi →
      γ ≠ α ∧ γ ≠ β ∧ decide (α < γ) = p ∧ decide (γ < β) = q := by
  cases p <;> cases q
  · have hβα : β < α := by
      rcases lt_or_gt_of_ne hαβ with h' | h'
      · simp [Fits, h'] at h
      · exact h'
    refine ⟨β, α, hβα, fun γ h₁ h₂ => ⟨h₂.ne, h₁.ne', ?_, ?_⟩⟩ <;> simp [not_lt.mpr h₁.le,
      not_lt.mpr h₂.le]
  · refine ⟨min α β - 1, min α β, by linarith, fun γ h₁ h₂ => ?_⟩
    have h₃ := min_le_left α β
    have h₄ := min_le_right α β
    exact ⟨by linarith, by linarith, by simp; linarith, by simp; linarith⟩
  · refine ⟨max α β, max α β + 1, by linarith, fun γ h₁ h₂ => ?_⟩
    have h₃ := le_max_left α β
    have h₄ := le_max_right α β
    exact ⟨by linarith, by linarith, by simp; linarith, by simp; linarith⟩
  · have hαβ' : α < β := by
      rcases lt_or_gt_of_ne hαβ with h' | h'
      · exact h'
      · simp [Fits, not_lt.mpr h'.le] at h
    exact ⟨α, β, hαβ', fun γ h₁ h₂ => ⟨h₁.ne', h₂.ne, by simp [h₁], by simp [h₂]⟩⟩

/-- The points of `m` classes in the plane: rational coordinates `(a, b)` such that the 2-adic
class of `b` is below `m`. -/
def TwoPoint (m : ℕ) : Type := {x : ℚ × ℚ // TreeNode.levelClass x.2 < m}

namespace TwoPoint

variable {m : ℕ}

instance : DecidableEq (TwoPoint m) := inferInstanceAs (DecidableEq (Subtype _))

/-- The class of a point. -/
noncomputable def cls (x : TwoPoint m) : ℕ := TreeNode.levelClass x.val.2

theorem cls_lt (x : TwoPoint m) : x.cls < m := x.property

/-- The first coordinate of a point. -/
noncomputable def u (x : TwoPoint m) : ℝ := x.val.1 + x.val.2 * √2

/-- The second coordinate of a point. -/
noncomputable def v (x : TwoPoint m) : ℝ := x.val.1 - x.val.2 * √2

private theorem sqrt2_indep {a b a' b' : ℚ} (h : (a : ℝ) + b * √2 = a' + b' * √2) :
    a = a' ∧ b = b' := by
  by_cases hb : b = b'
  · subst hb
    refine ⟨?_, rfl⟩
    have : (a : ℝ) = a' := by linarith
    exact_mod_cast this
  · have hne : ((b : ℝ) - b') ≠ 0 := fun h0 => hb (by exact_mod_cast sub_eq_zero.mp h0)
    have h2 : √2 = ((a' - a) / (b - b') : ℚ) := by
      push_cast
      rw [eq_div_iff hne]
      linarith
    exact absurd h2 (irrational_sqrt_two.ne_rat _)

theorem u_injective : Function.Injective (u (m := m)) := by
  intro x y h
  obtain ⟨h₁, h₂⟩ := sqrt2_indep h
  exact Subtype.ext (Prod.ext h₁ h₂)

theorem v_injective : Function.Injective (v (m := m)) := by
  intro x y h
  obtain ⟨h₁, h₂⟩ := sqrt2_indep (a := x.val.1) (b := -x.val.2) (a' := y.val.1)
    (b' := -y.val.2) (by push_cast; unfold v at h; linarith)
  exact Subtype.ext (Prod.ext h₁ (neg_inj.mp h₂))

/-- Every open box contains a point of every class. -/
theorem exists_box {l : ℕ} (hl : l < m) {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ < u₂) (hv : v₁ < v₂) :
    ∃ z : TwoPoint m, z.cls = l ∧ u₁ < z.u ∧ z.u < u₂ ∧ v₁ < z.v ∧ z.v < v₂ := by
  set r : ℝ := min (u₂ - u₁) (v₂ - v₁) / 4 with hr
  have hr₁ : r ≤ (u₂ - u₁) / 4 := by rw [hr]; gcongr; exact min_le_left _ _
  have hr₂ : r ≤ (v₂ - v₁) / 4 := by rw [hr]; gcongr; exact min_le_right _ _
  have hr₀ : 0 < r := by rw [hr]; exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  set w₀ : ℝ := ((u₁ + u₂) - (v₁ + v₂)) / 4 with hw₀
  set a₀ : ℝ := ((u₁ + u₂) + (v₁ + v₂)) / 4 with ha₀
  have hs : (0 : ℝ) < √2 := by positivity
  -- the second rational coordinate: `b * √2` is close to `w₀`, and `b` has the class `l`
  obtain ⟨c₁, h₁, h₂⟩ := exists_rat_btwn (div_lt_div_of_pos_right (show w₀ - r < w₀ by linarith) hs)
  obtain ⟨c₂, h₃, h₄⟩ := exists_rat_btwn h₂
  obtain ⟨b, hb₁, hb₂, hbl⟩ := TreeNode.exists_levelClass l (show c₁ < c₂ by exact_mod_cast h₃)
  have hb₁' : w₀ - r < b * √2 := by
    have := (div_lt_iff₀ hs).mp (h₁.trans (by exact_mod_cast hb₁ : (c₁ : ℝ) < b))
    linarith
  have hb₂' : (b : ℝ) * √2 < w₀ + r := by
    have h₅ : (b : ℝ) < (w₀ + r) / √2 :=
      (show (b : ℝ) < c₂ by exact_mod_cast hb₂).trans (h₄.trans (div_lt_div_of_pos_right
        (by linarith) hs))
    have := (lt_div_iff₀ hs).mp h₅
    linarith
  -- the first rational coordinate
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (show a₀ - r < a₀ + r by linarith)
  refine ⟨⟨(a, b), by rw [hbl]; exact hl⟩, hbl, ?_, ?_, ?_, ?_⟩ <;> simp only [u, v] <;>
    linarith

end TwoPoint

namespace CycleCode

variable {C : CycleCode} {m : ℕ} {M : ℕ → ℕ → Bool → ℕ}

/-- The atom of a point of the class `i` and a point of the class `j`, where `p` says that the
first point is below the second in the first order and `q` that it is below in the second
order. -/
def twoLab (C : CycleCode) (M : ℕ → ℕ → Bool → ℕ) (i j : ℕ) (p q : Bool) : ℕ :=
  if p then M i j q else C.conv (M j i !q)

/-- The conditions on a matrix of atoms under which `m` dense classes of two independent dense
orders are a network, where `M i j q` is the atom of a point of the class `i` and a point of the
class `j` that is greater in the first order, and greater in the second exactly when `q`: the
entries are diversity atoms; for such a pair and a third point of the class `l` in any of the
consistent positions, the triangle is a cycle; at a point of the class `i` every atom labels a
pair with some point; and a cycle `(a, b, M i j q)` with diversity atoms `a` and `b` is the
triangle of some class `l` and position. -/
def IsTwoOrders (C : CycleCode) (m : ℕ) (M : ℕ → ℕ → Bool → ℕ) : Prop :=
  0 < m ∧
  (∀ i < m, ∀ j < m, ∀ q : Bool, M i j q ≠ 0 ∧ M i j q < C.k) ∧
  (∀ i < m, ∀ j < m, ∀ l < m, ∀ q p₁ q₁ p₂ q₂ : Bool, Fits true p₁ q₁ = false ∨
    Fits q p₂ q₂ = false ∨ C.cyc (twoLab C M i l p₁ p₂) (twoLab C M l j q₁ q₂) (M i j q) = true) ∧
  (∀ i < m, ∀ a < C.k, a = 0 ∨ ∃ l < m, ∃ p q : Bool, twoLab C M i l p q = a) ∧
  ∀ i < m, ∀ j < m, ∀ q : Bool, ∀ a < C.k, ∀ b < C.k, a = 0 ∨ b = 0 ∨
    C.cyc a b (M i j q) = false ∨ ∃ l < m, ∃ p₁ q₁ p₂ q₂ : Bool, Fits true p₁ q₁ = true ∧
      Fits q p₂ q₂ = true ∧ twoLab C M i l p₁ p₂ = a ∧ twoLab C M l j q₁ q₂ = b

instance (C : CycleCode) (m : ℕ) (M : ℕ → ℕ → Bool → ℕ) : Decidable (IsTwoOrders C m M) := by
  unfold IsTwoOrders
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals first
    | infer_instance
    | exact @Nat.decidableBallLT _ _ fun _ _ => @Nat.decidableBallLT _ _ fun _ _ =>
        @Bool.instDecidableForallOfDecidablePred _ fun _ => @Nat.decidableBallLT _ _ fun _ _ =>
          @Nat.decidableBallLT _ _ fun _ _ => inferInstance

open TwoPoint

/-- The atom of two points: `0` for a point and itself, and otherwise the entry of `twoLab` at
their classes and comparisons. -/
noncomputable def twoLabel (C : CycleCode) (M : ℕ → ℕ → Bool → ℕ) (x y : TwoPoint m) : ℕ :=
  if x = y then 0 else twoLab C M x.cls y.cls (decide (x.u < y.u)) (decide (x.v < y.v))

theorem twoLabel_self (x : TwoPoint m) : twoLabel C M x x = 0 := by simp [twoLabel]

theorem twoLabel_of_ne {x y : TwoPoint m} (h : x ≠ y) :
    twoLabel C M x y = twoLab C M x.cls y.cls (decide (x.u < y.u)) (decide (x.v < y.v)) :=
  ite_eq_right h

theorem twoLabel_of_lt {x y : TwoPoint m} (h : x.u < y.u) :
    twoLabel C M x y = M x.cls y.cls (decide (x.v < y.v)) := by
  rw [twoLabel_of_ne (fun e => h.ne (congrArg u e)), twoLab, ite_eq_left (decide_eq_true h)]

namespace IsTwoOrders

theorem entry_lt (h : IsTwoOrders C m M) {i j : ℕ} (hi : i < m) (hj : j < m) (q : Bool) :
    M i j q < C.k := (h.2.1 i hi j hj q).2

/-- A third point of a given class in a consistent position with respect to two points. -/
theorem exists_third {x y : TwoPoint m} (hxy : x ≠ y) {l : ℕ} (hl : l < m) {p₁ q₁ p₂ q₂ : Bool}
    (f₁ : Fits (decide (x.u < y.u)) p₁ q₁ = true) (f₂ : Fits (decide (x.v < y.v)) p₂ q₂ = true) :
    ∃ z, twoLabel C M x z = twoLab C M x.cls l p₁ p₂ ∧
      twoLabel C M z y = twoLab C M l y.cls q₁ q₂ := by
  obtain ⟨lo₁, hi₁, h₁, g₁⟩ := exists_interval (fun e => hxy (u_injective e)) f₁
  obtain ⟨lo₂, hi₂, h₂, g₂⟩ := exists_interval (fun e => hxy (v_injective e)) f₂
  obtain ⟨z, hz, hu₁, hu₂, hv₁, hv₂⟩ := exists_box hl h₁ h₂
  obtain ⟨hzx, hzy, e₁, e₂⟩ := g₁ z.u hu₁ hu₂
  obtain ⟨-, -, e₃, e₄⟩ := g₂ z.v hv₁ hv₂
  refine ⟨z, ?_, ?_⟩
  · rw [twoLabel_of_ne (fun e => hzx (congrArg u e).symm), hz, e₁, e₃]
  · rw [twoLabel_of_ne (fun e => hzy (congrArg u e)), hz, e₂, e₄]

variable (hC : C.Lawful) (h : IsTwoOrders C m M)
include hC h

theorem lab_lt {i j : ℕ} (hi : i < m) (hj : j < m) (p q : Bool) : twoLab C M i j p q < C.k := by
  cases p
  · exact hC.conv_lt (h.entry_lt hj hi _)
  · exact h.entry_lt hi hj _

theorem lab_swap {i j : ℕ} (hi : i < m) (hj : j < m) (p q : Bool) :
    twoLab C M j i (!p) (!q) = C.conv (twoLab C M i j p q) := by
  cases p
  · simp [twoLab, hC.conv_conv (h.entry_lt hj hi _)]
  · simp [twoLab]

theorem label_lt (x y : TwoPoint m) : twoLabel C M x y < C.k := by
  by_cases hxy : x = y
  · rw [hxy, twoLabel_self]
    exact hC.pos
  · rw [twoLabel_of_ne hxy]
    exact h.lab_lt hC x.cls_lt y.cls_lt _ _

theorem label_conv (x y : TwoPoint m) : twoLabel C M y x = C.conv (twoLabel C M x y) := by
  by_cases hxy : x = y
  · rw [hxy, twoLabel_self, hC.conv_zero]
  have hu : decide (y.u < x.u) = !decide (x.u < y.u) := by
    rcases lt_or_gt_of_ne (fun e => hxy (u_injective e)) with h' | h' <;>
      simp [h', not_lt.mpr h'.le]
  have hv : decide (y.v < x.v) = !decide (x.v < y.v) := by
    rcases lt_or_gt_of_ne (fun e => hxy (v_injective e)) with h' | h' <;>
      simp [h', not_lt.mpr h'.le]
  rw [twoLabel_of_ne hxy, twoLabel_of_ne (Ne.symm hxy), hu, hv,
    h.lab_swap hC x.cls_lt y.cls_lt]

theorem cyc_of_lt {x y : TwoPoint m} (z : TwoPoint m) (hxy : x.u < y.u) :
    C.cyc (twoLabel C M x z) (twoLabel C M z y) (twoLabel C M x y) = true := by
  have hl := h.entry_lt x.cls_lt y.cls_lt (decide (x.v < y.v))
  by_cases hzx : z = x
  · rw [hzx, twoLabel_self]
    exact (hC.cyc_zero_left (h.label_lt hC x y) (h.label_lt hC x y)).mpr rfl
  by_cases hzy : z = y
  · rw [hzy, twoLabel_self]
    exact (hC.cyc_zero_right (h.label_lt hC x y) (h.label_lt hC x y)).mpr rfl
  have hux : x.u ≠ z.u := fun e => hzx (u_injective e).symm
  have huy : z.u ≠ y.u := fun e => hzy (u_injective e)
  have hvx : x.v ≠ z.v := fun e => hzx (v_injective e).symm
  have hvy : z.v ≠ y.v := fun e => hzy (v_injective e)
  have f₁ := fits_decide hux huy
  rw [decide_eq_true hxy] at f₁
  have f₂ := fits_decide hvx hvy
  rw [twoLabel_of_ne (Ne.symm hzx), twoLabel_of_ne hzy, twoLabel_of_lt hxy]
  rcases h.2.2.1 _ x.cls_lt _ y.cls_lt _ z.cls_lt (decide (x.v < y.v)) _ _ _ _ with e | e | e
  · rw [f₁] at e
    exact absurd e (by simp)
  · rw [f₂] at e
    exact absurd e (by simp)
  · exact e

theorem cyc (x y z : TwoPoint m) :
    C.cyc (twoLabel C M x z) (twoLabel C M z y) (twoLabel C M x y) = true := by
  rcases lt_trichotomy x.u y.u with hxy | hxy | hxy
  · exact h.cyc_of_lt hC z hxy
  · rw [u_injective hxy, twoLabel_self, h.label_conv hC y z]
    exact hC.cyc_conv_self (h.label_lt hC y z)
  · have hc := hC.cyc_conv (h.label_lt hC y z) (h.label_lt hC z x) (h.label_lt hC y x)
      (h.cyc_of_lt hC z hxy)
    rwa [← h.label_conv hC, ← h.label_conv hC, ← h.label_conv hC] at hc

theorem wit_of_lt {x y : TwoPoint m} (hxy : x.u < y.u) {a b : ℕ} (ha : a < C.k)
    (hb : b < C.k) (hab : C.cyc a b (twoLabel C M x y) = true) :
    ∃ z, twoLabel C M x z = a ∧ twoLabel C M z y = b := by
  have hl := h.label_lt hC x y
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨x, twoLabel_self x, (hC.cyc_zero_left hb hl).mp hab⟩
  by_cases hb0 : b = 0
  · subst hb0
    exact ⟨y, (hC.cyc_zero_right ha hl).mp hab, twoLabel_self y⟩
  rw [twoLabel_of_lt hxy] at hab
  rcases (h.2.2.2.2 _ x.cls_lt _ y.cls_lt (decide (x.v < y.v)) a ha b hb).resolve_left ha0
    |>.resolve_left hb0
    with hf | ⟨l, hl, p₁, q₁, p₂, q₂, f₁, f₂, rfl, rfl⟩
  · exact absurd hab (by simp [hf])
  · exact exists_third (fun e => hxy.ne (congrArg u e)) hl (by rwa [decide_eq_true hxy]) f₂

theorem wit (x y : TwoPoint m) (a b : ℕ) (ha : a < C.k) (hb : b < C.k)
    (hab : C.cyc a b (twoLabel C M x y) = true) :
    ∃ z, twoLabel C M x z = a ∧ twoLabel C M z y = b := by
  rcases lt_trichotomy x.u y.u with hxy | hxy | hxy
  · exact h.wit_of_lt hC hxy ha hb hab
  · obtain rfl := u_injective hxy
    rw [twoLabel_self] at hab
    obtain rfl := (hC.cyc_zero ha hb).mp hab
    by_cases ha0 : a = 0
    · subst ha0
      exact ⟨x, twoLabel_self x, by rw [twoLabel_self, hC.conv_zero]⟩
    obtain ⟨l, hl, p, q, hpq⟩ := (h.2.2.2.1 _ x.cls_lt a ha).resolve_left ha0
    -- a point on the side of `x` that `p` and `q` give
    obtain ⟨lo₁, hi₁, h₁, g₁⟩ : ∃ lo hi : ℝ, lo < hi ∧ ∀ γ, lo < γ → γ < hi →
        γ ≠ x.u ∧ decide (x.u < γ) = p := by
      cases p
      · exact ⟨x.u - 1, x.u, by linarith, fun γ _ h₂ => ⟨h₂.ne, by simp [not_lt.mpr h₂.le]⟩⟩
      · exact ⟨x.u, x.u + 1, by linarith, fun γ h₁ _ => ⟨h₁.ne', by simp [h₁]⟩⟩
    obtain ⟨lo₂, hi₂, h₂, g₂⟩ : ∃ lo hi : ℝ, lo < hi ∧ ∀ γ, lo < γ → γ < hi →
        decide (x.v < γ) = q := by
      cases q
      · exact ⟨x.v - 1, x.v, by linarith, fun γ _ h₂ => by simp [not_lt.mpr h₂.le]⟩
      · exact ⟨x.v, x.v + 1, by linarith, fun γ h₁ _ => by simp [h₁]⟩
    obtain ⟨z, hz, hu₁, hu₂, hv₁, hv₂⟩ := exists_box hl h₁ h₂
    obtain ⟨hzx, e₁⟩ := g₁ z.u hu₁ hu₂
    have hxz : twoLabel C M x z = a := by
      rw [twoLabel_of_ne (fun e => hzx (congrArg u e).symm), hz, e₁, g₂ z.v hv₁ hv₂, hpq]
    exact ⟨z, hxz, by rw [h.label_conv hC x z, hxz]⟩
  · have hab' := hC.cyc_conv ha hb (h.label_lt hC x y) hab
    rw [← h.label_conv hC] at hab'
    obtain ⟨z, hz₁, hz₂⟩ := h.wit_of_lt hC hxy (hC.conv_lt hb) (hC.conv_lt ha) hab'
    refine ⟨z, ?_, ?_⟩
    · rw [h.label_conv hC z x, hz₂, hC.conv_conv ha]
    · rw [h.label_conv hC y z, hz₁, hC.conv_conv hb]

/-- The representation on the classes of two orders. -/
noncomputable def rep : C.Rep (TwoPoint m) where
  L := twoLabel C M
  lt := h.label_lt hC
  eq_zero_iff x y := by
    refine ⟨fun h0 => ?_, fun hxy => hxy ▸ twoLabel_self x⟩
    by_contra hxy
    rw [twoLabel_of_ne hxy] at h0
    cases hp : decide (x.u < y.u)
    · rw [hp, twoLab, ite_eq_right (by simp),
        hC.conv_eq_zero_iff (h.entry_lt y.cls_lt x.cls_lt _)] at h0
      exact (h.2.1 _ y.cls_lt _ x.cls_lt _).1 h0
    · rw [hp, twoLab, ite_eq_left rfl] at h0
      exact (h.2.1 _ x.cls_lt _ y.cls_lt _).1 h0
  cyc := h.cyc hC
  wit := h.wit hC

end IsTwoOrders

/-! ### A check for the kernel

For a pair of the classes `i` and `j` with the comparison `q` in the second order, the pairs of
atoms of the triangles with a third point are the bits of one number, `twoWit`. The triangles are
cycles and the cycles are witnessed exactly when this number is the number `twoCycs` of the
pairs of diversity atoms with a cycle on the entry. So `checkTwoOrders` compares numbers, which
the kernel computes natively, instead of searching for witnesses. -/

/-- The union of the bits of `f x` for `x` in `l`, by recursion on the list. -/
def orL {α : Type} (l : List α) (f : α → ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.lor (f x) ih) l

/-- `∀ x ∈ l, f x`, by recursion on the list. -/
def allL {α : Type} (l : List α) (f : α → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => f x && ih) l

/-- The two truth values. -/
def bools : List Bool := [false, true]

theorem mem_bools (b : Bool) : b ∈ bools := by cases b <;> simp [bools]

theorem testBit_orL {α : Type} (l : List α) (f : α → ℕ) (n : ℕ) :
    (orL l f).testBit n = true ↔ ∃ x ∈ l, (f x).testBit n = true := by
  induction l with
  | nil => simp [orL]
  | cons x l ih =>
    change ((f x) ||| (orL l f)).testBit n = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp

theorem allL_eq_true {α : Type} (l : List α) (f : α → Bool) :
    allL l f = true ↔ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => simp [allL]
  | cons x l ih =>
    change (f x && allL l f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    simp

theorem testBit_bit (e n : ℕ) : (Nat.shiftLeft 1 e).testBit n = true ↔ e = n := by
  change (1 <<< e).testBit n = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_iff]

theorem testBit_cond (b : Bool) (x n : ℕ) :
    (cond b x 0).testBit n = true ↔ b = true ∧ x.testBit n = true := by
  cases b <;> simp

theorem pair_inj {a b a' b' k : ℕ} (hb : b < k) (hb' : b' < k) (h : a * k + b = a' * k + b') :
    a = a' ∧ b = b' := by
  have h₁ : (a * k + b) % k = b := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have h₂ : (a' * k + b') % k = b' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
  have hbb : b = b' := by rw [← h₁, ← h₂, h]
  subst hbb
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h), rfl⟩

/-- The pairs of atoms of the triangles on a pair of the classes `i` and `j` with the
comparison `q` in the second order, as the bits `a * k + b`. -/
def twoWit (C : CycleCode) (m : ℕ) (M : ℕ → ℕ → Bool → ℕ) (i j : ℕ) (q : Bool) : ℕ :=
  orL (List.range m) fun l => orL bools fun p₁ => orL bools fun q₁ => orL bools fun p₂ =>
    orL bools fun q₂ => cond (Fits true p₁ q₁ && Fits q p₂ q₂)
      (Nat.shiftLeft 1 (twoLab C M i l p₁ p₂ * C.k + twoLab C M l j q₁ q₂)) 0

/-- The pairs of diversity atoms `(a, b)` with the cycle `(a, b, c)`, as the bits `a * k + b`. -/
def twoCycs (C : CycleCode) (c : ℕ) : ℕ :=
  orL (List.range C.k) fun a => orL (List.range C.k) fun b =>
    cond (decide (0 < a) && decide (0 < b) && C.cyc a b c) (Nat.shiftLeft 1 (a * C.k + b)) 0

/-- The atoms of the pairs at a point of the class `i`, as bits. -/
def twoNbrs (C : CycleCode) (m : ℕ) (M : ℕ → ℕ → Bool → ℕ) (i : ℕ) : ℕ :=
  orL (List.range m) fun l => orL bools fun p => orL bools fun q =>
    Nat.shiftLeft 1 (twoLab C M i l p q)

/-- The diversity atoms, as bits. -/
def divAtoms (C : CycleCode) : ℕ :=
  orL (List.range C.k) fun a => cond (decide (0 < a)) (Nat.shiftLeft 1 a) 0

/-- The check of `IsTwoOrders` that the kernel evaluates. -/
def checkTwoOrders (C : CycleCode) (m : ℕ) (M : ℕ → ℕ → Bool → ℕ) : Bool :=
  decide (0 < m) && allL (List.range m) fun i =>
    Nat.beq (twoNbrs C m M i) (divAtoms C) && allL (List.range m) fun j => allL bools fun q =>
      decide (0 < M i j q) && decide (M i j q < C.k) &&
        Nat.beq (twoWit C m M i j q) (twoCycs C (M i j q))

theorem isTwoOrders_of_check (hC : C.Lawful) (h : checkTwoOrders C m M = true) :
    IsTwoOrders C m M := by
  simp only [checkTwoOrders, Bool.and_eq_true, decide_eq_true_eq, allL_eq_true,
    List.mem_range] at h
  obtain ⟨hm, h⟩ := h
  have hent (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) (q : Bool) :
      0 < M i j q ∧ M i j q < C.k := by
    have := ((h i hi).2 j hj q (mem_bools q)).1
    exact this
  have hwit (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) (q : Bool) :
      twoWit C m M i j q = twoCycs C (M i j q) :=
    Nat.eq_of_beq_eq_true ((h i hi).2 j hj q (mem_bools q)).2
  have hlab {i l : ℕ} (hi : i < m) (hl : l < m) (p q : Bool) :
      0 < twoLab C M i l p q ∧ twoLab C M i l p q < C.k := by
    cases p
    · have e := hent l hl i hi (!q)
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, hC.conv_lt e.2⟩
      exact e.1.ne' ((hC.conv_eq_zero_iff e.2).mp h0)
    · exact hent i hi l hl q
  refine ⟨hm, fun i hi j hj q => ⟨(hent i hi j hj q).1.ne', (hent i hi j hj q).2⟩, ?_, ?_, ?_⟩
  · intro i hi j hj l hl q p₁ q₁ p₂ q₂
    by_cases f₁ : Fits true p₁ q₁ = true
    · by_cases f₂ : Fits q p₂ q₂ = true
      · right; right
        have hb : (twoWit C m M i j q).testBit
            (twoLab C M i l p₁ p₂ * C.k + twoLab C M l j q₁ q₂) = true := by
          simp only [twoWit, testBit_orL, testBit_cond, testBit_bit, List.mem_range]
          exact ⟨l, hl, p₁, mem_bools _, q₁, mem_bools _, p₂, mem_bools _, q₂, mem_bools _,
            by simp [f₁, f₂], rfl⟩
        rw [hwit i hi j hj q] at hb
        simp only [twoCycs, testBit_orL, testBit_cond, testBit_bit, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨a, -, b, hb', ⟨⟨-, -⟩, hc⟩, he⟩ := hb
        obtain ⟨rfl, rfl⟩ := pair_inj hb' (hlab hl hj q₁ q₂).2 he
        exact hc
      · right; left; simpa using f₂
    · left; simpa using f₁
  · intro i hi a ha
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    right
    have hb : (divAtoms C).testBit a = true := by
      simp only [divAtoms, testBit_orL, testBit_cond, testBit_bit, List.mem_range]
      exact ⟨a, ha, by simp; omega, rfl⟩
    rw [← Nat.eq_of_beq_eq_true (h i hi).1] at hb
    simp only [twoNbrs, testBit_orL, testBit_bit, List.mem_range] at hb
    obtain ⟨l, hl, p, -, q, -, he⟩ := hb
    exact ⟨l, hl, p, q, he⟩
  · intro i hi j hj q a ha b hb
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    by_cases hb0 : b = 0
    · exact Or.inr (Or.inl hb0)
    by_cases hc : C.cyc a b (M i j q) = false
    · exact Or.inr (Or.inr (Or.inl hc))
    right; right; right
    have hbit : (twoCycs C (M i j q)).testBit (a * C.k + b) = true := by
      simp only [twoCycs, testBit_orL, testBit_cond, testBit_bit, List.mem_range]
      exact ⟨a, ha, b, hb, by simp at hc; simp [hc]; omega, rfl⟩
    rw [← hwit i hi j hj q] at hbit
    simp only [twoWit, testBit_orL, testBit_cond, testBit_bit, List.mem_range,
      Bool.and_eq_true] at hbit
    obtain ⟨l, hl, p₁, -, q₁, -, p₂, -, q₂, -, ⟨f₁, f₂⟩, he⟩ := hbit
    obtain ⟨e₁, e₂⟩ := pair_inj (hlab hl hj q₁ q₂).2 hb he
    exact ⟨l, hl, p₁, q₁, p₂, q₂, f₁, f₂, e₁, e₂⟩

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when there is a matrix that passes
`CycleCode.checkTwoOrders`, given by its rows: the entries `M i j true` and `M i j false` are the
entries `2 * j` and `2 * j + 1` of the row `i`. The rows are packed into one number, whose digits
the kernel reads with native operations. -/
theorem representable_of_twoOrders {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (t : List (List ℕ))
    (h : CycleCode.checkTwoOrders (cycleCode g) t.length
      (fun i j q => CycleCode.digit (CycleCode.pack (2 * t.length) t)
        (i * (2 * t.length) + 2 * j + cond q 0 1)) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  have h := CycleCode.isTwoOrders_of_check (cycleCodeSound g).lawful h
  exact (cycleCodeSound g).representable_iff.mpr
    ⟨TwoPoint t.length, ⟨⟨(0, 0), by simpa [TreeNode.levelClass] using h.1⟩⟩,
      ⟨h.rep (cycleCodeSound g).lawful⟩⟩

end IntegralAtom

end Cslib.RelationAlgebra
