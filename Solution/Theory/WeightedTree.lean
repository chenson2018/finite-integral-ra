/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.CycleCode
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.NeLocus
public import Mathlib.Data.Rat.Encodable
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# A representation on the nodes of a tree with weighted depths

The points of the representation in this file are nodes of a tree with levels in the real
numbers. A node has a path, which is a finitely supported sequence of digits indexed by the
rational numbers, and a level above the support of its path. A node is below another node when
its level is larger and the two paths agree below the smaller level: this is the atom `s`. Two
nodes that are not related in this way first differ at some index `i` below both levels, and the
node `x` is in the relation `r` to the node `y` when `x` is deeper below `i`, where the depth
`level x - i` is multiplied by the weight `2 ^ u` of the digit `u` of `x` at `i`.

So below every branching of the tree the relation `r` merges the two branches into one order, and
the weights make every pair of `r` part of a triangle in which `r` is cyclic, however far apart
the levels of the two nodes are: the third node takes a digit with a large weight. No table of
finitely many digits does this.

Two weighted depths must never be equal. So the level of a node with the path `f` is
`a + (2 * e + 1) * √2`, for a rational number `a` and the number `e` that encodes `f`: the levels
with a given path are dense, two nodes with the same level are equal, and an equality of two
weighted depths at a branching would give `(2 * e + 1) * 2 ^ u = (2 * e' + 1) * 2 ^ u'` for
the two paths, which are different.

The triangles of this labelling are cycles of the algebra $32_{83}$ of the catalog,
`WeightedTree.code`, and every cycle has its witnesses. The main results are `WeightedTree.rep`
and `IntegralAtom.representable_of_weightedTree`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace WeightedTree

/-- The coefficient of `√2` in the levels of the points with path `f`. -/
def pathCode (f : ℚ →₀ ℕ) : ℕ := 2 * Encodable.encode f + 1

theorem pathCode_injective : Function.Injective pathCode := by
  intro f g h
  have : Encodable.encode f = Encodable.encode g := by unfold pathCode at h; omega
  exact Encodable.encode_injective this

theorem sqrt2_indep {p q : ℚ} {m n : ℕ} (h : (p : ℝ) + m * √2 = q + n * √2) : m = n ∧ p = q := by
  by_cases hmn : m = n
  · subst hmn
    refine ⟨rfl, ?_⟩
    have : (p : ℝ) = q := by linarith
    exact_mod_cast this
  · exfalso
    have hne : (m : ℝ) - n ≠ 0 := by
      intro h0
      exact hmn (by exact_mod_cast sub_eq_zero.mp h0)
    have h2 : √2 = ((q - p) / ((m : ℚ) - n) : ℚ) := by
      push_cast
      rw [eq_div_iff hne]
      linarith
    exact irrational_sqrt_two.ne_rat _ h2

theorem odd_mul_two_pow {m n p q : ℕ} (h : (2 * m + 1) * 2 ^ p = (2 * n + 1) * 2 ^ q) :
    p = q ∧ m = n := by
  induction p generalizing q with
  | zero =>
    cases q with
    | zero =>
      simp only [pow_zero, mul_one] at h
      exact ⟨rfl, by omega⟩
    | succ q =>
      exfalso
      have : 2 * m + 1 = 2 * ((2 * n + 1) * 2 ^ q) := by
        rw [pow_succ] at h
        simp only [pow_zero, mul_one] at h
        rw [h]
        ring
      omega
  | succ p ih =>
    cases q with
    | zero =>
      exfalso
      have : 2 * n + 1 = 2 * ((2 * m + 1) * 2 ^ p) := by
        rw [pow_succ] at h
        simp only [pow_zero, mul_one] at h
        rw [← h]
        ring
      omega
    | succ q =>
      have h' : (2 * m + 1) * 2 ^ p = (2 * n + 1) * 2 ^ q := by
        rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at h
        exact Nat.eq_of_mul_eq_mul_right (by norm_num) h
      have := ih h'
      exact ⟨by omega, this.2⟩

/-- A point: a path and the rational part of its level. -/
structure Node where
  f : ℚ →₀ ℕ
  a : ℚ
  supp : ∀ i, f i ≠ 0 → (i : ℝ) < a + pathCode f * √2

namespace Node

/-- The level of a point. -/
noncomputable def l (x : Node) : ℝ := x.a + pathCode x.f * √2

theorem eq_of_l_eq {x y : Node} (h : x.l = y.l) : x = y := by
  obtain ⟨hc, ha⟩ := sqrt2_indep h
  have hf := pathCode_injective hc
  cases x
  cases y
  simp_all

theorem lt_l {x : Node} {i : ℚ} (h : x.f i ≠ 0) : (i : ℝ) < x.l := x.supp i h

end Node

/-- `x` is below `y`. -/
def Below (x y : Node) : Prop := y.l < x.l ∧ ∀ i : ℚ, (i : ℝ) < y.l → x.f i = y.f i

/-- `i` is the least index below both levels at which the paths differ. -/
def Split (x y : Node) (i : ℚ) : Prop :=
  (i : ℝ) < x.l ∧ (i : ℝ) < y.l ∧ (∀ j < i, x.f j = y.f j) ∧ x.f i ≠ y.f i

theorem Split.symm {x y : Node} {i : ℚ} (h : Split x y i) : Split y x i :=
  ⟨h.2.1, h.1, fun j hj => (h.2.2.1 j hj).symm, h.2.2.2.symm⟩

theorem Split.unique {x y : Node} {i j : ℚ} (hi : Split x y i) (hj : Split x y j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hj.2.2.1 i h) hi.2.2.2
  · exact h
  · exact absurd (hi.2.2.1 j h) hj.2.2.2

variable (ω : ℕ → ℕ)

/-- The weighted depth of `x` below the index `i`. -/
noncomputable def eff (x : Node) (i : ℚ) : ℝ := (x.l - i) * 2 ^ ω (x.f i)

theorem eff_ne {x y : Node} {i : ℚ} (h : Split x y i) : eff ω x i ≠ eff ω y i := by
  intro he
  have key : (((x.a - i) * 2 ^ ω (x.f i) : ℚ) : ℝ) + ((pathCode x.f * 2 ^ ω (x.f i) : ℕ) : ℝ) * √2
      = (((y.a - i) * 2 ^ ω (y.f i) : ℚ) : ℝ) + ((pathCode y.f * 2 ^ ω (y.f i) : ℕ) : ℝ) * √2 := by
    unfold eff Node.l at he
    push_cast
    linarith
  obtain ⟨hc, -⟩ := sqrt2_indep key
  obtain ⟨-, hm⟩ := odd_mul_two_pow hc
  have hf : x.f = y.f := Encodable.encode_injective hm
  exact h.2.2.2 (by rw [hf])

/-- `x r y`: the points are unrelated and `x` is the deeper one (weighted). -/
def Arrow (x y : Node) : Prop := ∃ i, Split x y i ∧ eff ω y i < eff ω x i

theorem exists_split {x y : Node} (h : ∃ i : ℚ, (i : ℝ) < x.l ∧ (i : ℝ) < y.l ∧ x.f i ≠ y.f i) :
    ∃ i, Split x y i := by
  classical
  let D := (x.f.neLocus y.f).filter fun i : ℚ => (i : ℝ) < x.l ∧ (i : ℝ) < y.l
  have hD : D.Nonempty := by
    obtain ⟨i, h1, h2, h3⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finsupp.mem_neLocus.mpr h3, h1, h2⟩⟩
  have hm := Finset.min'_mem D hD
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hm
  refine ⟨D.min' hD, h2, h3, fun j hj => ?_, Finsupp.mem_neLocus.mp h1⟩
  by_contra hne
  have hjR : (j : ℝ) < ((D.min' hD : ℚ) : ℝ) := by exact_mod_cast hj
  have : j ∈ D := Finset.mem_filter.mpr ⟨Finsupp.mem_neLocus.mpr hne, hjR.trans h2, hjR.trans h3⟩
  exact absurd (Finset.min'_le D j this) (not_le.mpr hj)

theorem trichotomy {x y : Node} (hxy : x ≠ y) :
    Below x y ∨ Below y x ∨ Arrow ω x y ∨ Arrow ω y x := by
  by_cases h : ∃ i : ℚ, (i : ℝ) < x.l ∧ (i : ℝ) < y.l ∧ x.f i ≠ y.f i
  · obtain ⟨i, hi⟩ := exists_split h
    rcases lt_or_gt_of_ne (eff_ne ω hi) with h1 | h1
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi.symm, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, h1⟩))
  · push Not at h
    rcases lt_trichotomy x.l y.l with h1 | h1 | h1
    · exact Or.inr (Or.inl ⟨h1, fun i hi => (h i hi (hi.trans h1)).symm⟩)
    · exact absurd (Node.eq_of_l_eq h1) hxy
    · exact Or.inl ⟨h1, fun i hi => h i (hi.trans h1) hi⟩

theorem Below.ne {x y : Node} (h : Below x y) : x ≠ y := by
  rintro rfl
  exact lt_irrefl _ h.1

theorem Below.asymm {x y : Node} (h : Below x y) : ¬ Below y x := fun h' => lt_asymm h.1 h'.1

theorem Arrow.ne {x y : Node} (h : Arrow ω x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i, hi, -⟩ := h
  exact hi.2.2.2 rfl

theorem Arrow.asymm {x y : Node} (h : Arrow ω x y) : ¬ Arrow ω y x := by
  rintro ⟨j, hj, h2⟩
  obtain ⟨i, hi, h1⟩ := h
  obtain rfl := hi.unique hj.symm
  exact lt_asymm h1 h2

theorem Below.not_arrow {x y : Node} (h : Below x y) : ¬ Arrow ω x y := by
  rintro ⟨i, hi, -⟩
  exact hi.2.2.2 (h.2 i hi.2.1)

theorem Below.not_arrow' {x y : Node} (h : Below x y) : ¬ Arrow ω y x := by
  rintro ⟨i, hi, -⟩
  exact hi.2.2.2 (h.2 i hi.1).symm

/-! ### The three structural lemmas -/

theorem Below.trans {x z y : Node} (h1 : Below x z) (h2 : Below z y) : Below x y :=
  ⟨h2.1.trans h1.1, fun i hi => (h1.2 i (hi.trans h2.1)).trans (h2.2 i hi)⟩

theorem Below.comparable {z x y : Node} (h1 : Below z x) (h2 : Below z y) :
    x = y ∨ Below x y ∨ Below y x := by
  rcases lt_trichotomy x.l y.l with h | h | h
  · exact Or.inr (Or.inr ⟨h, fun i hi => (h2.2 i (hi.trans h)).symm.trans (h1.2 i hi)⟩)
  · exact Or.inl (Node.eq_of_l_eq h)
  · exact Or.inr (Or.inl ⟨h, fun i hi => (h1.2 i (hi.trans h)).symm.trans (h2.2 i hi)⟩)

theorem Below.arrow {x z y : Node} (h1 : Below x z) (h2 : Arrow ω z y) : Arrow ω x y := by
  obtain ⟨i, hi, he⟩ := h2
  have hxi : x.f i = z.f i := h1.2 i hi.1
  refine ⟨i, ⟨hi.1.trans h1.1, hi.2.1, fun j hj => ?_, by rw [hxi]; exact hi.2.2.2⟩, he.trans ?_⟩
  · have : (j : ℝ) < z.l := lt_trans (by exact_mod_cast hj) hi.1
    exact (h1.2 j this).trans (hi.2.2.1 j hj)
  · unfold eff
    rw [hxi]
    have : (0 : ℝ) < 2 ^ ω (z.f i) := by positivity
    nlinarith [h1.1]

/-! ### The labelling -/

open Classical in
/-- The atom of a pair of points. -/
noncomputable def label (x y : Node) : ℕ :=
  if x = y then 0 else if Arrow ω x y then 1 else if Arrow ω y x then 2
  else if Below x y then 3 else 4

theorem label_lt (x y : Node) : label ω x y < 5 := by
  unfold label
  split_ifs <;> omega

theorem label_eq_zero {x y : Node} : label ω x y = 0 ↔ x = y := by
  unfold label
  split_ifs <;> simp_all

theorem label_eq_one {x y : Node} : label ω x y = 1 ↔ Arrow ω x y := by
  unfold label
  split_ifs with h1 h2 h3 h4
  · subst h1
    simpa using fun h => Arrow.ne ω h rfl
  all_goals simp_all

theorem label_eq_two {x y : Node} : label ω x y = 2 ↔ Arrow ω y x := by
  unfold label
  split_ifs with h1 h2 h3 h4
  · subst h1
    simpa using fun h => Arrow.ne ω h rfl
  · simpa using h2.asymm
  all_goals simp_all

theorem label_eq_three {x y : Node} : label ω x y = 3 ↔ Below x y := by
  unfold label
  split_ifs with h1 h2 h3 h4
  · subst h1
    simpa using fun h => Below.ne h rfl
  · simpa using fun h => Below.not_arrow ω h h2
  · simpa using fun h => Below.not_arrow' ω h h3
  all_goals simp_all

theorem label_eq_four {x y : Node} : label ω x y = 4 ↔ Below y x := by
  unfold label
  split_ifs with h1 h2 h3 h4
  · subst h1
    simpa using fun h => Below.ne h rfl
  · simpa using fun h => Below.not_arrow' ω h h2
  · simpa using fun h => Below.not_arrow ω h h3
  · simpa using h4.asymm
  · have := trichotomy ω h1
    simp_all

/-- The converse on atom codes. -/
def cv (a : ℕ) : ℕ := [0, 2, 1, 4, 3].getD a 0

theorem label_conv (x y : Node) : label ω y x = cv (label ω x y) := by
  have h := label_lt ω x y
  have h0 := label_eq_zero ω (x := x) (y := y)
  have h1 := label_eq_one ω (x := x) (y := y)
  have h2 := label_eq_two ω (x := x) (y := y)
  have h3 := label_eq_three ω (x := x) (y := y)
  have h4 := label_eq_four ω (x := x) (y := y)
  generalize label ω x y = c at *
  interval_cases c
  · rw [h0.mp rfl]
    exact (label_eq_zero ω).mpr rfl
  · exact (label_eq_two ω).mpr (h1.mp rfl)
  · exact (label_eq_one ω).mpr (h2.mp rfl)
  · exact (label_eq_four ω).mpr (h3.mp rfl)
  · exact (label_eq_three ω).mpr (h4.mp rfl)

/-- The cycles of the model, as a coded atom structure: this is the algebra $32_{83}$ of the
catalog. -/
def code : CycleCode := ⟨5, cv, 22332982735165336346680368478290186305⟩
/-! ### Consistency -/

theorem label_below_trans (p q r : Node) :
    label ω p q = 3 → label ω q r = 3 → label ω p r = 3 := fun h1 h2 =>
  (label_eq_three ω).mpr (((label_eq_three ω).mp h1).trans ((label_eq_three ω).mp h2))

theorem label_below_comparable (p q r : Node) :
    label ω q p = 3 → label ω q r = 3 → label ω p r = 0 ∨ label ω p r = 3 ∨ label ω p r = 4 :=
  fun h1 h2 => by
    rcases ((label_eq_three ω).mp h1).comparable ((label_eq_three ω).mp h2) with h | h | h
    · exact Or.inl ((label_eq_zero ω).mpr h)
    · exact Or.inr (Or.inl ((label_eq_three ω).mpr h))
    · exact Or.inr (Or.inr ((label_eq_four ω).mpr h))

theorem label_below_arrow (p q r : Node) :
    label ω p q = 3 → label ω q r = 1 → label ω p r = 1 := fun h1 h2 =>
  (label_eq_one ω).mpr (((label_eq_three ω).mp h1).arrow ω ((label_eq_one ω).mp h2))

private theorem imp1 {p q : Prop} (h : p → q) : ¬ p ∨ q := by tauto
private theorem imp2 {p q r : Prop} (h : p → q → r) : ¬ p ∨ ¬ q ∨ r := by tauto

/-- The instances of the structural lemmas at a triangle with the labels `a`, `b` and `c`. -/
def Hyp (a b c : ℕ) : Prop :=
  (a ≠ 0 ∨ c = b) ∧ (b ≠ 0 ∨ c = a) ∧ (c ≠ 0 ∨ b = cv a) ∧
  (a ≠ 3 ∨ b ≠ 3 ∨ c = 3) ∧ (c ≠ 3 ∨ cv b ≠ 3 ∨ a = 3) ∧ (cv a ≠ 3 ∨ c ≠ 3 ∨ b = 3) ∧
  (b ≠ 3 ∨ cv c ≠ 3 ∨ cv a = 3) ∧ (cv c ≠ 3 ∨ a ≠ 3 ∨ cv b = 3) ∧
  (cv b ≠ 3 ∨ cv a ≠ 3 ∨ cv c = 3) ∧
  (cv a ≠ 3 ∨ b ≠ 3 ∨ c = 0 ∨ c = 3 ∨ c = 4) ∧ (cv c ≠ 3 ∨ cv b ≠ 3 ∨ a = 0 ∨ a = 3 ∨ a = 4) ∧
  (a ≠ 3 ∨ c ≠ 3 ∨ b = 0 ∨ b = 3 ∨ b = 4) ∧
  (a ≠ 3 ∨ b ≠ 1 ∨ c = 1) ∧ (c ≠ 3 ∨ cv b ≠ 1 ∨ a = 1) ∧ (cv a ≠ 3 ∨ c ≠ 1 ∨ b = 1) ∧
  (b ≠ 3 ∨ cv c ≠ 1 ∨ cv a = 1) ∧ (cv c ≠ 3 ∨ a ≠ 1 ∨ cv b = 1) ∧
  (cv b ≠ 3 ∨ cv a ≠ 1 ∨ cv c = 1)

instance (a b c : ℕ) : Decidable (Hyp a b c) := by
  unfold Hyp
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

theorem tri_fin : ∀ a < 5, ∀ b < 5, ∀ c < 5, ¬ Hyp a b c ∨ code.cyc a b c = true := by
  decide +kernel

/-- Every triangle of the model is a cycle, for any weights. -/
theorem label_tri (x y z : Node) :
    code.cyc (label ω x z) (label ω z y) (label ω x y) = true := by
  have i1 := label_below_trans ω x z y
  have i2 := label_below_trans ω x y z
  have i3 := label_below_trans ω z x y
  have i4 := label_below_trans ω z y x
  have i5 := label_below_trans ω y x z
  have i6 := label_below_trans ω y z x
  have j1 := label_below_comparable ω x z y
  have j2 := label_below_comparable ω x y z
  have j3 := label_below_comparable ω z x y
  have k1 := label_below_arrow ω x z y
  have k2 := label_below_arrow ω x y z
  have k3 := label_below_arrow ω z x y
  have k4 := label_below_arrow ω z y x
  have k5 := label_below_arrow ω y x z
  have k6 := label_below_arrow ω y z x
  simp only [label_conv ω x z, label_conv ω z y,
    label_conv ω x y] at i1 i2 i3 i4 i5 i6 j1 j2 j3 k1 k2 k3 k4 k5 k6
  refine (tri_fin _ (label_lt ω x z) _ (label_lt ω z y) _ (label_lt ω x y)).resolve_left
    (not_not.mpr ⟨imp1 ?_, imp1 ?_, imp1 ?_, imp2 i1, imp2 i2, imp2 i3, imp2 i4, imp2 i5, imp2 i6,
      imp2 j1, imp2 j2, imp2 j3, imp2 k1, imp2 k2, imp2 k3, imp2 k4, imp2 k5, imp2 k6⟩)
  · intro h
    rw [(label_eq_zero ω).mp h]
  · intro h
    rw [(label_eq_zero ω).mp h]
  · intro h
    rw [(label_eq_zero ω).mp h]
    exact label_conv ω y z

/-! ### Density, and the four constructions of witnesses -/

theorem exists_level {S : Finset ℚ} {lo hi : ℝ} (hlt : lo < hi) (hS : ∀ i ∈ S, (i : ℝ) < hi) :
    ∃ t, lo ≤ t ∧ t < hi ∧ ∀ i ∈ S, (i : ℝ) < t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨lo, le_rfl, hlt, by simp⟩
  | insert a S ha ih =>
    obtain ⟨t, h1, h2, h3⟩ := ih fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have haa := hS a (Finset.mem_insert_self a S)
    refine ⟨max t ((a + hi) / 2), le_max_of_le_left h1, max_lt h2 (by linarith), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left (h3 i hi)

/-- Every path has points at levels in any interval above its support. -/
theorem exists_node (h : ℚ →₀ ℕ) {lo hi : ℝ} (hlt : lo < hi)
    (hs : ∀ i, h i ≠ 0 → (i : ℝ) < hi) : ∃ z : Node, z.f = h ∧ lo < z.l ∧ z.l < hi := by
  obtain ⟨t, h1, h2, h3⟩ := exists_level (S := h.support) hlt
    fun i hi => hs i (Finsupp.mem_support_iff.mp hi)
  obtain ⟨a, ha1, ha2⟩ :=
    exists_rat_btwn (show t - pathCode h * √2 < hi - pathCode h * √2 by linarith)
  refine ⟨⟨h, a, fun i hi => ?_⟩, rfl, ?_, ?_⟩
  · have := h3 i (Finsupp.mem_support_iff.mpr hi)
    linarith
  · change lo < (a : ℝ) + pathCode h * √2
    linarith
  · change (a : ℝ) + pathCode h * √2 < hi
    linarith

theorem exists_upper (S : Finset ℚ) (lo : ℝ) : ∃ t, lo < t ∧ ∀ i ∈ S, (i : ℝ) < t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨lo + 1, by linarith, by simp⟩
  | insert a S ha ih =>
    obtain ⟨t, h1, h2⟩ := ih
    refine ⟨max t (a + 1), lt_max_of_lt_left h1, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left (h2 i hi)

theorem exists_node_gt (h : ℚ →₀ ℕ) (lo : ℝ) : ∃ z : Node, z.f = h ∧ lo < z.l := by
  obtain ⟨t, h1, h2⟩ := exists_upper h.support lo
  obtain ⟨z, hz, hz1, -⟩ := exists_node h h1 fun i hi => h2 i (Finsupp.mem_support_iff.mpr hi)
  exact ⟨z, hz, hz1⟩

/-- A point with the path of `x` at a deeper level is below `x`. -/
theorem below_of_eq {x z : Node} (hf : z.f = x.f) (h : x.l < z.l) : Below z x :=
  ⟨h, fun i _ => by rw [hf]⟩

open Classical in
/-- A point whose path is the path of `x` cut at `hi`, at a level below `hi`. -/
theorem below_of_filter {x z : Node} {hi : ℝ}
    (hf : z.f = x.f.filter fun i : ℚ => (i : ℝ) < hi) (h1 : z.l < hi) (h2 : hi ≤ x.l) :
    Below x z :=
  ⟨h1.trans_le h2, fun i hi' => by
    have : (i : ℝ) < hi := hi'.trans h1
    simp [hf, this]⟩

open Classical in
theorem exists_anc (x : Node) {lo hi : ℝ} (hlt : lo < hi) (h2 : hi ≤ x.l) :
    ∃ z : Node, (z.f = x.f.filter fun i : ℚ => (i : ℝ) < hi) ∧ lo < z.l ∧ z.l < hi ∧
      Below x z := by
  obtain ⟨z, hz, hz1, hz2⟩ := exists_node (x.f.filter fun i : ℚ => (i : ℝ) < hi) hlt
    (fun i hi' => by
      by_contra hn
      exact hi' (by simp [hn]))
  exact ⟨z, hz, hz1, hz2, below_of_filter hz hz2 h2⟩

/-- An index below two points and their supports. -/
theorem exists_low (x y : Node) :
    ∃ i : ℚ, (i : ℝ) < x.l ∧ (i : ℝ) < y.l ∧ (∀ j ≤ i, x.f j = 0) ∧ ∀ j ≤ i, y.f j = 0 := by
  classical
  obtain ⟨q, hq⟩ := exists_rat_lt (min x.l y.l)
  let S := insert q (x.f.support ∪ y.f.support)
  have hS : S.Nonempty := ⟨q, Finset.mem_insert_self _ _⟩
  have key : ∀ j ≤ S.min' hS - 1, ∀ k ∈ S, j < k := fun j hj k hk => by
    have := Finset.min'_le S k hk
    linarith
  have hlt : ((S.min' hS - 1 : ℚ) : ℝ) < min x.l y.l := by
    have h1 := key _ le_rfl q (Finset.mem_insert_self _ _)
    have h2 : ((S.min' hS - 1 : ℚ) : ℝ) < (q : ℝ) := by exact_mod_cast h1
    exact h2.trans hq
  refine ⟨S.min' hS - 1, hlt.trans_le (min_le_left _ _), hlt.trans_le (min_le_right _ _),
    fun j hj => ?_, fun j hj => ?_⟩
  · by_contra hne
    exact lt_irrefl j (key j hj j (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hne))))
  · by_contra hne
    exact lt_irrefl j (key j hj j (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hne))))

/-- A point that leaves the root path at an index below `x` is unrelated to `x`. -/
theorem low_split {x z : Node} {i : ℚ} (hz : z.f = Finsupp.single i 1) (hi : (i : ℝ) < x.l)
    (hx : ∀ j ≤ i, x.f j = 0) : Split z x i ∧ z.f i = 1 ∧ x.f i = 0 := by
  have hzi : z.f i = 1 := by rw [hz]; simp
  refine ⟨⟨z.lt_l (by rw [hzi]; exact one_ne_zero), hi, fun j hj => ?_, ?_⟩, hzi, hx i le_rfl⟩
  · rw [hx j hj.le, hz]
    simp [ne_of_gt hj]
  · rw [hzi, hx i le_rfl]
    exact one_ne_zero

/-- A point with a prescribed weighted depth that leaves the root path: for any window `e1 < e2`
of positive reals there is a point `z` unrelated to `x` and `y`, splitting from both at an index
`i` where they have digit `0`, with `e1 < eff z i < e2`. -/
theorem exists_low_node (x y : Node) :
    ∃ i : ℚ, (i : ℝ) < x.l ∧ (i : ℝ) < y.l ∧ x.f i = 0 ∧ y.f i = 0 ∧
      ∀ e1 e2 : ℝ, 0 ≤ e1 → e1 < e2 →
        ∃ z : Node, Split z x i ∧ Split z y i ∧ e1 < eff ω z i ∧ eff ω z i < e2 := by
  obtain ⟨i, h1, h2, h3, h4⟩ := exists_low x y
  refine ⟨i, h1, h2, h3 i le_rfl, h4 i le_rfl, fun e1 e2 he1 he => ?_⟩
  have hW : (0 : ℝ) < 2 ^ ω 1 := by positivity
  obtain ⟨z, hz, hz1, hz2⟩ := exists_node (Finsupp.single i 1)
    (show (i : ℝ) + e1 / 2 ^ ω 1 < i + e2 / 2 ^ ω 1 by
      have := div_lt_div_of_pos_right he hW
      linarith)
    (fun j hj => by
      have : j = i := by
        by_contra hne
        exact hj (by simp [Ne.symm hne])
      rw [this]
      have : 0 < e2 / 2 ^ ω 1 := div_pos (lt_of_le_of_lt he1 he) hW
      linarith)
  obtain ⟨s1, hzi, -⟩ := low_split hz h1 h3
  obtain ⟨s2, -, -⟩ := low_split hz h2 h4
  refine ⟨z, s1, s2, ?_, ?_⟩
  · unfold eff
    rw [hzi]
    have := (div_lt_iff₀ hW).mp (show e1 / 2 ^ ω 1 < z.l - i by linarith)
    linarith
  · unfold eff
    rw [hzi]
    have := (lt_div_iff₀ hW).mp (show z.l - i < e2 / 2 ^ ω 1 by linarith)
    linarith

/-! ### Points related to a given point -/

theorem wit_id_below (x : Node) : ∃ z, Below x z := by
  obtain ⟨z, -, -, -, h⟩ := exists_anc x (show x.l - 1 < x.l by linarith) le_rfl
  exact ⟨z, h⟩

theorem wit_id_above (x : Node) : ∃ z, Below z x := by
  obtain ⟨z, hz, h⟩ := exists_node_gt x.f x.l
  exact ⟨z, below_of_eq hz h⟩

theorem wit_id_arrow (hω : ω 0 = 0) (x : Node) : ∃ z, Arrow ω x z := by
  obtain ⟨i, h1, -, h3, -, h⟩ := exists_low_node ω x x
  obtain ⟨z, s, -, -, hz⟩ := h 0 (x.l - i) le_rfl (by linarith)
  refine ⟨z, i, s.symm, ?_⟩
  have : eff ω x i = x.l - i := by unfold eff; rw [h3, hω]; simp
  rw [this]
  exact hz

theorem wit_id_arrow' (hω : ω 0 = 0) (x : Node) : ∃ z, Arrow ω z x := by
  obtain ⟨i, h1, -, h3, -, h⟩ := exists_low_node ω x x
  obtain ⟨z, s, -, hz, -⟩ := h (x.l - i) (x.l - i + 1) (by linarith) (by linarith)
  refine ⟨z, i, s, ?_⟩
  have : eff ω x i = x.l - i := by unfold eff; rw [h3, hω]; simp
  rw [this]
  exact hz

/-! ### More constructions -/

theorem Split.transfer {x y z : Node} {i : ℚ} (h : Split x y i) (hz : ∀ k ≤ i, z.f k = x.f k)
    (hl : (i : ℝ) < z.l) : Split z y i :=
  ⟨hl, h.2.1, fun j hj => (hz j hj.le).trans (h.2.2.1 j hj), by rw [hz i le_rfl]; exact h.2.2.2⟩

theorem eff_zero (hω : ω 0 = 0) {x : Node} {i : ℚ} (h : x.f i = 0) : eff ω x i = x.l - i := by
  unfold eff
  rw [h, hω]
  simp

theorem eff_pos {x : Node} {i : ℚ} (h : (i : ℝ) < x.l) : 0 < eff ω x i :=
  mul_pos (by linarith) (by positivity)

open Classical in
/-- The path that follows `x` below `j` and has digit `v` at `j`. -/
noncomputable def brPath (x : Node) (j : ℚ) (v : ℕ) : ℚ →₀ ℕ :=
  (x.f.filter fun k => k < j) + Finsupp.single j v

theorem brPath_lt {x : Node} {j k : ℚ} {v : ℕ} (h : k < j) : brPath x j v k = x.f k := by
  simp [brPath, h, ne_of_gt h]

theorem brPath_self {x : Node} {j : ℚ} {v : ℕ} : brPath x j v j = v := by
  simp [brPath]

theorem brPath_gt {x : Node} {j k : ℚ} {v : ℕ} (h : j < k) : brPath x j v k = 0 := by
  simp [brPath, not_lt.mpr h.le, ne_of_lt h]

/-- A point that leaves the path of `x` at an index `j` where `x` has digit `0`. -/
theorem exists_br (x : Node) {j : ℚ} {v : ℕ} (hv : v ≠ 0) (hj : (j : ℝ) < x.l) (hxj : x.f j = 0)
    {lo hi : ℝ} (hlo : (j : ℝ) ≤ lo) (hlt : lo < hi) :
    ∃ z : Node, lo < z.l ∧ z.l < hi ∧ Split z x j ∧ z.f j = v ∧ ∀ k < j, z.f k = x.f k := by
  obtain ⟨z, hz, h1, h2⟩ := exists_node (brPath x j v) hlt (fun k hk => by
    have hkj : k ≤ j := by
      by_contra hn
      exact hk (brPath_gt (not_le.mp hn))
    have : (k : ℝ) ≤ j := by exact_mod_cast hkj
    linarith)
  have hzj : z.f j = v := by rw [hz, brPath_self]
  have hlt' : ∀ k < j, z.f k = x.f k := fun k hk => by rw [hz, brPath_lt hk]
  exact ⟨z, h1, h2, ⟨by linarith, hj, hlt', by rw [hzj, hxj]; exact hv⟩, hzj, hlt'⟩

/-- An index of the path of `x` above its support, in a given interval below the level. -/
theorem exists_free (x : Node) {lo : ℝ} (h : lo < x.l) :
    ∃ j : ℚ, lo < j ∧ (j : ℝ) < x.l ∧ x.f j = 0 := by
  obtain ⟨t, h1, h2, h3⟩ := exists_level (S := x.f.support) h
    (fun i hi => x.lt_l (Finsupp.mem_support_iff.mp hi))
  obtain ⟨j, hj1, hj2⟩ := exists_rat_btwn h2
  refine ⟨j, by linarith, hj2, ?_⟩
  by_contra hne
  have := h3 j (Finsupp.mem_support_iff.mpr hne)
  linarith

/-! ### Witnesses for a pair of equal points -/

theorem id_ssc {x y : Node} (h : x = y) : ∃ z, Below x z ∧ Below y z := by
  subst h
  obtain ⟨z, hz⟩ := wit_id_below x
  exact ⟨z, hz, hz⟩

theorem id_scs {x y : Node} (h : x = y) : ∃ z, Below z x ∧ Below z y := by
  subst h
  obtain ⟨z, hz⟩ := wit_id_above x
  exact ⟨z, hz, hz⟩

theorem id_rrc (hω : ω 0 = 0) {x y : Node} (h : x = y) : ∃ z, Arrow ω x z ∧ Arrow ω y z := by
  subst h
  obtain ⟨z, hz⟩ := wit_id_arrow ω hω x
  exact ⟨z, hz, hz⟩

theorem id_rcr (hω : ω 0 = 0) {x y : Node} (h : x = y) : ∃ z, Arrow ω z x ∧ Arrow ω z y := by
  subst h
  obtain ⟨z, hz⟩ := wit_id_arrow' ω hω x
  exact ⟨z, hz, hz⟩

/-! ### Witnesses for a pair labelled `s` -/

theorem s_ss {x y : Node} (h : Below x y) : ∃ z, Below x z ∧ Below z y := by
  obtain ⟨z, -, h1, h2, hz⟩ := exists_anc x h.1 le_rfl
  exact ⟨z, hz, h1, fun i hi => ((hz.2 i (hi.trans h1)).symm).trans (h.2 i hi)⟩

theorem s_ssc {x y : Node} (h : Below x y) : ∃ z, Below x z ∧ Below y z := by
  obtain ⟨z, hz⟩ := wit_id_below y
  exact ⟨z, h.trans hz, hz⟩

theorem s_scs {x y : Node} (h : Below x y) : ∃ z, Below z x ∧ Below z y := by
  obtain ⟨z, hz⟩ := wit_id_above x
  exact ⟨z, hz, hz.trans h⟩

theorem s_rr (hω : ω 0 = 0) {x y : Node} (h : Below x y) : ∃ z, Arrow ω x z ∧ Arrow ω z y := by
  obtain ⟨i, h1, h2, h3, h4, hl⟩ := exists_low_node ω x y
  obtain ⟨z, s1, s2, e1, e2⟩ := hl (y.l - i) (x.l - i) (by linarith) (by linarith [h.1])
  refine ⟨z, ⟨i, s1.symm, ?_⟩, ⟨i, s2, ?_⟩⟩
  · rw [eff_zero ω hω h3]
    exact e2
  · rw [eff_zero ω hω h4]
    exact e1

theorem s_rrc (hω : ω 0 = 0) {x y : Node} (h : Below x y) : ∃ z, Arrow ω x z ∧ Arrow ω y z := by
  obtain ⟨i, h1, h2, h3, h4, hl⟩ := exists_low_node ω x y
  obtain ⟨z, s1, s2, e1, e2⟩ := hl 0 (y.l - i) le_rfl (by linarith)
  refine ⟨z, ⟨i, s1.symm, ?_⟩, ⟨i, s2.symm, ?_⟩⟩
  · rw [eff_zero ω hω h3]
    linarith [h.1]
  · rw [eff_zero ω hω h4]
    exact e2

theorem s_rcr (hω : ω 0 = 0) {x y : Node} (h : Below x y) : ∃ z, Arrow ω z x ∧ Arrow ω z y := by
  obtain ⟨i, h1, h2, h3, h4, hl⟩ := exists_low_node ω x y
  obtain ⟨z, s1, s2, e1, e2⟩ := hl (x.l - i) (x.l - i + 1) (by linarith) (by linarith)
  refine ⟨z, ⟨i, s1, ?_⟩, ⟨i, s2, ?_⟩⟩
  · rw [eff_zero ω hω h3]
    exact e1
  · rw [eff_zero ω hω h4]
    linarith [h.1]

theorem s_rs (hω : ω 0 = 0) {x y : Node} (h : Below x y) : ∃ z, Arrow ω x z ∧ Below z y := by
  obtain ⟨j, hj1, hj2, hj3⟩ := exists_free x h.1
  have hW : (0 : ℝ) < 2 ^ ω 1 := by positivity
  have hpos : 0 < (x.l - j) / 2 ^ ω 1 := div_pos (by linarith) hW
  obtain ⟨z, h1, h2, s, hzj, hk⟩ := exists_br x (v := 1) one_ne_zero hj2 hj3 (lo := j)
    (hi := j + (x.l - j) / 2 ^ ω 1) le_rfl (by linarith)
  refine ⟨z, ⟨j, s.symm, ?_⟩, ⟨by linarith, fun k hk' => ?_⟩⟩
  · rw [eff_zero ω hω hj3]
    have hz : eff ω z j = (z.l - j) * 2 ^ ω 1 := by unfold eff; rw [hzj]
    rw [hz]
    exact (lt_div_iff₀ hW).mp (by linarith)
  · have : k < j := by exact_mod_cast (hk'.trans hj1)
    rw [hk k this]
    exact h.2 k hk'

theorem s_rcs (hω : ω 0 = 0) {x y : Node} (h : Below x y) : ∃ z, Arrow ω z x ∧ Below z y := by
  obtain ⟨j, hj1, hj2, hj3⟩ := exists_free x h.1
  have hW : (0 : ℝ) < 2 ^ ω 1 := by positivity
  have hpos : 0 < (x.l - j) / 2 ^ ω 1 := div_pos (by linarith) hW
  obtain ⟨z, h1, h2, s, hzj, hk⟩ := exists_br x (v := 1) one_ne_zero hj2 hj3
    (lo := j + (x.l - j) / 2 ^ ω 1) (hi := j + (x.l - j) / 2 ^ ω 1 + 1) (by linarith)
    (by linarith)
  refine ⟨z, ⟨j, s, ?_⟩, ⟨by linarith, fun k hk' => ?_⟩⟩
  · rw [eff_zero ω hω hj3]
    have hz : eff ω z j = (z.l - j) * 2 ^ ω 1 := by unfold eff; rw [hzj]
    rw [hz]
    exact (div_lt_iff₀ hW).mp (by linarith)
  · have : k < j := by exact_mod_cast (hk'.trans hj1)
    rw [hk k this]
    exact h.2 k hk'

/-! ### Witnesses for a pair labelled `r` -/

theorem r_sr {x y : Node} (h : Arrow ω x y) : ∃ z, Below x z ∧ Arrow ω z y := by
  obtain ⟨i, hs, he⟩ := h
  have hWu : (0 : ℝ) < 2 ^ ω (x.f i) := by positivity
  have hB := eff_pos ω hs.2.1
  have hth : i + eff ω y i / 2 ^ ω (x.f i) < x.l := by
    have : eff ω y i / 2 ^ ω (x.f i) < x.l - i := (div_lt_iff₀ hWu).mpr he
    linarith
  obtain ⟨z, -, h1, h2, hz⟩ := exists_anc x hth le_rfl
  have hiz : (i : ℝ) < z.l := by have := div_pos hB hWu; linarith
  have hzk : ∀ k ≤ i, z.f k = x.f k := fun k hk =>
    (hz.2 k (lt_of_le_of_lt (by exact_mod_cast hk) hiz)).symm
  refine ⟨z, hz, i, hs.transfer hzk hiz, ?_⟩
  have hze : eff ω z i = (z.l - i) * 2 ^ ω (x.f i) := by unfold eff; rw [hzk i le_rfl]
  rw [hze]
  exact (div_lt_iff₀ hWu).mp (by linarith)

theorem r_src {x y : Node} (h : Arrow ω x y) : ∃ z, Below x z ∧ Arrow ω y z := by
  obtain ⟨i, hs, he⟩ := h
  have hWu : (0 : ℝ) < 2 ^ ω (x.f i) := by positivity
  have hB := eff_pos ω hs.2.1
  have hth : i + eff ω y i / 2 ^ ω (x.f i) < x.l := by
    have : eff ω y i / 2 ^ ω (x.f i) < x.l - i := (div_lt_iff₀ hWu).mpr he
    linarith
  have hd := div_pos hB hWu
  obtain ⟨z, -, h1, h2, hz⟩ := exists_anc x (lo := i) (hi := i + eff ω y i / 2 ^ ω (x.f i))
    (by linarith) hth.le
  have hzk : ∀ k ≤ i, z.f k = x.f k := fun k hk =>
    (hz.2 k (lt_of_le_of_lt (by exact_mod_cast hk) h1)).symm
  refine ⟨z, hz, i, (hs.transfer hzk h1).symm, ?_⟩
  have hze : eff ω z i = (z.l - i) * 2 ^ ω (x.f i) := by unfold eff; rw [hzk i le_rfl]
  rw [hze]
  exact (lt_div_iff₀ hWu).mp (by linarith)

theorem r_ssc {x y : Node} (h : Arrow ω x y) : ∃ z, Below x z ∧ Below y z := by
  obtain ⟨i, hs, -⟩ := h
  obtain ⟨z, -, h1, h2, hz⟩ := exists_anc x (lo := i - 1) (hi := i) (by linarith) hs.1.le
  refine ⟨z, hz, by linarith [hs.2.1], fun k hk => ?_⟩
  have : k < i := by exact_mod_cast hk.trans h2
  exact ((hs.2.2.1 k this).symm).trans (hz.2 k hk)

theorem r_scr {x y : Node} (h : Arrow ω x y) : ∃ z, Below z x ∧ Arrow ω z y := by
  obtain ⟨z, hz⟩ := wit_id_above x
  exact ⟨z, hz, hz.arrow ω h⟩

theorem r_rs {x y : Node} (h : Arrow ω x y) : ∃ z, Arrow ω x z ∧ Below z y := by
  obtain ⟨i, hs, he⟩ := h
  have hWw : (0 : ℝ) < 2 ^ ω (y.f i) := by positivity
  have hth : y.l < i + eff ω x i / 2 ^ ω (y.f i) := by
    have : y.l - i < eff ω x i / 2 ^ ω (y.f i) := (lt_div_iff₀ hWw).mpr he
    linarith
  obtain ⟨z, hz, h1, h2⟩ := exists_node y.f hth (fun k hk => (y.lt_l hk).trans hth)
  have hzs : Split z x i := hs.symm.transfer (fun k _ => by rw [hz]) (hs.2.1.trans h1)
  refine ⟨z, ⟨i, hzs.symm, ?_⟩, below_of_eq hz h1⟩
  have hze : eff ω z i = (z.l - i) * 2 ^ ω (y.f i) := by unfold eff; rw [hz]
  rw [hze]
  exact (lt_div_iff₀ hWw).mp (by linarith)

theorem r_rcs {x y : Node} (h : Arrow ω x y) : ∃ z, Arrow ω z x ∧ Below z y := by
  obtain ⟨i, hs, he⟩ := h
  have hWw : (0 : ℝ) < 2 ^ ω (y.f i) := by positivity
  have hth : y.l < i + eff ω x i / 2 ^ ω (y.f i) := by
    have : y.l - i < eff ω x i / 2 ^ ω (y.f i) := (lt_div_iff₀ hWw).mpr he
    linarith
  obtain ⟨z, hz, h1⟩ := exists_node_gt y.f (i + eff ω x i / 2 ^ ω (y.f i))
  have hzs : Split z x i := hs.symm.transfer (fun k _ => by rw [hz]) (hs.2.1.trans (hth.trans h1))
  refine ⟨z, ⟨i, hzs, ?_⟩, below_of_eq hz (hth.trans h1)⟩
  have hze : eff ω z i = (z.l - i) * 2 ^ ω (y.f i) := by unfold eff; rw [hz]
  rw [hze]
  exact (div_lt_iff₀ hWw).mp (by linarith)

theorem r_rsc {x y : Node} (h : Arrow ω x y) : ∃ z, Arrow ω x z ∧ Below y z := by
  obtain ⟨i, hs, he⟩ := h
  have hWw : (0 : ℝ) < 2 ^ ω (y.f i) := by positivity
  obtain ⟨z, -, h1, h2, hz⟩ := exists_anc y hs.2.1 le_rfl
  have hzk : ∀ k ≤ i, z.f k = y.f k := fun k hk =>
    (hz.2 k (lt_of_le_of_lt (by exact_mod_cast hk) h1)).symm
  refine ⟨z, ⟨i, (hs.symm.transfer hzk h1).symm, lt_trans ?_ he⟩, hz⟩
  have hze : eff ω z i = (z.l - i) * 2 ^ ω (y.f i) := by unfold eff; rw [hzk i le_rfl]
  rw [hze]
  exact mul_lt_mul_of_pos_right (by linarith) hWw

theorem r_rr (hω : ω 0 = 0) {x y : Node} (h : Arrow ω x y) : ∃ z, Arrow ω x z ∧ Arrow ω z y := by
  obtain ⟨i, hs, he⟩ := h
  have hWu : (0 : ℝ) < 2 ^ ω (x.f i) := by positivity
  have hW : (0 : ℝ) < 2 ^ ω 1 := by positivity
  have hB := eff_pos ω hs.2.1
  have hd := div_pos hB hWu
  have hth : i + eff ω y i / 2 ^ ω (x.f i) < x.l := by
    have : eff ω y i / 2 ^ ω (x.f i) < x.l - i := (div_lt_iff₀ hWu).mpr he
    linarith
  obtain ⟨j, hj1, hj2, hj3⟩ := exists_free x hth
  have hij : i < j := by
    have : (i : ℝ) < j := by linarith
    exact_mod_cast this
  have hpos : 0 < (x.l - j) / 2 ^ ω 1 := div_pos (by linarith) hW
  obtain ⟨z, h1, h2, s, hzj, hk⟩ := exists_br x (v := 1) one_ne_zero hj2 hj3 (lo := j)
    (hi := j + (x.l - j) / 2 ^ ω 1) le_rfl (by linarith)
  have hiz : (i : ℝ) < z.l := by linarith
  refine ⟨z, ⟨j, s.symm, ?_⟩,
    ⟨i, hs.transfer (fun k hk' => hk k (lt_of_le_of_lt hk' hij)) hiz, ?_⟩⟩
  · rw [eff_zero ω hω hj3]
    have hz : eff ω z j = (z.l - j) * 2 ^ ω 1 := by unfold eff; rw [hzj]
    rw [hz]
    exact (lt_div_iff₀ hW).mp (by linarith)
  · have hze : eff ω z i = (z.l - i) * 2 ^ ω (x.f i) := by unfold eff; rw [hk i hij]
    rw [hze]
    exact (div_lt_iff₀ hWu).mp (by linarith)

theorem r_rrc (hω : ω 0 = 0) {x y : Node} (_ : Arrow ω x y) : ∃ z, Arrow ω x z ∧ Arrow ω y z := by
  obtain ⟨i, h1, h2, h3, h4, hl⟩ := exists_low_node ω x y
  obtain ⟨z, s1, s2, e1, e2⟩ := hl 0 (min (x.l - i) (y.l - i)) le_rfl
    (lt_min (by linarith) (by linarith))
  refine ⟨z, ⟨i, s1.symm, ?_⟩, ⟨i, s2.symm, ?_⟩⟩
  · rw [eff_zero ω hω h3]
    exact lt_of_lt_of_le e2 (min_le_left _ _)
  · rw [eff_zero ω hω h4]
    exact lt_of_lt_of_le e2 (min_le_right _ _)

theorem r_rcr (hω : ω 0 = 0) {x y : Node} (_ : Arrow ω x y) : ∃ z, Arrow ω z x ∧ Arrow ω z y := by
  obtain ⟨i, h1, h2, h3, h4, hl⟩ := exists_low_node ω x y
  obtain ⟨z, s1, s2, e1, e2⟩ := hl (max (x.l - i) (y.l - i)) (max (x.l - i) (y.l - i) + 1)
    (le_max_of_le_left (by linarith)) (by linarith)
  refine ⟨z, ⟨i, s1, ?_⟩, ⟨i, s2, ?_⟩⟩
  · rw [eff_zero ω hω h3]
    exact lt_of_le_of_lt (le_max_left _ _) e1
  · rw [eff_zero ω hω h4]
    exact lt_of_le_of_lt (le_max_right _ _) e1

theorem cv_cv : ∀ a < 5, cv (cv a) = a := by decide

theorem cv_lt : ∀ a < 5, cv a < 5 := by decide

/-! ### Cyclic triangles -/

theorem exists_free_btwn (S : Finset ℚ) {lo hi : ℝ} (h : lo < hi) :
    ∃ j : ℚ, lo < j ∧ (j : ℝ) < hi ∧ j ∉ S := by
  classical
  induction S using Finset.induction_on generalizing hi with
  | empty =>
    obtain ⟨j, h1, h2⟩ := exists_rat_btwn h
    exact ⟨j, h1, h2, by simp⟩
  | insert a S ha ih =>
    by_cases hla : lo < a
    · obtain ⟨j, h1, h2, h3⟩ := ih (lt_min h hla)
      refine ⟨j, h1, h2.trans_le (min_le_left _ _), fun hm => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact lt_irrefl _ (h2.trans_le (min_le_right _ _))
      · exact h3 hm
    · obtain ⟨j, h1, h2, h3⟩ := ih h
      refine ⟨j, h1, h2, fun hm => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hla h1
      · exact h3 hm

/-- A cyclic triangle through every pair labelled `r`: this needs unbounded weights. -/
theorem r_rcrc (h0 : ω 0 = 0) (hu : ∀ M : ℝ, ∃ v, v ≠ 0 ∧ M < 2 ^ ω v) {x y : Node}
    (h : Arrow ω x y) : ∃ z, Arrow ω z x ∧ Arrow ω y z := by
  obtain ⟨i, hs, he⟩ := h
  have hWu : (0 : ℝ) < 2 ^ ω (x.f i) := by positivity
  have hB := eff_pos ω hs.2.1
  have hd := div_pos hB hWu
  have hth : i + eff ω y i / 2 ^ ω (x.f i) < x.l := by
    have : eff ω y i / 2 ^ ω (x.f i) < x.l - i := (div_lt_iff₀ hWu).mpr he
    linarith
  obtain ⟨j, hj1, hj2, hj3⟩ := exists_free_btwn x.f.support
    (show (i : ℝ) < i + eff ω y i / 2 ^ ω (x.f i) by linarith)
  have hxj : x.f j = 0 := by
    by_contra hne
    exact hj3 (Finsupp.mem_support_iff.mpr hne)
  have hij : i < j := by exact_mod_cast hj1
  have hjx : (j : ℝ) < x.l := hj2.trans hth
  have hgap : 0 < i + eff ω y i / 2 ^ ω (x.f i) - j := by linarith
  obtain ⟨v, hv, hM⟩ := hu ((x.l - j) / (i + eff ω y i / 2 ^ ω (x.f i) - j))
  have hWv : (0 : ℝ) < 2 ^ ω v := by positivity
  have hlo : j + (x.l - j) / 2 ^ ω v < i + eff ω y i / 2 ^ ω (x.f i) := by
    have h1 := (div_lt_iff₀ hgap).mp hM
    have h2 : (x.l - j) / 2 ^ ω v < i + eff ω y i / 2 ^ ω (x.f i) - j :=
      (div_lt_iff₀ hWv).mpr
        (by linarith [mul_comm (2 ^ ω v : ℝ) (i + eff ω y i / 2 ^ ω (x.f i) - j)])
    linarith
  have hpos : 0 < (x.l - j) / 2 ^ ω v := div_pos (by linarith) hWv
  obtain ⟨z, h1, h2, s, hzj, hk⟩ := exists_br x hv hjx hxj (lo := j + (x.l - j) / 2 ^ ω v)
    (hi := i + eff ω y i / 2 ^ ω (x.f i)) (by linarith) hlo
  have hiz : (i : ℝ) < z.l := by linarith
  refine ⟨z, ⟨j, s, ?_⟩,
    ⟨i, (hs.transfer (fun k hk' => hk k (lt_of_le_of_lt hk' hij)) hiz).symm, ?_⟩⟩
  · rw [eff_zero ω h0 hxj]
    have hz : eff ω z j = (z.l - j) * 2 ^ ω v := by unfold eff; rw [hzj]
    rw [hz]
    exact (div_lt_iff₀ hWv).mp (by linarith)
  · have hze : eff ω z i = (z.l - i) * 2 ^ ω (x.f i) := by unfold eff; rw [hk i hij]
    rw [hze]
    exact (lt_div_iff₀ hWu).mp (by linarith)

theorem two_pow_unbounded : ∀ M : ℝ, ∃ v : ℕ, v ≠ 0 ∧ M < 2 ^ id v := fun M => by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (one_lt_two (α := ℝ))
  refine ⟨n + 1, Nat.succ_ne_zero n, hn.trans_le ?_⟩
  exact pow_le_pow_right₀ one_le_two (Nat.le_succ n)

/-! ### The representation -/

theorem cyc_conv : ∀ a < 5, ∀ b < 5, ∀ c < 5,
    code.cyc a b c = code.cyc (cv b) (cv a) (cv c) := by decide +kernel

theorem wit_pos (h0 : ω 0 = 0) (hu : ∀ M : ℝ, ∃ v, v ≠ 0 ∧ M < 2 ^ ω v) (x y : Node) (a b : ℕ)
    (ha : a < 5) (hb : b < 5)
    (hc : label ω x y = 0 ∨ label ω x y = 1 ∨ label ω x y = 3)
    (h : code.cyc a b (label ω x y) = true) : ∃ z, label ω x z = a ∧ label ω z y = b := by
  rcases hc with hc | hc | hc <;> rw [hc] at h <;> interval_cases a <;> interval_cases b <;>
    first
    | exact absurd h (by decide)
    | exact ⟨x, (label_eq_zero ω).mpr rfl, hc⟩
    | exact ⟨y, hc, (label_eq_zero ω).mpr rfl⟩
    | exact (id_ssc ((label_eq_zero ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_three ω).mpr hz.1, (label_eq_four ω).mpr hz.2⟩
    | exact (id_scs ((label_eq_zero ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_four ω).mpr hz.1, (label_eq_three ω).mpr hz.2⟩
    | exact (id_rrc ω h0 ((label_eq_zero ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_one ω).mpr hz.1, (label_eq_two ω).mpr hz.2⟩
    | exact (id_rcr ω h0 ((label_eq_zero ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_two ω).mpr hz.1, (label_eq_one ω).mpr hz.2⟩
    | exact (s_ss ((label_eq_three ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_three ω).mpr hz.1, (label_eq_three ω).mpr hz.2⟩
    | exact (s_ssc ((label_eq_three ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_three ω).mpr hz.1, (label_eq_four ω).mpr hz.2⟩
    | exact (s_scs ((label_eq_three ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_four ω).mpr hz.1, (label_eq_three ω).mpr hz.2⟩
    | exact (s_rr ω h0 ((label_eq_three ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_one ω).mpr hz.1, (label_eq_one ω).mpr hz.2⟩
    | exact (s_rrc ω h0 ((label_eq_three ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_one ω).mpr hz.1, (label_eq_two ω).mpr hz.2⟩
    | exact (s_rcr ω h0 ((label_eq_three ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_two ω).mpr hz.1, (label_eq_one ω).mpr hz.2⟩
    | exact (s_rs ω h0 ((label_eq_three ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_one ω).mpr hz.1, (label_eq_three ω).mpr hz.2⟩
    | exact (s_rcs ω h0 ((label_eq_three ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_two ω).mpr hz.1, (label_eq_three ω).mpr hz.2⟩
    | exact (r_sr ω ((label_eq_one ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_three ω).mpr hz.1, (label_eq_one ω).mpr hz.2⟩
    | exact (r_src ω ((label_eq_one ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_three ω).mpr hz.1, (label_eq_two ω).mpr hz.2⟩
    | exact (r_ssc ω ((label_eq_one ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_three ω).mpr hz.1, (label_eq_four ω).mpr hz.2⟩
    | exact (r_scr ω ((label_eq_one ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_four ω).mpr hz.1, (label_eq_one ω).mpr hz.2⟩
    | exact (r_rs ω ((label_eq_one ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_one ω).mpr hz.1, (label_eq_three ω).mpr hz.2⟩
    | exact (r_rcs ω ((label_eq_one ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_two ω).mpr hz.1, (label_eq_three ω).mpr hz.2⟩
    | exact (r_rsc ω ((label_eq_one ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_one ω).mpr hz.1, (label_eq_four ω).mpr hz.2⟩
    | exact (r_rr ω h0 ((label_eq_one ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_one ω).mpr hz.1, (label_eq_one ω).mpr hz.2⟩
    | exact (r_rrc ω h0 ((label_eq_one ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_one ω).mpr hz.1, (label_eq_two ω).mpr hz.2⟩
    | exact (r_rcr ω h0 ((label_eq_one ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_two ω).mpr hz.1, (label_eq_one ω).mpr hz.2⟩
    | exact (r_rcrc ω h0 hu ((label_eq_one ω).mp hc)).imp fun z hz =>
        ⟨(label_eq_two ω).mpr hz.1, (label_eq_two ω).mpr hz.2⟩

theorem wit (h0 : ω 0 = 0) (hu : ∀ M : ℝ, ∃ v, v ≠ 0 ∧ M < 2 ^ ω v) (x y : Node) (a b : ℕ)
    (ha : a < 5) (hb : b < 5)
    (h : code.cyc a b (label ω x y) = true) : ∃ z, label ω x z = a ∧ label ω z y = b := by
  have hl := label_lt ω x y
  by_cases hc : label ω x y = 0 ∨ label ω x y = 1 ∨ label ω x y = 3
  · exact wit_pos ω h0 hu x y a b ha hb hc h
  · have hc' : label ω y x = 0 ∨ label ω y x = 1 ∨ label ω y x = 3 := by
      rw [label_conv ω x y]
      generalize label ω x y = c at *
      interval_cases c <;> simp_all [cv]
    have h' : code.cyc (cv b) (cv a) (label ω y x) = true := by
      rw [label_conv ω x y, ← cyc_conv a ha b hb _ hl]
      exact h
    obtain ⟨z, h1, h2⟩ := wit_pos ω h0 hu y x (cv b) (cv a) (cv_lt b hb) (cv_lt a ha) hc' h'
    refine ⟨z, ?_, ?_⟩
    · rw [label_conv ω z x, h2, cv_cv a ha]
    · rw [label_conv ω y z, h1, cv_cv b hb]

/-- The model with the weights `2 ^ u` is a representation of every coded atom structure with
the cycles of `code`. -/
noncomputable def rep (C : CycleCode) (hk : C.k = 5)
    (hc : ∀ a < 5, ∀ b < 5, ∀ c < 5, C.cyc a b c = code.cyc a b c) : C.Rep Node where
  L := label id
  lt x y := by rw [hk]; exact label_lt _ x y
  eq_zero_iff x y := label_eq_zero _
  cyc x y z := by
    rw [hc _ (label_lt _ x z) _ (label_lt _ z y) _ (label_lt _ x y)]
    exact label_tri _ x y z
  wit x y a b ha hb h := by
    rw [hk] at ha hb
    rw [hc a ha b hb _ (label_lt _ x y)] at h
    exact wit _ rfl two_pow_unbounded x y a b ha hb h

instance : Nonempty Node := ⟨⟨0, 0, fun _ hi => absurd rfl hi⟩⟩

end WeightedTree

namespace CycleCode

/-- A coded atom structure with the cycles of the weighted tree, `WeightedTree.code`. -/
def IsWeightedTree (C : CycleCode) : Prop :=
  C.k = 5 ∧ ∀ a < 5, ∀ b < 5, ∀ c < 5, C.cyc a b c = WeightedTree.code.cyc a b c

instance (C : CycleCode) : Decidable C.IsWeightedTree := by
  unfold IsWeightedTree
  infer_instance

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when its cycles are those of the
weighted tree. -/
theorem representable_of_weightedTree {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    (h : decide (CycleCode.IsWeightedTree (cycleCode g)) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  have h := of_decide_eq_true h
  exact (cycleCodeSound g).representable_iff.mpr
    ⟨WeightedTree.Node, inferInstance, ⟨WeightedTree.rep _ h.1 h.2⟩⟩

end IntegralAtom

end Cslib.RelationAlgebra
