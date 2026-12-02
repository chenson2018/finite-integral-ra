/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.WeightedTree
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

/-!
# A representation on a tree with products of depths

The points of the representation in this file are the nodes of the tree of
`Solution.Theory.WeightedTree`: a node has a path, a finitely supported sequence of digits indexed
by the rational numbers, and a level above its support, and every node has infinitely many
children at every level below it. The atom `r` is the tree order: a node is in the relation `r`
to the nodes above it on its path. Two nodes that are not related in this way part at the least
index `i` below both levels where their paths differ, and their depths below the parting are
`level x - i` and `level y - i`. The pair gets the symmetric atom `a` when the product of the two
depths is larger than a cut `c > 0`, and `b` when it is smaller.

The cut is chosen outside the countably many products of depths that occur, so that no product
is equal to it (`ProductDepthTree.exists_isCut`); which cut is chosen does not matter. Since the
levels are dense and the branchings are everywhere, a node can be placed on a new branch at any
depth below any index, and the product with a given node can be made larger or smaller than the
cut at will: for two unrelated nodes there are nodes that are `a` to one and `b` to the other in
either order, and below a node `x` there are nodes that are `a` or `b` to a node `y` that is
unrelated to `x`, but a node unrelated to both ends of a pair labelled `r` that is `b` to the
upper end is `b` to the lower end as well, since its depth below the parting is the same and the
lower end is deeper.

The triangles of this labelling are cycles of the algebra $231_{1316}$ of the catalog,
`ProductDepthTree.code`, and every cycle has its witnesses. The main results are
`ProductDepthTree.rep` and `IntegralAtom.representable_of_productDepthTree`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace ProductDepthTree

open WeightedTree (Node Below Split)

/-- The depth of the node `x` below the index `i`. -/
noncomputable def depth (x : Node) (i : ℚ) : ℝ := x.l - i

theorem depth_pos {x : Node} {i : ℚ} (h : (i : ℝ) < x.l) : 0 < depth x i := sub_pos.mpr h

/-- A cut: a positive real number that is not a product of the depths of two nodes below an
index. -/
def IsCut (c : ℝ) : Prop := 0 < c ∧ ∀ (x y : Node) (i : ℚ), depth x i * depth y i ≠ c

/-- There is a cut, as the products of depths are countably many. -/
theorem exists_isCut : ∃ c, IsCut c := by
  let f (p : (ℚ × ℕ) × (ℚ × ℕ) × ℚ) : ℝ :=
    ((p.1.1 : ℝ) + p.1.2 * √2 - p.2.2) * ((p.2.1.1 : ℝ) + p.2.1.2 * √2 - p.2.2)
  let S := Set.range f
  let B := (S ∪ (fun x : ℝ => -x) '' S) ∪ {0}
  have hS : S.Countable := Set.countable_range f
  have hB : B.Countable := (hS.union (hS.image _)).union (Set.countable_singleton _)
  obtain ⟨r, hr⟩ := (Set.ne_univ_iff_exists_notMem B).mp fun e =>
    Cardinal.not_countable_real (e ▸ hB)
  have hr0 : r ≠ 0 := fun e => hr (Or.inr e)
  have mem (x y : Node) (i : ℚ) : depth x i * depth y i ∈ S :=
    ⟨((x.a, WeightedTree.pathCode x.f), (y.a, WeightedTree.pathCode y.f), i), rfl⟩
  rcases lt_or_gt_of_ne hr0 with hn | hp
  · exact ⟨-r, neg_pos.mpr hn, fun x y i e =>
      hr (Or.inl (Or.inr ⟨_, mem x y i, by simp [e]⟩))⟩
  · exact ⟨r, hp, fun x y i e => hr (Or.inl (Or.inl (e ▸ mem x y i)))⟩

variable (c : ℝ)

/-- The nodes part at an index below which the product of their depths is larger than `c`. -/
def Far (x y : Node) : Prop := ∃ i, Split x y i ∧ c < depth x i * depth y i

/-- The nodes part at an index below which the product of their depths is smaller than `c`. -/
def Near (x y : Node) : Prop := ∃ i, Split x y i ∧ depth x i * depth y i < c

variable {c}

theorem ne_of_split {x y : Node} {i : ℚ} (h : Split x y i) : x ≠ y := by
  rintro rfl
  exact h.2.2.2 rfl

theorem not_below_of_split {x y : Node} {i : ℚ} (h : Split x y i) : ¬ Below x y := fun g =>
  h.2.2.2 (g.2 i h.2.1)

theorem not_below_self (x : Node) : ¬ Below x x := fun h => WeightedTree.Below.ne h rfl

theorem Far.symm {x y : Node} (h : Far c x y) : Far c y x := by
  obtain ⟨i, hs, h⟩ := h
  exact ⟨i, hs.symm, by rwa [mul_comm]⟩

theorem Near.symm {x y : Node} (h : Near c x y) : Near c y x := by
  obtain ⟨i, hs, h⟩ := h
  exact ⟨i, hs.symm, by rwa [mul_comm]⟩

theorem not_far_of_near {x y : Node} (h : Near c x y) : ¬ Far c x y := by
  rintro ⟨j, hj, h'⟩
  obtain ⟨i, hi, h⟩ := h
  obtain rfl := hi.unique hj
  exact lt_asymm h h'

theorem exists_split {x y : Node} (hxy : x ≠ y) (h₁ : ¬ Below x y) (h₂ : ¬ Below y x) :
    ∃ i, Split x y i := by
  rcases WeightedTree.trichotomy id hxy with h | h | ⟨i, hi, -⟩ | ⟨i, hi, -⟩
  · exact absurd h h₁
  · exact absurd h h₂
  · exact ⟨i, hi⟩
  · exact ⟨i, hi.symm⟩

theorem far_or_near (hc : IsCut c) {x y : Node} {i : ℚ} (h : Split x y i) :
    Far c x y ∨ Near c x y :=
  (lt_or_gt_of_ne (hc.2 x y i)).elim (fun h' => .inr ⟨i, h, h'⟩) fun h' => .inl ⟨i, h, h'⟩

/-- A node below `x` is farther from a node that is far from `x`. -/
theorem far_of_below {x z y : Node} (g : Below x z) (h : Far c z y) : Far c x y := by
  obtain ⟨i, hs, h⟩ := h
  have hx : Split x y i := hs.transfer
    (fun k hk => g.2 k (lt_of_le_of_lt (by exact_mod_cast hk) hs.1)) (hs.1.trans g.1)
  refine ⟨i, hx, h.trans ?_⟩
  exact mul_lt_mul_of_pos_right (sub_lt_sub_right g.1 _) (depth_pos hs.2.1)

/-! ### The labelling -/

variable (c) in
open Classical in
/-- The atom of a pair of nodes: `r` (`3`) from a node to a node above it on its path, and `a`
(`1`) or `b` (`2`) for unrelated nodes whose product of depths is larger or smaller than `c`. -/
noncomputable def label (x y : Node) : ℕ :=
  if x = y then 0 else if Below x y then 3 else if Below y x then 4 else if Far c x y then 1
  else 2

theorem label_lt (x y : Node) : label c x y < 5 := by
  unfold label
  split_ifs <;> omega

theorem label_eq_zero {x y : Node} : label c x y = 0 ↔ x = y := by
  unfold label
  split_ifs <;> simp_all

theorem label_eq_three {x y : Node} : label c x y = 3 ↔ Below x y := by
  unfold label
  split_ifs with h₁ h₂
  · subst h₁
    exact iff_of_false (by decide) (not_below_self x)
  · exact iff_of_true rfl h₂
  all_goals exact iff_of_false (by decide) h₂

theorem label_eq_four {x y : Node} : label c x y = 4 ↔ Below y x := by
  unfold label
  split_ifs with h₁ h₂ h₃
  · subst h₁
    exact iff_of_false (by decide) (not_below_self x)
  · exact iff_of_false (by decide) (WeightedTree.Below.asymm h₂)
  · exact iff_of_true rfl h₃
  all_goals exact iff_of_false (by decide) h₃

theorem label_eq_one {x y : Node} : label c x y = 1 ↔ Far c x y := by
  unfold label
  split_ifs with h₁ h₂ h₃ h₄
  · exact iff_of_false (by decide) fun ⟨_, hs, _⟩ => ne_of_split hs h₁
  · exact iff_of_false (by decide) fun ⟨_, hs, _⟩ => not_below_of_split hs h₂
  · exact iff_of_false (by decide) fun ⟨_, hs, _⟩ =>
      not_below_of_split (WeightedTree.Split.symm hs) h₃
  · exact iff_of_true rfl h₄
  · exact iff_of_false (by decide) h₄

theorem label_eq_two (hc : IsCut c) {x y : Node} : label c x y = 2 ↔ Near c x y := by
  unfold label
  split_ifs with h₁ h₂ h₃ h₄
  · exact iff_of_false (by decide) fun ⟨_, hs, _⟩ => ne_of_split hs h₁
  · exact iff_of_false (by decide) fun ⟨_, hs, _⟩ => not_below_of_split hs h₂
  · exact iff_of_false (by decide) fun ⟨_, hs, _⟩ =>
      not_below_of_split (WeightedTree.Split.symm hs) h₃
  · exact iff_of_false (by decide) fun h => not_far_of_near h h₄
  · obtain ⟨i, hs⟩ := exists_split h₁ h₂ h₃
    exact iff_of_true rfl ((far_or_near hc hs).resolve_left h₄)

/-- The converse on atom codes. -/
def cv (a : ℕ) : ℕ := [0, 1, 2, 4, 3].getD a 0

theorem label_conv (hc : IsCut c) (x y : Node) : label c y x = cv (label c x y) := by
  have h := label_lt (c := c) x y
  have h0 := label_eq_zero (c := c) (x := x) (y := y)
  have h1 := label_eq_one (c := c) (x := x) (y := y)
  have h2 := label_eq_two hc (x := x) (y := y)
  have h3 := label_eq_three (c := c) (x := x) (y := y)
  have h4 := label_eq_four (c := c) (x := x) (y := y)
  generalize label c x y = l at *
  interval_cases l
  · exact label_eq_zero.mpr (h0.mp rfl).symm
  · exact label_eq_one.mpr (h1.mp rfl).symm
  · exact (label_eq_two hc).mpr (h2.mp rfl).symm
  · exact label_eq_four.mpr (h3.mp rfl)
  · exact label_eq_three.mpr (h4.mp rfl)

/-- The cycles of the model, as a coded atom structure: this is the algebra $231_{1316}$ of the
catalog. -/
def code : CycleCode := ⟨5, cv, 22332982735165338644128531081261748289⟩

/-! ### Consistency -/

theorem label_below_trans (p q r : Node) :
    label c p q = 3 → label c q r = 3 → label c p r = 3 := fun h₁ h₂ =>
  label_eq_three.mpr ((label_eq_three.mp h₁).trans (label_eq_three.mp h₂))

theorem label_below_comparable (p q r : Node) :
    label c q p = 3 → label c q r = 3 → label c p r = 0 ∨ label c p r = 3 ∨ label c p r = 4 :=
  fun h₁ h₂ => by
    rcases (label_eq_three.mp h₁).comparable (label_eq_three.mp h₂) with h | h | h
    · exact .inl (label_eq_zero.mpr h)
    · exact .inr (.inl (label_eq_three.mpr h))
    · exact .inr (.inr (label_eq_four.mpr h))

theorem label_below_far (p q r : Node) :
    label c p q = 3 → label c q r = 1 → label c p r = 1 := fun h₁ h₂ =>
  label_eq_one.mpr (far_of_below (label_eq_three.mp h₁) (label_eq_one.mp h₂))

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

/-- Every triangle of the model is a cycle. -/
theorem label_tri (hc : IsCut c) (x y z : Node) :
    code.cyc (label c x z) (label c z y) (label c x y) = true := by
  have i1 := label_below_trans (c := c) x z y
  have i2 := label_below_trans (c := c) x y z
  have i3 := label_below_trans (c := c) z x y
  have i4 := label_below_trans (c := c) z y x
  have i5 := label_below_trans (c := c) y x z
  have i6 := label_below_trans (c := c) y z x
  have j1 := label_below_comparable (c := c) x z y
  have j2 := label_below_comparable (c := c) x y z
  have j3 := label_below_comparable (c := c) z x y
  have k1 := label_below_far (c := c) x z y
  have k2 := label_below_far (c := c) x y z
  have k3 := label_below_far (c := c) z x y
  have k4 := label_below_far (c := c) z y x
  have k5 := label_below_far (c := c) y x z
  have k6 := label_below_far (c := c) y z x
  simp only [label_conv hc x z, label_conv hc z y,
    label_conv hc x y] at i1 i2 i3 i4 i5 i6 j1 j2 j3 k1 k2 k3 k4 k5 k6
  refine (tri_fin _ (label_lt x z) _ (label_lt z y) _ (label_lt x y)).resolve_left
    (not_not.mpr ⟨imp1 ?_, imp1 ?_, imp1 ?_, imp2 i1, imp2 i2, imp2 i3, imp2 i4, imp2 i5, imp2 i6,
      imp2 j1, imp2 j2, imp2 j3, imp2 k1, imp2 k2, imp2 k3, imp2 k4, imp2 k5, imp2 k6⟩)
  · intro h
    rw [label_eq_zero.mp h]
  · intro h
    rw [label_eq_zero.mp h]
  · intro h
    rw [label_eq_zero.mp h]
    exact label_conv hc y z

/-! ### Constructions of nodes -/

variable (c) in
/-- The level at which a node that parts from `y` at `i` passes from `b` to `a` with `y`. -/
noncomputable def cutLevel (y : Node) (i : ℚ) : ℝ := i + c / depth y i

theorem lt_cutLevel (hc : IsCut c) {y : Node} {i : ℚ} (hy : (i : ℝ) < y.l) :
    (i : ℝ) < cutLevel c y i := by
  unfold cutLevel
  linarith [div_pos hc.1 (depth_pos hy)]

theorem cutLevel_lt_iff {x y : Node} {i : ℚ} (h : Split x y i) :
    cutLevel c y i < x.l ↔ c < depth x i * depth y i := by
  rw [← div_lt_iff₀ (depth_pos h.2.1)]
  unfold cutLevel depth
  constructor <;> intro h <;> linarith

theorem lt_cutLevel_iff {x y : Node} {i : ℚ} (h : Split x y i) :
    x.l < cutLevel c y i ↔ depth x i * depth y i < c := by
  rw [← lt_div_iff₀ (depth_pos h.2.1)]
  unfold cutLevel depth
  constructor <;> intro h <;> linarith

theorem far_of_cutLevel_lt {x y : Node} {i : ℚ} (h : Split x y i) (hl : cutLevel c y i < x.l) :
    Far c x y :=
  ⟨i, h, (cutLevel_lt_iff h).mp hl⟩

theorem near_of_lt_cutLevel {x y : Node} {i : ℚ} (h : Split x y i) (hl : x.l < cutLevel c y i) :
    Near c x y :=
  ⟨i, h, (lt_cutLevel_iff h).mp hl⟩

/-- `i` is below both nodes, and their paths agree up to `i`. -/
def Joint (x y : Node) (i : ℚ) : Prop :=
  (i : ℝ) < x.l ∧ (i : ℝ) < y.l ∧ ∀ k ≤ i, x.f k = y.f k

theorem exists_joint (x y : Node) : ∃ i, Joint x y i := by
  obtain ⟨i, hx, hy, fx, fy⟩ := WeightedTree.exists_low x y
  exact ⟨i, hx, hy, fun k hk => (fx k hk).trans (fy k hk).symm⟩

/-- A node that parts from `x` at `i`, at a level in a given interval above `i`. -/
theorem exists_fork (x : Node) {i : ℚ} {lo hi : ℝ} (hx : (i : ℝ) < x.l) (hlo : (i : ℝ) ≤ lo)
    (hlt : lo < hi) : ∃ z, lo < z.l ∧ z.l < hi ∧ Split z x i := by
  obtain ⟨z, h, h₁, h₂⟩ := WeightedTree.exists_node (WeightedTree.brPath x i (x.f i + 1)) hlt
    (fun j hj => by
      have hji : j ≤ i := by
        by_contra hn
        exact hj (WeightedTree.brPath_gt (lt_of_not_ge hn))
      have : (j : ℝ) ≤ i := by exact_mod_cast hji
      linarith)
  refine ⟨z, h₁, h₂, lt_of_le_of_lt hlo h₁, hx, fun j hj => ?_, ?_⟩
  · rw [h, WeightedTree.brPath_lt hj]
  · rw [h, WeightedTree.brPath_self]
    exact Nat.succ_ne_self _

theorem exists_fork_joint {x y : Node} {i : ℚ} (j : Joint x y i) {lo hi : ℝ} (hlo : (i : ℝ) ≤ lo)
    (hlt : lo < hi) : ∃ z, lo < z.l ∧ z.l < hi ∧ Split z x i ∧ Split z y i := by
  obtain ⟨z, h₁, h₂, s⟩ := exists_fork x j.1 hlo hlt
  exact ⟨z, h₁, h₂, s, (s.symm.transfer (fun k hk => (j.2.2 k hk).symm) j.2.1).symm⟩

/-- An ancestor of `x` that parts from `y` at the same index as `x`, in a given interval of
levels. -/
theorem exists_anc_split {x y : Node} {i : ℚ} (s : Split x y i) {lo hi : ℝ} (hlo : (i : ℝ) ≤ lo)
    (hlt : lo < hi) (hhi : hi ≤ x.l) : ∃ z, lo < z.l ∧ z.l < hi ∧ Below x z ∧ Split z y i := by
  obtain ⟨z, -, hz₁, hz₂, hz⟩ := WeightedTree.exists_anc x hlt hhi
  have hz₀ := lt_of_le_of_lt hlo hz₁
  exact ⟨z, hz₁, hz₂, hz,
    s.transfer (fun k hk => (hz.2 k (lt_of_le_of_lt (by exact_mod_cast hk) hz₀)).symm) hz₀⟩

/-- A descendant of `x` on the path of `x`, in a given interval of levels. -/
theorem exists_desc_split {x y : Node} {i : ℚ} (s : Split x y i) {lo hi : ℝ} (hlo : x.l ≤ lo)
    (hlt : lo < hi) : ∃ z, lo < z.l ∧ z.l < hi ∧ Below z x ∧ Split z y i := by
  obtain ⟨z, h, h₁, h₂⟩ := WeightedTree.exists_node x.f hlt
    (fun _ hh => (Node.lt_l hh).trans_le (hlo.trans hlt.le))
  have hxz := lt_of_le_of_lt hlo h₁
  exact ⟨z, h₁, h₂, WeightedTree.below_of_eq h hxz, s.transfer (fun k _ => by rw [h])
    (s.1.trans hxz)⟩

/-- A node on a branch off the path of `x` between `y` and `x` is below `y`. -/
theorem below_of_split {x y : Node} (g : Below x y) {i : ℚ} (hi : y.l < i) {z : Node}
    (s : Split z x i) : Below z y :=
  ⟨hi.trans s.1, fun k hk => (s.2.2.1 k (by exact_mod_cast hk.trans hi)).trans (g.2 k hk)⟩

/-! ### Witnesses -/

theorem exists_below_below {x y : Node} {i : ℚ} (s : Split x y i) :
    ∃ z, Below x z ∧ Below y z := by
  obtain ⟨z, -, h₁, h₂, g⟩ := WeightedTree.exists_anc x (lo := (i : ℝ) - 1) (hi := i)
    (by linarith) s.1.le
  exact ⟨z, g, h₂.trans s.2.1, fun k hk =>
    ((s.2.2.1 k (by exact_mod_cast hk.trans h₂)).symm).trans (g.2 k hk)⟩

theorem exists_above_far {x y : Node} {i : ℚ} (s : Split x y i) :
    ∃ z, Below z x ∧ Far c z y := by
  obtain ⟨z, h₁, -, g, s'⟩ := exists_desc_split s (le_max_left x.l (cutLevel c y i))
    (lt_add_one _)
  exact ⟨z, g, far_of_cutLevel_lt s' (lt_of_le_of_lt (le_max_right _ _) h₁)⟩

theorem exists_above_near {x y : Node} (h : Near c x y) : ∃ z, Below z x ∧ Near c z y := by
  obtain ⟨i, s, h⟩ := h
  obtain ⟨z, -, h₂, g, s'⟩ := exists_desc_split s le_rfl ((lt_cutLevel_iff s).mpr h)
  exact ⟨z, g, near_of_lt_cutLevel s' h₂⟩

theorem cv_cv : ∀ a < 5, cv (cv a) = a := by decide

theorem cv_lt : ∀ a < 5, cv a < 5 := by decide

theorem cyc_conv : ∀ a < 5, ∀ b < 5, ∀ l < 5,
    code.cyc a b l = code.cyc (cv b) (cv a) (cv l) := by decide +kernel

variable (hc : IsCut c)
include hc


theorem exists_far_far (x y : Node) : ∃ z, Far c x z ∧ Far c z y := by
  obtain ⟨i, j⟩ := exists_joint x y
  obtain ⟨z, h, -, sx, sy⟩ := exists_fork_joint j
    ((lt_cutLevel hc j.1).le.trans (le_max_left _ _)) (lt_add_one (max (cutLevel c x i)
      (cutLevel c y i)))
  exact ⟨z, (far_of_cutLevel_lt sx (lt_of_le_of_lt (le_max_left _ _) h)).symm,
    far_of_cutLevel_lt sy (lt_of_le_of_lt (le_max_right _ _) h)⟩

theorem exists_near_near (x y : Node) : ∃ z, Near c x z ∧ Near c z y := by
  obtain ⟨i, j⟩ := exists_joint x y
  obtain ⟨z, -, h, sx, sy⟩ := exists_fork_joint j le_rfl
    (lt_min (lt_cutLevel hc j.1) (lt_cutLevel hc j.2.1))
  exact ⟨z, (near_of_lt_cutLevel sx (h.trans_le (min_le_left _ _))).symm,
    near_of_lt_cutLevel sy (h.trans_le (min_le_right _ _))⟩

theorem exists_far_near_of_below {x y : Node} (h : Below x y) : ∃ z, Far c x z ∧ Near c z y := by
  obtain ⟨i, j⟩ := exists_joint x y
  have hcut : cutLevel c x i < cutLevel c y i := by
    unfold cutLevel
    apply add_lt_add_right
    exact div_lt_div_of_pos_left hc.1 (depth_pos j.2.1) (sub_lt_sub_right h.1 _)
  obtain ⟨z, h₁, h₂, sx, sy⟩ := exists_fork_joint j (lt_cutLevel hc j.1).le hcut
  exact ⟨z, (far_of_cutLevel_lt sx h₁).symm, near_of_lt_cutLevel sy h₂⟩

theorem exists_far_below {x y : Node} (g : Below x y) : ∃ z, Far c x z ∧ Below z y := by
  obtain ⟨i, hy, hx⟩ := exists_rat_btwn g.1
  obtain ⟨z, h, -, s⟩ := exists_fork x hx (lt_cutLevel hc hx).le (lt_add_one (cutLevel c x i))
  exact ⟨z, (far_of_cutLevel_lt s h).symm, below_of_split g hy s⟩

theorem exists_near_below {x y : Node} (g : Below x y) : ∃ z, Near c x z ∧ Below z y := by
  obtain ⟨i, hy, hx⟩ := exists_rat_btwn g.1
  obtain ⟨z, -, h, s⟩ := exists_fork x hx le_rfl (lt_cutLevel hc hx)
  exact ⟨z, (near_of_lt_cutLevel s h).symm, below_of_split g hy s⟩

/-- For two unrelated nodes, a node near the first and far from the second: it parts from the
path of `x` just above `x`, and very deep. -/
theorem exists_near_far {x y : Node} {i : ℚ} (s : Split x y i) : ∃ z, Near c x z ∧ Far c z y := by
  let H := max x.l (cutLevel c y i) + 1
  have hHi : (i : ℝ) < H := by
    have := le_max_left x.l (cutLevel c y i)
    linarith [s.1]
  have hHx : x.l < H := by linarith [le_max_left x.l (cutLevel c y i)]
  have hHy : cutLevel c y i < H := by linarith [le_max_right x.l (cutLevel c y i)]
  have hp : 0 < H + 1 - i := by linarith
  have ep := div_pos hc.1 hp
  obtain ⟨j, hj, hx⟩ := exists_rat_btwn
    (max_lt s.1 (show x.l - c / (H + 1 - i) < x.l by linarith))
  have hijR : (i : ℝ) < j := lt_of_le_of_lt (le_max_left _ _) hj
  have hij : i < j := by exact_mod_cast hijR
  have hε := lt_of_le_of_lt (le_max_right _ _) hj
  obtain ⟨z, h₁, h₂, sz⟩ := exists_fork x (i := j) hx (hx.trans hHx).le (lt_add_one H)
  have sy := s.transfer (fun k hk => sz.2.2.1 k (lt_of_le_of_lt hk hij)) (hHi.trans h₁)
  refine ⟨z, Near.symm ⟨j, sz, ?_⟩, far_of_cutLevel_lt sy (hHy.trans h₁)⟩
  have hprod : (x.l - j) * (H + 1 - i) < c := (lt_div_iff₀ hp).mp (by linarith)
  have hsm : depth z j < H + 1 - i := by
    unfold depth
    linarith
  have key := mul_lt_mul_of_pos_left hsm (depth_pos hx)
  unfold depth at *
  nlinarith

theorem exists_below_near {x y : Node} {i : ℚ} (s : Split x y i) :
    ∃ z, Below x z ∧ Near c z y := by
  obtain ⟨z, -, h, g, s'⟩ := exists_anc_split s le_rfl (lt_min s.1 (lt_cutLevel hc s.2.1))
    (min_le_left _ _)
  exact ⟨z, g, near_of_lt_cutLevel s' (h.trans_le (min_le_right _ _))⟩

theorem exists_below_far {x y : Node} (h : Far c x y) : ∃ z, Below x z ∧ Far c z y := by
  obtain ⟨i, s, h⟩ := h
  obtain ⟨z, h₁, -, g, s'⟩ := exists_anc_split s (lt_cutLevel hc s.2.1).le
    ((cutLevel_lt_iff s).mpr h) le_rfl
  exact ⟨z, g, far_of_cutLevel_lt s' h₁⟩

/-! ### The representation -/

theorem wit_eq {x y : Node} (a b : ℕ) (ha : a < 5) (hb : b < 5) (h : x = y)
    (hcyc : code.cyc a b 0 = true) : ∃ z, label c x z = a ∧ label c z y = b := by
  have hl : label c x y = 0 := label_eq_zero.mpr h
  subst h
  interval_cases a <;> interval_cases b <;>
    first
    | exact absurd hcyc (by decide)
    | exact ⟨x, label_eq_zero.mpr rfl, hl⟩
    | exact (exists_far_far hc x x).imp fun z hz =>
        ⟨label_eq_one.mpr hz.1, label_eq_one.mpr hz.2⟩
    | exact (exists_near_near hc x x).imp fun z hz =>
        ⟨(label_eq_two hc).mpr hz.1, (label_eq_two hc).mpr hz.2⟩
    | exact (WeightedTree.id_ssc rfl).imp fun z hz =>
        ⟨label_eq_three.mpr hz.1, label_eq_four.mpr hz.2⟩
    | exact (WeightedTree.id_scs rfl).imp fun z hz =>
        ⟨label_eq_four.mpr hz.1, label_eq_three.mpr hz.2⟩

theorem wit_below {x y : Node} (a b : ℕ) (ha : a < 5) (hb : b < 5) (h : Below x y)
    (hcyc : code.cyc a b 3 = true) : ∃ z, label c x z = a ∧ label c z y = b := by
  have hl : label c x y = 3 := label_eq_three.mpr h
  interval_cases a <;> interval_cases b <;>
    first
    | exact absurd hcyc (by decide)
    | exact ⟨x, label_eq_zero.mpr rfl, hl⟩
    | exact ⟨y, hl, label_eq_zero.mpr rfl⟩
    | exact (exists_far_far hc x y).imp fun z hz =>
        ⟨label_eq_one.mpr hz.1, label_eq_one.mpr hz.2⟩
    | exact (exists_near_near hc x y).imp fun z hz =>
        ⟨(label_eq_two hc).mpr hz.1, (label_eq_two hc).mpr hz.2⟩
    | exact (exists_far_near_of_below hc h).imp fun z hz =>
        ⟨label_eq_one.mpr hz.1, (label_eq_two hc).mpr hz.2⟩
    | exact (exists_far_below hc h).imp fun z hz =>
        ⟨label_eq_one.mpr hz.1, label_eq_three.mpr hz.2⟩
    | exact (exists_near_below hc h).imp fun z hz =>
        ⟨(label_eq_two hc).mpr hz.1, label_eq_three.mpr hz.2⟩
    | exact (WeightedTree.s_ss h).imp fun z hz =>
        ⟨label_eq_three.mpr hz.1, label_eq_three.mpr hz.2⟩
    | exact (WeightedTree.s_ssc h).imp fun z hz =>
        ⟨label_eq_three.mpr hz.1, label_eq_four.mpr hz.2⟩
    | exact (WeightedTree.s_scs h).imp fun z hz =>
        ⟨label_eq_four.mpr hz.1, label_eq_three.mpr hz.2⟩

/-- The witnesses on a pair of unrelated nodes, labelled `l`, which is `1` or `2`. -/
theorem wit_split {x y : Node} {i : ℚ} (s : Split x y i) (l a b : ℕ) (ha : a < 5) (hb : b < 5)
    (hl : label c x y = l) (hl' : l = 1 ∨ l = 2) (hcyc : code.cyc a b l = true) :
    ∃ z, label c x z = a ∧ label c z y = b := by
  rcases hl' with rfl | rfl <;> interval_cases a <;> interval_cases b <;>
    first
    | exact absurd hcyc (by decide)
    | exact ⟨x, label_eq_zero.mpr rfl, hl⟩
    | exact ⟨y, hl, label_eq_zero.mpr rfl⟩
    | exact (exists_far_far hc x y).imp fun z hz =>
        ⟨label_eq_one.mpr hz.1, label_eq_one.mpr hz.2⟩
    | exact (exists_near_near hc x y).imp fun z hz =>
        ⟨(label_eq_two hc).mpr hz.1, (label_eq_two hc).mpr hz.2⟩
    | exact (exists_near_far hc s).imp fun z hz =>
        ⟨(label_eq_two hc).mpr hz.1, label_eq_one.mpr hz.2⟩
    | exact (exists_near_far hc s.symm).imp fun z hz =>
        ⟨label_eq_one.mpr hz.2.symm, (label_eq_two hc).mpr hz.1.symm⟩
    | exact (exists_below_below s).imp fun z hz =>
        ⟨label_eq_three.mpr hz.1, label_eq_four.mpr hz.2⟩
    | exact (exists_below_near hc s).imp fun z hz =>
        ⟨label_eq_three.mpr hz.1, (label_eq_two hc).mpr hz.2⟩
    | exact (exists_below_near hc s.symm).imp fun z hz =>
        ⟨(label_eq_two hc).mpr hz.2.symm, label_eq_four.mpr hz.1⟩
    | exact (exists_above_far s).imp fun z hz =>
        ⟨label_eq_four.mpr hz.1, label_eq_one.mpr hz.2⟩
    | exact (exists_above_far s.symm).imp fun z hz =>
        ⟨label_eq_one.mpr hz.2.symm, label_eq_three.mpr hz.1⟩
    | exact (exists_below_far hc (label_eq_one.mp hl)).imp fun z hz =>
        ⟨label_eq_three.mpr hz.1, label_eq_one.mpr hz.2⟩
    | exact (exists_below_far hc (label_eq_one.mp hl).symm).imp fun z hz =>
        ⟨label_eq_one.mpr hz.2.symm, label_eq_four.mpr hz.1⟩
    | exact (exists_above_near ((label_eq_two hc).mp hl)).imp fun z hz =>
        ⟨label_eq_four.mpr hz.1, (label_eq_two hc).mpr hz.2⟩
    | exact (exists_above_near ((label_eq_two hc).mp hl).symm).imp fun z hz =>
        ⟨(label_eq_two hc).mpr hz.2.symm, label_eq_three.mpr hz.1⟩

theorem wit_pos (x y : Node) (a b : ℕ) (ha : a < 5) (hb : b < 5) (hl : label c x y ≠ 4)
    (hcyc : code.cyc a b (label c x y) = true) : ∃ z, label c x z = a ∧ label c z y = b := by
  by_cases hxy : x = y
  · rw [label_eq_zero.mpr hxy] at hcyc
    exact wit_eq hc a b ha hb hxy hcyc
  by_cases g : Below x y
  · rw [label_eq_three.mpr g] at hcyc
    exact wit_below hc a b ha hb g hcyc
  have g' : ¬ Below y x := fun g' => hl (label_eq_four.mpr g')
  obtain ⟨i, s⟩ := exists_split hxy g g'
  refine wit_split hc s _ a b ha hb rfl ?_ hcyc
  rcases far_or_near hc s with h | h
  · exact .inl (label_eq_one.mpr h)
  · exact .inr ((label_eq_two hc).mpr h)

theorem wit (x y : Node) (a b : ℕ) (ha : a < 5) (hb : b < 5)
    (hcyc : code.cyc a b (label c x y) = true) : ∃ z, label c x z = a ∧ label c z y = b := by
  have hl := label_lt (c := c) x y
  by_cases h4 : label c x y = 4
  · have hl' : label c y x ≠ 4 := by
      rw [label_conv hc x y, h4]
      decide
    have h' : code.cyc (cv b) (cv a) (label c y x) = true := by
      rw [label_conv hc x y, ← cyc_conv a ha b hb _ hl]
      exact hcyc
    obtain ⟨z, h₁, h₂⟩ := wit_pos hc y x (cv b) (cv a) (cv_lt b hb) (cv_lt a ha) hl' h'
    refine ⟨z, ?_, ?_⟩
    · rw [label_conv hc z x, h₂, cv_cv a ha]
    · rw [label_conv hc y z, h₁, cv_cv b hb]
  · exact wit_pos hc x y a b ha hb h4 hcyc

omit hc

/-- The model with a cut is a representation of every coded atom structure with the cycles of
`code`. -/
noncomputable def rep (C : CycleCode) (hk : C.k = 5)
    (h : ∀ a < 5, ∀ b < 5, ∀ c < 5, C.cyc a b c = code.cyc a b c) : C.Rep Node where
  L := label exists_isCut.choose
  lt x y := by rw [hk]; exact label_lt x y
  eq_zero_iff x y := label_eq_zero
  cyc x y z := by
    rw [h _ (label_lt x z) _ (label_lt z y) _ (label_lt x y)]
    exact label_tri exists_isCut.choose_spec x y z
  wit x y a b ha hb hcyc := by
    rw [hk] at ha hb
    rw [h a ha b hb _ (label_lt x y)] at hcyc
    exact wit exists_isCut.choose_spec x y a b ha hb hcyc

end ProductDepthTree

namespace CycleCode

/-- A coded atom structure with the cycles of the tree with products of depths,
`ProductDepthTree.code`. -/
def IsProductDepthTree (C : CycleCode) : Prop :=
  C.k = 5 ∧ ∀ a < 5, ∀ b < 5, ∀ c < 5, C.cyc a b c = ProductDepthTree.code.cyc a b c

instance (C : CycleCode) : Decidable C.IsProductDepthTree := by
  unfold IsProductDepthTree
  infer_instance

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when its cycles are those of the tree
with products of depths. -/
theorem representable_of_productDepthTree {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    (h : decide (CycleCode.IsProductDepthTree (cycleCode g)) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  have h := of_decide_eq_true h
  exact (cycleCodeSound g).representable_iff.mpr
    ⟨WeightedTree.Node, inferInstance, ⟨ProductDepthTree.rep _ h.1 h.2⟩⟩

end IntegralAtom

end Cslib.RelationAlgebra
