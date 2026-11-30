/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.NodeTable
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Representations on the nodes of a tree of tables with levels

As in `Solution.Theory.NodeTable`, the points of the representations in this file are nodes of a
tree in which every node has `n` children, with levels in the rational numbers. Here the atom that
labels a pair of nodes also depends on which of the two nodes has the larger level: it is the
entry of a table `tab` at the extended digits of the nodes at the first index at which they
differ, and at the truth value of "the level of the first node is smaller".

For this to be defined, two distinct points must have different levels. So the points are only
the nodes whose level lies in a dense set of rational numbers that is determined by the digits of
the node, `TreeNode.levelClass`: these sets are the classes of the rational numbers by their
2-adic valuation, which are dense and pairwise disjoint.

Whether this is a network is a finite condition on `tab`, `CycleCode.IsLevelTable`, which is
decidable. The main results are `CycleCode.levelRep` and
`IntegralAtom.representable_of_levelTable`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace TreeNode

variable {n : ℕ} {x y z : TreeNode n} {i j k : ℚ}

/-! ### Classes of levels -/

/-- The class of a rational number: its 2-adic valuation, when that is not negative. -/
noncomputable def levelClass (q : ℚ) : ℕ := (padicValRat 2 q).toNat

private theorem padicValRat_two_odd {m : ℤ} (hm : ¬(2 : ℤ) ∣ m) : padicValRat 2 (m : ℚ) = 0 := by
  rw [padicValRat.of_int]
  exact_mod_cast padicValInt.eq_zero_of_not_dvd (p := 2) (by exact_mod_cast hm)

/-- Every class of levels is dense. -/
theorem exists_levelClass (c : ℕ) {a b : ℚ} (h : a < b) :
    ∃ q, a < q ∧ q < b ∧ levelClass q = c := by
  have hc : (0 : ℚ) < 2 ^ c := by positivity
  -- an odd denominator `d` that is large enough
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * 2 ^ c / (b - a))
  have hba : 0 < b - a := sub_pos.mpr h
  have hN' : 2 * 2 ^ c < (N : ℚ) * (b - a) := by
    rwa [div_lt_iff₀ hba] at hN
  set d : ℚ := 2 * N + 1 with hd
  have hd0 : 0 < d := by positivity
  have hdN : (N : ℚ) ≤ d := by rw [hd]; linarith [(Nat.cast_nonneg N : (0 : ℚ) ≤ N)]
  -- an odd numerator `m` with `a < 2 ^ c * m / d < b`
  set t : ℚ := a * d / 2 ^ c with ht
  have hgap : t + 2 < b * d / 2 ^ c := by
    rw [ht, ← sub_pos]
    have : b * d / 2 ^ c - (a * d / 2 ^ c + 2) = ((b - a) * d - 2 * 2 ^ c) / 2 ^ c := by
      field_simp
      ring
    rw [this]
    apply div_pos _ hc
    nlinarith
  obtain ⟨m, hodd, hm₁, hm₂⟩ : ∃ m : ℤ, ¬(2 : ℤ) ∣ m ∧ t < m ∧ (m : ℚ) ≤ t + 2 := by
    have h₁ : t < (⌊t⌋ + 1 : ℤ) := by exact_mod_cast Int.lt_floor_add_one t
    have h₂ : ((⌊t⌋ : ℤ) : ℚ) ≤ t := Int.floor_le t
    by_cases hpar : (2 : ℤ) ∣ ⌊t⌋ + 1
    · refine ⟨⌊t⌋ + 2, fun h2 => ?_, ?_, ?_⟩
      · have := (Int.dvd_sub h2 hpar)
        omega
      · push_cast at h₁ ⊢
        linarith
      · push_cast
        linarith
    · refine ⟨⌊t⌋ + 1, hpar, h₁, ?_⟩
      push_cast
      linarith
  have hm0 : (m : ℚ) ≠ 0 := by
    intro h0
    exact hodd (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _)
  refine ⟨2 ^ c * (m / d), ?_, ?_, ?_⟩
  · have : a = 2 ^ c * (t / d) := by rw [ht]; field_simp
    rw [this]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hm₁ hd0) hc
  · have : b = 2 ^ c * (b * d / 2 ^ c / d) := by field_simp
    rw [this]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) hd0) hc
  · have hd' : d = ((2 * N + 1 : ℤ) : ℚ) := by rw [hd]; push_cast; ring
    have hdodd : padicValRat 2 d = 0 := by
      rw [hd']
      exact padicValRat_two_odd (by omega)
    have h2 : padicValRat 2 ((2 : ℚ) ^ c) = c := by
      have : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) (by norm_num)
      rw [padicValRat.pow, this, mul_one]
    rw [levelClass, padicValRat.mul hc.ne' (div_ne_zero hm0 hd0.ne'),
      padicValRat.div hm0 hd0.ne', padicValRat_two_odd hodd, hdodd, h2]
    simp

/-- A number for every sequence of digits with finite support, different for different
sequences. -/
noncomputable def code (f : ℚ → ℕ) : ℕ :=
  open Classical in
  if h : (Function.support f).Finite then
    (exists_injective_nat (ℚ →₀ ℕ)).choose (Finsupp.ofSupportFinite f h)
  else 0

theorem code_inj {f g : ℚ → ℕ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) (h : code f = code g) : f = g := by
  simp only [code, hf, hg, ↓reduceDIte] at h
  have := (exists_injective_nat (ℚ →₀ ℕ)).choose_spec h
  rw [← Finsupp.ofSupportFinite_coe (hf := hf), ← Finsupp.ofSupportFinite_coe (hf := hg), this]

/-- Two nodes with the same digits and the same level are equal. -/
theorem eq_of_f_of_L (hf : x.f = y.f) (hL : x.L = y.L) : x = y :=
  eq_of_ext fun i => by simp only [ext, hf, hL]

/-! ### New nodes -/

/-- The node on the branch of `x` up to the index `j`, with the digit `v` at `j`, and then with
the digit `0` up to the level `l`. -/
def sprout (x : TreeNode n) (j : ℚ) (v : ℕ) (l : ℚ) (hv : v < n) (hj : j < l) : TreeNode n where
  f k := if k < j then x.f k else if k = j then v else 0
  L := l
  f_lt k := by
    split_ifs
    exacts [x.f_lt k, hv, x.pos]
  finite := (x.finite.union (Set.finite_singleton j)).subset fun k hk => by
    simp only [Function.mem_support, ne_eq] at hk
    by_cases hkj : k < j
    · simp only [hkj, ↓reduceIte] at hk
      exact Or.inl hk
    · by_cases hkj' : k = j
      · exact Or.inr hkj'
      · simp only [hkj, hkj', ↓reduceIte, not_true_eq_false] at hk
  f_eq_zero k hk := by
    have h₁ : ¬k < j := by linarith
    have h₂ : ¬k = j := by intro h; linarith
    simp only [h₁, h₂, ↓reduceIte]

theorem sprout_ext_of_lt (x : TreeNode n) {v : ℕ} {l : ℚ} (hv : v < n) (hj : j < l)
    (hjx : j ≤ x.L) (hk : k < j) : (x.sprout j v l hv hj).ext k = x.ext k := by
  have hL : k < (x.sprout j v l hv hj).L := hk.trans hj
  rw [ext_of_lt hL, ext_of_lt (hk.trans_le hjx)]
  simp only [sprout, hk, ↓reduceIte]

theorem sprout_ext_self (x : TreeNode n) {v : ℕ} {l : ℚ} (hv : v < n) (hj : j < l) :
    (x.sprout j v l hv hj).ext j = v := by
  have hL : j < (x.sprout j v l hv hj).L := hj
  rw [ext_of_lt hL]
  simp only [sprout, lt_irrefl, ↓reduceIte]

/-- The node on the branch of `x` that ends at the index `j`. -/
def cut (x : TreeNode n) (j : ℚ) : TreeNode n where
  f k := if k < j then x.f k else 0
  L := j
  f_lt k := by
    split_ifs
    exacts [x.f_lt k, x.pos]
  finite := x.finite.subset fun k hk => by
    simp only [Function.mem_support, ne_eq] at hk ⊢
    by_cases hkj : k < j
    · simpa only [hkj, ↓reduceIte] using hk
    · simp only [hkj, ↓reduceIte, not_true_eq_false] at hk
  f_eq_zero k hk := by simp only [not_lt.mpr hk, ↓reduceIte]

theorem cut_ext_of_lt (x : TreeNode n) (hjx : j ≤ x.L) (hk : k < j) :
    (x.cut j).ext k = x.ext k := by
  have hL : k < (x.cut j).L := hk
  rw [ext_of_lt hL, ext_of_lt (hk.trans_le hjx)]
  simp only [cut, hk, ↓reduceIte]

theorem cut_ext_self (x : TreeNode n) (j : ℚ) : (x.cut j).ext j = n :=
  ext_of_le (le_refl j)

/-- An interval, inside a given one, on which the digits of a node vanish. -/
theorem exists_gap (x : TreeNode n) {c d : ℚ} (h : c < d) :
    ∃ m, c ≤ m ∧ m < d ∧ ∀ k, m < k → k < d → x.f k = 0 := by
  have hfin : ((Function.support x.f ∩ Set.Iio d) ∪ {c}).Finite :=
    (x.finite.inter_of_left _).union (Set.finite_singleton c)
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id hfin ⟨c, Or.inr rfl⟩
  refine ⟨m, hmax c (Or.inr rfl), ?_, fun k hmk hkd => ?_⟩
  · rcases hm with hm | hm
    · exact hm.2
    · rw [Set.mem_singleton_iff.mp hm]
      exact h
  · by_contra hk
    exact absurd (hmax k (Or.inl ⟨hk, hkd⟩)) (not_le.mpr hmk)

end TreeNode

/-- The nodes whose level is in the class of levels of their digits: two distinct such nodes have
different levels. -/
def LevelNode (n : ℕ) : Type := {x : TreeNode n // TreeNode.levelClass x.L = TreeNode.code x.f}

namespace TreeNode

variable {n : ℕ} {x y z : TreeNode n} {i j k : ℚ}

theorem LevelNode.eq_of_L (x y : LevelNode n) (h : x.val.L = y.val.L) : x.val = y.val :=
  eq_of_f_of_L (code_inj x.val.finite y.val.finite (by rw [← x.property, ← y.property, h])) h

theorem LevelNode.L_ne (x y : LevelNode n) (h : x.val ≠ y.val) : x.val.L ≠ y.val.L :=
  fun hL => h (LevelNode.eq_of_L x y hL)

/-- A node in a given class of levels that leaves the branch of `x` at the index `j` with the
digit `v`, with its level in a given interval. -/
theorem exists_sprout (x : TreeNode n) (hjx : j ≤ x.L) {v : ℕ} (hv : v < n) {lo hi : ℚ}
    (hl : lo < hi) (hjh : j < hi) :
    ∃ z : LevelNode n, (∀ k < j, z.val.ext k = x.ext k) ∧ z.val.ext j = v ∧ lo < z.val.L ∧
      z.val.L < hi := by
  obtain ⟨l, h₁, h₂, h₃⟩ := exists_levelClass
    (code fun k => if k < j then x.f k else if k = j then v else 0) (max_lt hl hjh)
  have hj : j < l := (le_max_right lo j).trans_lt h₁
  exact ⟨⟨x.sprout j v l hv hj, h₃⟩, fun k hk => sprout_ext_of_lt x hv hj hjx hk,
    sprout_ext_self x hv hj, (le_max_left lo j).trans_lt h₁, h₂⟩

/-- A node in its class of levels on the branch of `x` that ends in a given interval, at an index
where the digit of `x` vanishes. -/
theorem exists_cut (x : TreeNode n) {c d : ℚ} (hcd : c < d) (hd : d ≤ x.L) :
    ∃ (z : LevelNode n) (j : ℚ), c < j ∧ j < d ∧ x.ext j = 0 ∧ (∀ k < j, z.val.ext k = x.ext k) ∧
      z.val.ext j = n ∧ z.val.L = j := by
  obtain ⟨m, hcm, hmd, hzero⟩ := x.exists_gap hcd
  obtain ⟨d', hmd', hd'd⟩ := exists_between hmd
  obtain ⟨j, hmj, hjd', hj⟩ := exists_levelClass (code fun k => if k < d' then x.f k else 0) hmd'
  have hfun : (x.cut j).f = fun k => if k < d' then x.f k else 0 := funext fun k => by
    by_cases hkj : k < j
    · simp only [cut, hkj, hkj.trans hjd', ↓reduceIte]
    · by_cases hkd : k < d'
      · simp only [cut, hkj, hkd, ↓reduceIte]
        exact (hzero k (hmj.trans_le (not_lt.mp hkj)) (hkd.trans hd'd)).symm
      · simp only [cut, hkj, hkd, ↓reduceIte]
  have hjx : j < x.L := (hjd'.trans hd'd).trans_le hd
  refine ⟨⟨x.cut j, ?_⟩, j, hcm.trans_lt hmj, hjd'.trans hd'd, ?_,
    fun k hk => cut_ext_of_lt x hjx.le hk, cut_ext_self x j, rfl⟩
  · rw [hfun]
    exact hj
  · rw [ext_of_lt hjx]
    exact hzero j hmj (hjd'.trans hd'd)

/-! ### Labels -/

/-- The label of a pair of nodes: `0` for a pair of equal nodes, and otherwise the entry of the
table at their extended digits at the first index at which they differ, and at whether the level
of the first node is smaller. -/
noncomputable def levelLabel (tab : ℕ → ℕ → Bool → ℕ) (x y : TreeNode n) : ℕ :=
  open Classical in
  if x = y then 0 else tab (x.ext (lead x y)) (y.ext (lead x y)) (decide (x.L < y.L))

theorem levelLabel_self (tab : ℕ → ℕ → Bool → ℕ) (x : TreeNode n) : levelLabel tab x x = 0 := by
  simp [levelLabel]

theorem IsLead.levelLabel_eq (h : IsLead x y i) (tab : ℕ → ℕ → Bool → ℕ) :
    levelLabel tab x y = tab (x.ext i) (y.ext i) (decide (x.L < y.L)) := by
  simp only [levelLabel, h.ne, ↓reduceIte, h.lead_eq]

end TreeNode

namespace CycleCode

variable {C : CycleCode} {n : ℕ} {tab : ℕ → ℕ → Bool → ℕ}

/-- Whether two extended digits and a comparison of levels can belong to a pair of nodes: the
digits differ, and a node that ends at the index has the smaller level. -/
def levelVal (n u w : ℕ) (s : Bool) : Bool :=
  decide (u ≠ w) && (decide (u ≠ n) || s) && (decide (w ≠ n) || !s)

/-- Whether three comparisons of levels, of the pairs `(x, z)`, `(z, y)` and `(x, y)`, can belong
to three nodes. -/
def levelComp (s₁ s₂ s₃ : Bool) : Bool := (!s₁ || !s₂ || s₃) && (s₁ || s₂ || !s₃)

theorem levelVal_iff {u w : ℕ} {s : Bool} :
    levelVal n u w s = true ↔ u ≠ w ∧ (u = n → s = true) ∧ (w = n → s = false) := by
  cases s <;> simp [levelVal]

theorem levelComp_decide (a b c : ℚ) :
    levelComp (decide (a < b)) (decide (b < c)) (decide (a < c)) = true := by
  by_cases h₁ : a < b <;> by_cases h₂ : b < c <;> by_cases h₃ : a < c <;>
    simp only [levelComp, h₁, h₂, h₃, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_self, Bool.and_false,
      Bool.false_eq_true]
  · exact h₃ (h₁.trans h₂)
  · exact h₁ (lt_of_lt_of_le h₃ (not_lt.mp h₂))

/-- An atom `a` labels a pair that starts at a node `x` and whose other node leaves the branch of
`x` at a digit `0`, with another digit or by ending there, or at the end of `x`. The comparison
`s` tells whether the level of `x` is the smaller one. -/
def LevelExit (n : ℕ) (tab : ℕ → ℕ → Bool → ℕ) (a : ℕ) (s : Bool) : Prop :=
  (∃ v < n, v ≠ 0 ∧ tab 0 v s = a) ∨ (s = false ∧ tab 0 n false = a) ∨
    (s = true ∧ ∃ v < n, tab n v true = a)

/-- The ways to witness a cycle `(a, b, c)` on a pair of nodes with the extended digits `u` and
`w` and the comparison `s` of their levels: by a node with another digit at the same index, by a
node that leaves the branch of the first node later, or the branch of the second node later, or
the common branch of the two nodes earlier, with a digit or by ending there. -/
def LevelWit (C : CycleCode) (n : ℕ) (tab : ℕ → ℕ → Bool → ℕ) (u w : ℕ) (s : Bool) (a b : ℕ) :
    Prop :=
  (∃ v < n, ∃ s₁ s₂ : Bool, levelVal n u v s₁ = true ∧ levelVal n v w s₂ = true ∧
    levelComp s₁ s₂ s = true ∧ tab u v s₁ = a ∧ tab v w s₂ = b) ∨
  (u < n ∧ ∃ s₁ s₂ : Bool, levelComp s₁ s₂ s = true ∧ levelVal n u w s₂ = true ∧
    LevelExit n tab a s₁ ∧ tab u w s₂ = b) ∨
  (w < n ∧ ∃ s₁ s₂ : Bool, levelComp s₁ s₂ s = true ∧ levelVal n u w s₁ = true ∧
    tab u w s₁ = a ∧ LevelExit n tab (C.conv b) (!s₂)) ∨
  (∃ v < n, v ≠ 0 ∧ ∃ s₁ s₂ : Bool, levelComp s₁ s₂ s = true ∧ tab 0 v s₁ = a ∧
    tab v 0 s₂ = b) ∨
  (tab 0 n false = a ∧ tab n 0 true = b)

/-- The conditions on a table of the atoms of the pairs of distinct extended digits and the
comparisons of levels under which the first differing extended digits of two nodes label a
network. -/
def IsLevelTable (C : CycleCode) (n : ℕ) (tab : ℕ → ℕ → Bool → ℕ) : Prop :=
  0 < n ∧
  (∀ u < n + 1, ∀ w < n + 1, ∀ s : Bool, levelVal n u w s = false ∨
    tab u w s ≠ 0 ∧ tab u w s < C.k ∧ tab w u (!s) = C.conv (tab u w s)) ∧
  (∀ u < n + 1, ∀ v < n + 1, ∀ w < n + 1, ∀ s₁ s₂ s₃ : Bool,
    (levelVal n u v s₁ && levelVal n v w s₂ && levelVal n u w s₃ && levelComp s₁ s₂ s₃) = false ∨
    C.cyc (tab u v s₁) (tab v w s₂) (tab u w s₃) = true) ∧
  (∀ u < n + 1, ∀ v < n, ∀ p < n + 1, ∀ q < n + 1, ∀ s₁ s₂ s₃ : Bool,
    (levelVal n u v s₁ && levelVal n p q s₂ && levelVal n u v s₃ && levelComp s₁ s₂ s₃) = false ∨
    C.cyc (tab u v s₁) (tab p q s₂) (tab u v s₃) = true) ∧
  (∀ v < n, ∀ w < n + 1, ∀ p < n + 1, ∀ q < n + 1, ∀ s₁ s₂ s₃ : Bool,
    (levelVal n p q s₁ && levelVal n v w s₂ && levelVal n v w s₃ && levelComp s₁ s₂ s₃) = false ∨
    C.cyc (tab p q s₁) (tab v w s₂) (tab v w s₃) = true) ∧
  (∀ u < n, ∀ v < n + 1, ∀ p < n + 1, ∀ q < n + 1, ∀ s₁ s₂ s₃ : Bool,
    (levelVal n u v s₁ && levelVal n v u s₂ && levelVal n p q s₃ && levelComp s₁ s₂ s₃) = false ∨
    C.cyc (tab u v s₁) (tab v u s₂) (tab p q s₃) = true) ∧
  (∀ a < C.k, a = 0 ∨ ∃ s : Bool, LevelExit n tab a s) ∧
  ∀ u < n + 1, ∀ w < n + 1, ∀ s : Bool, ∀ a < C.k, ∀ b < C.k, levelVal n u w s = false ∨
    a = 0 ∨ b = 0 ∨ C.cyc a b (tab u w s) = false ∨ LevelWit C n tab u w s a b

instance (n : ℕ) (tab : ℕ → ℕ → Bool → ℕ) (a : ℕ) (s : Bool) : Decidable (LevelExit n tab a s) := by
  unfold LevelExit
  infer_instance

instance (C : CycleCode) (n : ℕ) (tab : ℕ → ℕ → Bool → ℕ) (u w : ℕ) (s : Bool) (a b : ℕ) :
    Decidable (LevelWit C n tab u w s a b) := by
  unfold LevelWit
  infer_instance

instance (C : CycleCode) (n : ℕ) (tab : ℕ → ℕ → Bool → ℕ) : Decidable (IsLevelTable C n tab) := by
  unfold IsLevelTable
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals first
    | infer_instance
    | exact @Nat.decidableBallLT _ _ fun _ _ => @Nat.decidableBallLT _ _ fun _ _ =>
        @Bool.instDecidableForallOfDecidablePred _ fun _ => @Nat.decidableBallLT _ _ fun _ _ =>
          @Nat.decidableBallLT _ _ fun _ _ => inferInstance

open TreeNode

theorem levelVal_of_isLead {x y : TreeNode n} {i : ℚ} (hl : IsLead x y i) :
    levelVal n (x.ext i) (y.ext i) (decide (x.L < y.L)) = true := by
  refine levelVal_iff.mpr ⟨hl.1, fun hu => ?_, fun hw => ?_⟩
  · have hx : x.L ≤ i := ext_eq_iff.mp hu
    have hy : i < y.L := ext_lt_iff.mp (lt_of_le_of_ne (y.ext_le i) fun e => hl.1 (hu.trans e.symm))
    exact decide_eq_true (hx.trans_lt hy)
  · have hy : y.L ≤ i := ext_eq_iff.mp hw
    have hx : i < x.L := ext_lt_iff.mp (lt_of_le_of_ne (x.ext_le i) fun e => hl.1 (e.trans hw.symm))
    exact decide_eq_false (not_lt.mpr (hy.trans hx.le))

/-- An interval for the level of a new node that gives prescribed comparisons with the levels of
two nodes. -/
theorem exists_window {X Y i : ℚ} {s₁ s₂ : Bool}
    (hc : levelComp s₁ s₂ (decide (X < Y)) = true) (hXY : X ≠ Y) (hX : i ≤ X)
    (h₁ : s₁ = false → i < X) (h₂ : s₂ = true → i < Y) :
    ∃ lo hi, lo < hi ∧ i < hi ∧ (s₁ = true → X < hi) ∧ (s₁ = false → lo < X) ∧
      (s₂ = true → lo < Y) ∧ (s₂ = false → Y < hi) ∧
      ∀ l, lo < l → l < hi → decide (X < l) = s₁ ∧ decide (l < Y) = s₂ := by
  cases s₁ <;> cases s₂
  · -- above the second node and below the first
    have hYX : Y < X := by
      by_contra hn
      have hlt : X < Y := lt_of_le_of_ne (not_lt.mp hn) hXY
      simp [levelComp, hlt] at hc
    exact ⟨Y, X, hYX, h₁ rfl, by simp, fun _ => hYX, by simp, fun _ => hYX, fun l h₃ h₄ =>
      ⟨decide_eq_false (not_lt.mpr h₄.le), decide_eq_false (not_lt.mpr h₃.le)⟩⟩
  · -- below both nodes
    have hiX := h₁ rfl
    have hiY := h₂ rfl
    exact ⟨i - 1, min X Y, by linarith [lt_min hiX hiY], lt_min hiX hiY, by simp,
      fun _ => by linarith, fun _ => by linarith, by simp, fun l _ h₄ =>
      ⟨decide_eq_false (not_lt.mpr (h₄.trans_le (min_le_left _ _)).le),
        decide_eq_true (h₄.trans_le (min_le_right _ _))⟩⟩
  · -- above both nodes
    exact ⟨max X Y, max X Y + 1, by linarith, by linarith [le_max_left X Y],
      fun _ => by linarith [le_max_left X Y], by simp, by simp,
      fun _ => by linarith [le_max_right X Y], fun l h₃ _ =>
      ⟨decide_eq_true ((le_max_left X Y).trans_lt h₃),
        decide_eq_false (not_lt.mpr ((le_max_right X Y).trans h₃.le))⟩⟩
  · -- above the first node and below the second
    have hlt : X < Y := by
      by_contra hn
      simp [levelComp, hn] at hc
    exact ⟨X, Y, hlt, hX.trans_lt hlt, fun _ => hlt, by simp, fun _ => hlt, by simp,
      fun l h₃ h₄ => ⟨decide_eq_true h₃, decide_eq_true h₄⟩⟩

/-- A new node that leaves the branch of `x` after the index `i`, for an atom that
`LevelExit` provides, with its level in a given interval. -/
theorem exists_exit (hn : 0 < n) (x : TreeNode n) {i : ℚ} (hi : i < x.L) {a : ℕ} {s : Bool}
    (he : LevelExit n tab a s) {lo hi' : ℚ} (hl : lo < hi') (hih : i < hi')
    (hT : s = true → x.L < hi') (hF : s = false → lo < x.L) :
    ∃ (z : LevelNode n) (j : ℚ), i < j ∧ IsLead x z.val j ∧ tab (x.ext j) (z.val.ext j) s = a ∧
      decide (x.L < z.val.L) = s ∧ lo < z.val.L ∧ z.val.L < hi' := by
  rcases he with ⟨v, hv, hv0, hva⟩ | ⟨rfl, ha⟩ | ⟨rfl, v, hv, hva⟩
  · -- another digit at an index where the digit of `x` vanishes
    obtain ⟨j, hij, hjm, hj0⟩ := x.exists_between_eq_zero (lt_min hi hih)
    have hjx : j < x.L := hjm.trans_le (min_le_left _ _)
    have hjh : j < hi' := hjm.trans_le (min_le_right _ _)
    have hxj : x.ext j = 0 := by rw [ext_of_lt hjx, hj0]
    cases s
    · obtain ⟨z, hz, hzj, hlo, hhi⟩ := x.exists_sprout hjx.le hv
        (lt_min hl (hF rfl)) (lt_min hjh hjx)
      exact ⟨z, j, hij, ⟨by rw [hxj, hzj]; exact hv0.symm, fun k hk => (hz k hk).symm⟩,
        by rw [hxj, hzj, hva], decide_eq_false (not_lt.mpr (hhi.trans_le (min_le_right _ _)).le),
        hlo, hhi.trans_le (min_le_left _ _)⟩
    · obtain ⟨z, hz, hzj, hlo, hhi⟩ := x.exists_sprout hjx.le hv
        (max_lt hl (hT rfl)) hjh
      exact ⟨z, j, hij, ⟨by rw [hxj, hzj]; exact hv0.symm, fun k hk => (hz k hk).symm⟩,
        by rw [hxj, hzj, hva], decide_eq_true ((le_max_right _ _).trans_lt hlo),
        (le_max_left _ _).trans_lt hlo, hhi⟩
  · -- a node on the branch of `x` that ends before `x`
    obtain ⟨z, j, hcj, hjd, hxj, hz, hzj, hzL⟩ := x.exists_cut
      (max_lt (lt_min hi hih) (lt_min (hF rfl) hl)) (min_le_left x.L hi')
    have hjx : j < x.L := hjd.trans_le (min_le_left _ _)
    exact ⟨z, j, (le_max_left _ _).trans_lt hcj,
      ⟨by rw [hxj, hzj]; exact hn.ne, fun k hk => (hz k hk).symm⟩, by rw [hxj, hzj, ha],
      decide_eq_false (not_lt.mpr (hzL ▸ hjx.le)), hzL ▸ (le_max_right _ _).trans_lt hcj,
      hzL ▸ hjd.trans_le (min_le_right _ _)⟩
  · -- a node below `x`
    obtain ⟨z, hz, hzj, hlo, hhi⟩ := x.exists_sprout (le_refl x.L) hv
      (max_lt hl (hT rfl)) (hT rfl)
    have hxj : x.ext x.L = n := ext_of_le le_rfl
    exact ⟨z, x.L, hi, ⟨by rw [hxj, hzj]; exact hv.ne', fun k hk => (hz k hk).symm⟩,
      by rw [hxj, hzj, hva], decide_eq_true ((le_max_right _ _).trans_lt hlo),
      (le_max_left _ _).trans_lt hlo, hhi⟩

theorem levelLabel_lt (hC : C.Lawful) (h : IsLevelTable C n tab) (x y : TreeNode n) :
    levelLabel tab x y < C.k := by
  by_cases hxy : x = y
  · rw [hxy, levelLabel_self]
    exact hC.pos
  · have hl := isLead_lead hxy
    rw [hl.levelLabel_eq]
    exact ((h.2.1 _ (Nat.lt_succ_of_le (x.ext_le _)) _ (Nat.lt_succ_of_le (y.ext_le _)) _
      ).resolve_left (by rw [levelVal_of_isLead hl]; decide)).2.1

/-- The label of the converse pair, for two nodes with different levels. -/
theorem levelLabel_conv (h : IsLevelTable C n tab) {x y : TreeNode n} (hL : x.L ≠ y.L) :
    levelLabel tab y x = C.conv (levelLabel tab x y) := by
  have hxy : x ≠ y := fun e => hL (e ▸ rfl)
  have hl := isLead_lead hxy
  rw [hl.levelLabel_eq, hl.symm.levelLabel_eq]
  have hs : decide (y.L < x.L) = !decide (x.L < y.L) := by
    rcases lt_or_gt_of_ne hL with hlt | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp [hgt, not_lt.mpr hgt.le]
  rw [hs]
  exact ((h.2.1 _ (Nat.lt_succ_of_le (x.ext_le _)) _ (Nat.lt_succ_of_le (y.ext_le _)) _
    ).resolve_left (by rw [levelVal_of_isLead hl]; decide)).2.2

/-- The representation of a tree of tables with levels on its nodes. -/
noncomputable def levelRep (hC : C.Lawful) (h : IsLevelTable C n tab) : C.Rep (LevelNode n) where
  L x y := levelLabel tab x.val y.val
  lt x y := levelLabel_lt hC h x.val y.val
  eq_zero_iff x y := by
    refine ⟨fun h0 => ?_, fun hxy => by rw [hxy, levelLabel_self]⟩
    by_contra hxy
    have hxy' : x.val ≠ y.val := fun e => hxy (Subtype.ext e)
    have hl := isLead_lead hxy'
    rw [hl.levelLabel_eq] at h0
    exact ((h.2.1 _ (Nat.lt_succ_of_le (x.val.ext_le _)) _ (Nat.lt_succ_of_le (y.val.ext_le _)) _
      ).resolve_left (by rw [levelVal_of_isLead hl]; decide)).1 h0
  cyc x y z := by
    have lt := levelLabel_lt hC h
    have conv {u v : TreeNode n} (hL : u.L ≠ v.L) :
        levelLabel tab v u = C.conv (levelLabel tab u v) := levelLabel_conv h hL
    obtain ⟨-, -, htri, hA, hB, hCc, -, -⟩ := h
    have le (u : TreeNode n) (i : ℚ) : u.ext i < n + 1 := Nat.lt_succ_of_le (u.ext_le i)
    have digit {u v : TreeNode n} {i j : ℚ} (hl : IsLead u v j) (hij : i < j) : u.ext i < n :=
      ext_lt_iff.mpr (hij.trans_le hl.le_left)
    have guard {b₁ b₂ b₃ b₄ : Bool} (h₁ : b₁ = true) (h₂ : b₂ = true) (h₃ : b₃ = true)
        (h₄ : b₄ = true) : ¬(b₁ && b₂ && b₃ && b₄) = false := by
      rw [h₁, h₂, h₃, h₄]
      decide
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain ⟨z, hz⟩ := z
    change C.cyc (levelLabel tab x z) (levelLabel tab z y) (levelLabel tab x y) = true
    by_cases hxz : x = z
    · rw [hxz, levelLabel_self]
      exact (hC.cyc_zero_left (lt _ _) (lt _ _)).mpr rfl
    by_cases hzy : z = y
    · rw [hzy, levelLabel_self]
      exact (hC.cyc_zero_right (lt _ _) (lt _ _)).mpr rfl
    by_cases hxy : x = y
    · subst hxy
      rw [levelLabel_self, conv (LevelNode.L_ne ⟨x, hx⟩ ⟨z, hz⟩ hxz)]
      exact (hC.cyc_zero (lt _ _) (hC.conv_lt (lt _ _))).mpr rfl
    have h₁ := isLead_lead hxz
    have h₂ := isLead_lead hzy
    have h₃ := isLead_lead hxy
    have hcomp := levelComp_decide x.L z.L y.L
    rw [h₁.levelLabel_eq, h₂.levelLabel_eq]
    rcases lt_trichotomy (lead x z) (lead z y) with hlt | heq | hgt
    · -- `x` and `y` first differ where `x` and `z` do
      have hzy' : z.ext (lead x z) = y.ext (lead x z) := h₂.2 _ hlt
      have hl : IsLead x y (lead x z) :=
        ⟨hzy' ▸ h₁.1, fun j hj => (h₁.2 j hj).trans (h₂.2 j (hj.trans hlt))⟩
      have hv₃ := levelVal_of_isLead hl
      rw [hl.levelLabel_eq, ← hzy'] at *
      exact (hA _ (le x _) _ (digit h₂ hlt) _ (le z _) _ (le y _) _ _ _).resolve_left
        (guard (levelVal_of_isLead h₁) (levelVal_of_isLead h₂) hv₃ hcomp)
    · rw [← heq] at h₂ ⊢
      by_cases hd : x.ext (lead x z) = y.ext (lead x z)
      · -- the digits of `x` and `y` agree there, and they differ later
        have hlt : lead x z < lead x y := by
          by_contra hle
          rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq'
          · exact h₃.1 ((h₁.2 _ hlt).trans (h₂.2 _ hlt))
          · exact h₃.1 (by rw [heq']; exact hd)
        have hv₂ := levelVal_of_isLead h₂
        rw [h₃.levelLabel_eq, ← hd] at *
        exact (hCc _ (digit h₃ hlt) _ (le z _) _ (le x _) _ (le y _) _ _ _).resolve_left
          (guard (levelVal_of_isLead h₁) hv₂ (levelVal_of_isLead h₃) hcomp)
      · -- three distinct extended digits
        have hl : IsLead x y (lead x z) := ⟨hd, fun j hj => (h₁.2 j hj).trans (h₂.2 j hj)⟩
        rw [hl.levelLabel_eq]
        exact (htri _ (le x _) _ (le z _) _ (le y _) _ _ _).resolve_left
          (guard (levelVal_of_isLead h₁) (levelVal_of_isLead h₂) (levelVal_of_isLead hl) hcomp)
    · -- `x` and `y` first differ where `z` and `y` do
      have hxz' : x.ext (lead z y) = z.ext (lead z y) := h₁.2 _ hgt
      have hl : IsLead x y (lead z y) :=
        ⟨hxz' ▸ h₂.1, fun j hj => (h₁.2 j (hj.trans hgt)).trans (h₂.2 j hj)⟩
      have hv₃ := levelVal_of_isLead hl
      rw [hl.levelLabel_eq, hxz'] at *
      exact (hB _ (digit h₁.symm hgt) _ (le y _) _ (le x _) _ (le z _) _ _ _).resolve_left
        (guard (levelVal_of_isLead h₁) (levelVal_of_isLead h₂) hv₃ hcomp)
  wit x y a b ha hb hcyc := by
    have lt := levelLabel_lt hC h
    have conv {u v : LevelNode n} (huv : u.val ≠ v.val) :
        levelLabel tab v.val u.val = C.conv (levelLabel tab u.val v.val) :=
      levelLabel_conv h (LevelNode.L_ne u v huv)
    obtain ⟨hn, hlab, -, -, -, -, hout, hwit⟩ := h
    by_cases ha0 : a = 0
    · subst ha0
      exact ⟨x, levelLabel_self _ _, (hC.cyc_zero_left hb (lt _ _)).mp hcyc⟩
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨y, (hC.cyc_zero_right ha (lt _ _)).mp hcyc, levelLabel_self _ _⟩
    change C.cyc a b (levelLabel tab x.val y.val) = true at hcyc
    by_cases hxy : x.val = y.val
    · -- a new node beside, above or below `x`
      rw [hxy, levelLabel_self] at hcyc
      obtain rfl := (hC.cyc_zero ha hb).mp hcyc
      obtain ⟨s, he⟩ := (hout a ha).resolve_left ha0
      obtain ⟨z, j, -, hlz, hta, hdec, -, -⟩ := exists_exit hn x.val (sub_one_lt x.val.L) he
        (show x.val.L - 1 < x.val.L + 1 by linarith) (by linarith) (fun _ => by linarith)
        (fun _ => by linarith)
      have hxz : levelLabel tab x.val z.val = a := by rw [hlz.levelLabel_eq, hdec, hta]
      exact ⟨z, hxz, by rw [← hxy, conv hlz.ne, hxz]⟩
    have hl := isLead_lead hxy
    have hXY := LevelNode.L_ne x y hxy
    rw [hl.levelLabel_eq] at hcyc
    have hval := levelVal_of_isLead hl
    rcases (hwit _ (Nat.lt_succ_of_le (x.val.ext_le _)) _ (Nat.lt_succ_of_le (y.val.ext_le _)) _
      a ha b hb).resolve_left (by rw [hval]; decide) |>.resolve_left ha0
      |>.resolve_left hb0 |>.resolve_left (by rw [hcyc]; decide) with
      ⟨v, hv, s₁, s₂, hv₁, hv₂, hc, hta, htb⟩ | ⟨hu, s₁, s₂, hc, hv₂, he, htb⟩ |
      ⟨hw, s₁, s₂, hc, hv₁, hta, he⟩ | ⟨v, hv, hv0, s₁, s₂, hc, hta, htb⟩ | ⟨hta, htb⟩
    · -- a new node with another digit at the index
      obtain ⟨huv, hu, -⟩ := levelVal_iff.mp hv₁
      obtain ⟨hvw, -, hw⟩ := levelVal_iff.mp hv₂
      have h₁ : s₁ = false → lead x.val y.val < x.val.L := fun hs =>
        ext_lt_iff.mp (lt_of_le_of_ne (x.val.ext_le _) fun e => by simp [hu e] at hs)
      have h₂ : s₂ = true → lead x.val y.val < y.val.L := fun hs =>
        ext_lt_iff.mp (lt_of_le_of_ne (y.val.ext_le _) fun e => by simp [hw e] at hs)
      obtain ⟨lo, hi, hlh, hih, -, -, -, -, hwin⟩ :=
        exists_window hc hXY hl.le_left h₁ h₂
      obtain ⟨z, hz, hzi, hlo, hhi⟩ := x.val.exists_sprout hl.le_left hv hlh hih
      obtain ⟨hd₁, hd₂⟩ := hwin _ hlo hhi
      have hlx : IsLead x.val z.val (lead x.val y.val) :=
        ⟨by rw [hzi]; exact huv, fun k hk => (hz k hk).symm⟩
      have hly : IsLead z.val y.val (lead x.val y.val) :=
        ⟨by rw [hzi]; exact hvw, fun k hk => (hz k hk).trans (hl.2 k hk)⟩
      exact ⟨z, by rw [hlx.levelLabel_eq, hzi, hd₁, hta], by rw [hly.levelLabel_eq, hzi, hd₂, htb]⟩
    · -- a new node that leaves the branch of `x` after the index
      obtain ⟨-, -, hw⟩ := levelVal_iff.mp hv₂
      have hix : lead x.val y.val < x.val.L := ext_lt_iff.mp hu
      have h₂ : s₂ = true → lead x.val y.val < y.val.L := fun hs =>
        ext_lt_iff.mp (lt_of_le_of_ne (y.val.ext_le _) fun e => by simp [hw e] at hs)
      obtain ⟨lo, hi, hlh, hih, hT, hF, -, -, hwin⟩ :=
        exists_window hc hXY hl.le_left (fun _ => hix) h₂
      obtain ⟨z, j, hij, hlz, hta, hdec, hlo, hhi⟩ := exists_exit hn x.val hix he hlh hih hT hF
      have hzi : z.val.ext (lead x.val y.val) = x.val.ext (lead x.val y.val) := (hlz.2 _ hij).symm
      have hly : IsLead z.val y.val (lead x.val y.val) :=
        ⟨by rw [hzi]; exact hl.1, fun k hk => (hlz.2 k (hk.trans hij)).symm.trans (hl.2 k hk)⟩
      exact ⟨z, by rw [hlz.levelLabel_eq, hdec, hta],
        by rw [hly.levelLabel_eq, hzi, (hwin _ hlo hhi).2, htb]⟩
    · -- a new node that leaves the branch of `y` after the index
      obtain ⟨-, hu, -⟩ := levelVal_iff.mp hv₁
      have hiy : lead x.val y.val < y.val.L := ext_lt_iff.mp hw
      have h₁ : s₁ = false → lead x.val y.val < x.val.L := fun hs =>
        ext_lt_iff.mp (lt_of_le_of_ne (x.val.ext_le _) fun e => by simp [hu e] at hs)
      obtain ⟨lo, hi, hlh, hih, -, -, hT, hF, hwin⟩ :=
        exists_window hc hXY hl.le_left h₁ (fun _ => hiy)
      obtain ⟨z, j, hij, hlz, htb, hdec, hlo, hhi⟩ := exists_exit hn y.val hiy he hlh hih
        (fun hs => hF (by simpa using hs)) (fun hs => hT (by simpa using hs))
      have hzi : z.val.ext (lead x.val y.val) = y.val.ext (lead x.val y.val) := (hlz.2 _ hij).symm
      have hlx : IsLead x.val z.val (lead x.val y.val) :=
        ⟨by rw [hzi]; exact hl.1, fun k hk => (hl.2 k hk).trans (hlz.2 k (hk.trans hij))⟩
      have hyz : levelLabel tab y.val z.val = C.conv b := by rw [hlz.levelLabel_eq, hdec, htb]
      exact ⟨z, by rw [hlx.levelLabel_eq, hzi, (hwin _ hlo hhi).1, hta],
        by rw [conv hlz.ne, hyz, hC.conv_conv hb]⟩
    · -- a new node that leaves the common branch before the index, with another digit
      obtain ⟨j, -, hji, hj0⟩ := x.val.exists_between_eq_zero (sub_one_lt (lead x.val y.val))
      have hjx : j < x.val.L := hji.trans_le hl.le_left
      have hjy : j < y.val.L := hji.trans_le hl.le_right
      have hxj : x.val.ext j = 0 := by rw [ext_of_lt hjx, hj0]
      have hyj : y.val.ext j = 0 := (hl.2 j hji).symm.trans hxj
      obtain ⟨lo, hi, hlh, hih, -, -, -, -, hwin⟩ :=
        exists_window hc hXY hjx.le (fun _ => hjx) (fun _ => hjy)
      obtain ⟨z, hz, hzj, hlo, hhi⟩ := x.val.exists_sprout hjx.le hv hlh hih
      obtain ⟨hd₁, hd₂⟩ := hwin _ hlo hhi
      have hlx : IsLead x.val z.val j :=
        ⟨by rw [hxj, hzj]; exact hv0.symm, fun k hk => (hz k hk).symm⟩
      have hly : IsLead z.val y.val j :=
        ⟨by rw [hyj, hzj]; exact hv0, fun k hk => (hz k hk).trans (hl.2 k (hk.trans hji))⟩
      exact ⟨z, by rw [hlx.levelLabel_eq, hxj, hzj, hd₁, hta],
        by rw [hly.levelLabel_eq, hyj, hzj, hd₂, htb]⟩
    · -- a new node on the common branch that ends before the index
      obtain ⟨z, j, -, hji, hxj, hz, hzj, hzL⟩ :=
        x.val.exists_cut (sub_one_lt (lead x.val y.val)) hl.le_left
      have hjx : j < x.val.L := hji.trans_le hl.le_left
      have hjy : j < y.val.L := hji.trans_le hl.le_right
      have hyj : y.val.ext j = 0 := (hl.2 j hji).symm.trans hxj
      have hlx : IsLead x.val z.val j := ⟨by rw [hxj, hzj]; exact hn.ne, fun k hk => (hz k hk).symm⟩
      have hly : IsLead z.val y.val j :=
        ⟨by rw [hyj, hzj]; exact hn.ne', fun k hk => (hz k hk).trans (hl.2 k (hk.trans hji))⟩
      exact ⟨z, by rw [hlx.levelLabel_eq, hxj, hzj, hzL, decide_eq_false (not_lt.mpr hjx.le), hta],
        by rw [hly.levelLabel_eq, hyj, hzj, hzL, decide_eq_true hjy, htb]⟩

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when there is a table that satisfies
`CycleCode.IsLevelTable`. The table is given by its rows, with the row and the column of the end
of a node last, and a row lists for each column the atom of a pair whose second node has the
smaller level, followed by the atom of a pair whose first node has the smaller level. -/
theorem representable_of_levelTable {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (t : List (List ℕ))
    (h : decide (CycleCode.IsLevelTable (cycleCode g) (t.length - 1)
      (fun u w s => (t.getD u []).getD (2 * w + s.toNat) 0)) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  have h := of_decide_eq_true h
  have x₀ : TreeNode (t.length - 1) :=
    ⟨fun _ => 0, 0, fun _ => h.1, by simp [Function.support], fun _ _ => rfl⟩
  obtain ⟨z, -⟩ := x₀.exists_cut (sub_one_lt x₀.L) le_rfl
  exact (cycleCodeSound g).representable_iff.mpr
    ⟨LevelNode (t.length - 1), ⟨z⟩, ⟨CycleCode.levelRep (cycleCodeSound g).lawful h⟩⟩

end IntegralAtom

end Cslib.RelationAlgebra
