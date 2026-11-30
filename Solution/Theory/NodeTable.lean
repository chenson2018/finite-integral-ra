/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.CycleCode
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Representations on the nodes of a tree of tables

The points of the representations in this file are the nodes of a tree in which every node has
`n` children, with levels indexed by the rational numbers. A node is a finitely supported sequence
of digits below `n`, indexed by the rationals below its level. We extend it by the symbol `n` from
its level on. Two distinct nodes first differ at some index, and the atom that labels the pair is
the entry of a table `tab` at their extended digits at that index: the entry at two digits for two
nodes on different branches, and the entry at `n` and a digit `e` for a node and a node below it,
in its child `e`.

This differs from the trees of tables of `Solution.Theory.TreeTable`, where the points are the
branches of the tree: here an atom can be the order of the tree, which is dense.

Whether this is a network is a finite condition on `tab`, `CycleCode.IsNodeTable`, which is
decidable. The main results are `CycleCode.nodeRep` and `IntegralAtom.representable_of_nodeTable`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

/-- A node of the tree with `n` children per node: its digits, which are below `n`, vanish from
the level `L` of the node on, and have finite support. -/
structure TreeNode (n : ℕ) where
  /-- The digits of the node. -/
  f : ℚ → ℕ
  /-- The level of the node. -/
  L : ℚ
  f_lt : ∀ i, f i < n
  finite : (Function.support f).Finite
  f_eq_zero : ∀ i, L ≤ i → f i = 0

namespace TreeNode

variable {n : ℕ} {x y z : TreeNode n} {i j : ℚ}

theorem pos (x : TreeNode n) : 0 < n := Nat.zero_lt_of_lt (x.f_lt 0)

/-- The digit of a node at an index, extended by `n` from the level of the node on. -/
def ext (x : TreeNode n) (i : ℚ) : ℕ := if i < x.L then x.f i else n

theorem ext_of_lt (h : i < x.L) : x.ext i = x.f i := by simp only [ext, h, ↓reduceIte]

theorem ext_of_le (h : x.L ≤ i) : x.ext i = n := by simp only [ext, not_lt.mpr h, ↓reduceIte]

theorem ext_le (x : TreeNode n) (i : ℚ) : x.ext i ≤ n := by
  by_cases h : i < x.L
  · rw [ext_of_lt h]
    exact (x.f_lt i).le
  · rw [ext_of_le (not_lt.mp h)]

theorem ext_eq_iff : x.ext i = n ↔ x.L ≤ i := by
  refine ⟨fun h => ?_, ext_of_le⟩
  by_contra hlt
  rw [ext_of_lt (not_le.mp hlt)] at h
  exact (x.f_lt i).ne h

theorem ext_lt_iff : x.ext i < n ↔ i < x.L := by
  refine ⟨fun h => not_le.mp fun hle => h.ne (ext_eq_iff.mpr hle), fun h => ?_⟩
  exact lt_of_le_of_ne (x.ext_le i) fun he => absurd (ext_eq_iff.mp he) (not_le.mpr h)

/-- A node is determined by its extended digits. -/
theorem eq_of_ext (h : ∀ i, x.ext i = y.ext i) : x = y := by
  have hL : x.L = y.L := le_antisymm
    (ext_eq_iff.mp ((h y.L).trans (ext_of_le le_rfl)))
    (ext_eq_iff.mp ((h x.L).symm.trans (ext_of_le le_rfl)))
  have hf : x.f = y.f := funext fun i => by
    by_cases hi : i < x.L
    · have := h i
      rwa [ext_of_lt hi, ext_of_lt (hL ▸ hi)] at this
    · rw [x.f_eq_zero i (not_lt.mp hi), y.f_eq_zero i (hL ▸ not_lt.mp hi)]
  obtain ⟨f, L, _, _, _⟩ := x
  obtain ⟨g, M, _, _, _⟩ := y
  simp only at hL hf
  subst hL hf
  rfl

/-- `i` is the first index at which the extended digits of `x` and `y` differ. -/
def IsLead (x y : TreeNode n) (i : ℚ) : Prop := x.ext i ≠ y.ext i ∧ ∀ j < i, x.ext j = y.ext j

theorem IsLead.ne (h : IsLead x y i) : x ≠ y := fun hxy => h.1 (hxy ▸ rfl)

theorem IsLead.symm (h : IsLead x y i) : IsLead y x i :=
  ⟨h.1.symm, fun j hj => (h.2 j hj).symm⟩

theorem IsLead.unique (h : IsLead x y i) (h' : IsLead x y j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact absurd (h'.2 i hlt) h.1
  · rfl
  · exact absurd (h.2 j hlt) h'.1

/-- The first index at which two nodes differ is at most their levels. -/
theorem IsLead.le_left (h : IsLead x y i) : i ≤ x.L := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have hy : y.L ≤ x.L := ext_eq_iff.mp ((h.2 x.L hlt).symm.trans (ext_of_le le_rfl))
  exact h.1 ((ext_of_le hlt.le).trans (ext_of_le (hy.trans hlt.le)).symm)

theorem IsLead.le_right (h : IsLead x y i) : i ≤ y.L := h.symm.le_left

theorem exists_isLead (h : x ≠ y) : ∃ i, IsLead x y i := by
  by_cases hex : ∃ i, i < min x.L y.L ∧ x.ext i ≠ y.ext i
  · -- the nodes are on different branches: they differ at finitely many indices below their levels
    have hfin : {i | i < min x.L y.L ∧ x.ext i ≠ y.ext i}.Finite := by
      refine (x.finite.union y.finite).subset fun i hi => ?_
      obtain ⟨hi, hne⟩ := hi
      rw [ext_of_lt (hi.trans_le (min_le_left _ _)),
        ext_of_lt (hi.trans_le (min_le_right _ _))] at hne
      by_contra hmem
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hmem
      exact hne (hmem.1.trans hmem.2.symm)
    obtain ⟨i, hi, hmin⟩ := Set.exists_min_image _ id hfin hex
    refine ⟨i, hi.2, fun j hj => ?_⟩
    by_contra hne
    exact absurd (hmin j ⟨hj.trans hi.1, hne⟩) (not_le.mpr hj)
  · -- one node is above the other: they first differ at the smaller level
    have hall : ∀ i, i < min x.L y.L → x.ext i = y.ext i := fun i hi =>
      not_not.mp fun hne => hex ⟨i, hi, hne⟩
    have hL : x.L ≠ y.L := fun hL => h (eq_of_ext fun i => by
      by_cases hi : i < x.L
      · exact hall i (lt_min hi (hL ▸ hi))
      · rw [ext_of_le (not_lt.mp hi), ext_of_le (hL ▸ not_lt.mp hi)])
    refine ⟨min x.L y.L, ?_, hall⟩
    rcases lt_or_gt_of_ne hL with hlt | hlt
    · rw [min_eq_left hlt.le, ext_of_le le_rfl]
      exact (ext_lt_iff.mpr hlt).ne'
    · rw [min_eq_right hlt.le, ext_of_le le_rfl]
      exact (ext_lt_iff.mpr hlt).ne

/-- The first index at which `x` and `y` differ. -/
noncomputable def lead (x y : TreeNode n) : ℚ :=
  open Classical in if h : x = y then 0 else (exists_isLead h).choose

theorem isLead_lead (h : x ≠ y) : IsLead x y (lead x y) := by
  simp only [lead, h, ↓reduceDIte]
  exact (exists_isLead h).choose_spec

theorem IsLead.lead_eq (h : IsLead x y i) : lead x y = i := (isLead_lead h.ne).unique h

/-- The node on the branch of `x` up to the index `i`, with the digit `v` at `i` when `v < n`, and
ending at `i` when `v = n`: its extended digit at `i` is `v`. -/
def point (x : TreeNode n) (i : ℚ) (v : ℕ) : TreeNode n where
  f j := if j < i then x.f j else if j = i ∧ v < n then v else 0
  L := if v < n then i + 1 else i
  f_lt j := by
    by_cases hj : j < i
    · simp only [hj, ↓reduceIte]
      exact x.f_lt j
    · by_cases hv : j = i ∧ v < n
      · simp only [hv.1, hv.2, and_self, ↓reduceIte, lt_irrefl]
      · simp only [hj, hv, ↓reduceIte]
        exact x.pos
  finite := (x.finite.union (Set.finite_singleton i)).subset fun j hj => by
    simp only [Function.mem_support, ne_eq] at hj
    by_cases hji : j < i
    · simp only [hji, ↓reduceIte] at hj
      exact Or.inl hj
    · by_cases hv : j = i ∧ v < n
      · exact Or.inr hv.1
      · simp only [hji, hv, ↓reduceIte, not_true_eq_false] at hj
  f_eq_zero j hj := by
    by_cases hv : v < n
    · simp only [hv, ↓reduceIte] at hj
      have h₁ : ¬j < i := by linarith
      have h₂ : ¬(j = i ∧ v < n) := fun h => by linarith [h.1]
      simp only [h₁, h₂, ↓reduceIte]
    · simp only [hv, ↓reduceIte] at hj
      have h₁ : ¬j < i := not_lt.mpr hj
      simp only [h₁, hv, and_false, ↓reduceIte]

theorem point_ext_of_lt (x : TreeNode n) (v : ℕ) (hi : i ≤ x.L) (hj : j < i) :
    (x.point i v).ext j = x.ext j := by
  have hL : j < (x.point i v).L := by
    by_cases hv : v < n
    · simp only [point, hv, ↓reduceIte]
      linarith
    · simp only [point, hv, ↓reduceIte]
      exact hj
  rw [ext_of_lt hL, ext_of_lt (hj.trans_le hi)]
  simp only [point, hj, ↓reduceIte]

theorem point_ext_self (x : TreeNode n) (i : ℚ) {v : ℕ} (hv : v ≤ n) : (x.point i v).ext i = v := by
  by_cases hvn : v < n
  · have hL : i < (x.point i v).L := by
      simp only [point, hvn, ↓reduceIte]
      linarith
    rw [ext_of_lt hL]
    simp only [point, lt_irrefl, ↓reduceIte, hvn, and_self]
  · have hL : (x.point i v).L ≤ i := by simp only [point, hvn, ↓reduceIte, le_refl]
    rw [ext_of_le hL]
    omega

/-- The new node first differs from `x` at `i`. -/
theorem isLead_point (x : TreeNode n) {v : ℕ} (hv : v ≤ n) (hi : i ≤ x.L) (h : x.ext i ≠ v) :
    IsLead x (x.point i v) i :=
  ⟨by rwa [point_ext_self x i hv], fun _ hj => (point_ext_of_lt x v hi hj).symm⟩

/-- An index between two rationals at which the digit of a node vanishes. -/
theorem exists_between_eq_zero (x : TreeNode n) {a b : ℚ} (h : a < b) :
    ∃ j, a < j ∧ j < b ∧ x.f j = 0 := by
  obtain ⟨j, hj, hjs⟩ := ((Set.Ioo_infinite h).sdiff x.finite).nonempty
  exact ⟨j, hj.1, hj.2, by simpa using hjs⟩

/-- The label of a pair of nodes: `0` for a pair of equal nodes, and otherwise the entry of the
table at their extended digits at the first index at which they differ. -/
noncomputable def label (tab : ℕ → ℕ → ℕ) (x y : TreeNode n) : ℕ :=
  open Classical in if x = y then 0 else tab (x.ext (lead x y)) (y.ext (lead x y))

theorem label_self (tab : ℕ → ℕ → ℕ) (x : TreeNode n) : label tab x x = 0 := by
  simp [label]

theorem IsLead.label_eq (h : IsLead x y i) (tab : ℕ → ℕ → ℕ) :
    label tab x y = tab (x.ext i) (y.ext i) := by
  simp only [label, h.ne, ↓reduceIte, h.lead_eq]

end TreeNode

namespace CycleCode

variable {C : CycleCode} {n : ℕ} {tab : ℕ → ℕ → ℕ}

/-- An atom `a` labels a pair that starts at the digit `0` of a node: the other node has another
digit there, or ends there. -/
def NodeOut₀ (n : ℕ) (tab : ℕ → ℕ → ℕ) (a : ℕ) : Prop := ∃ v < n + 1, v ≠ 0 ∧ tab 0 v = a

/-- An atom `a` labels a pair that starts at a node `x` and whose other node branches off below
the index where the two nodes of some pair differ: at a digit `0` of `x`, or at its level. -/
def NodeOut (n : ℕ) (tab : ℕ → ℕ → ℕ) (a : ℕ) : Prop :=
  NodeOut₀ n tab a ∨ ∃ v < n, tab n v = a

/-- The same for the pairs that end at a node. -/
def NodeIn (n : ℕ) (tab : ℕ → ℕ → ℕ) (b : ℕ) : Prop :=
  (∃ v < n + 1, v ≠ 0 ∧ tab v 0 = b) ∨ ∃ v < n, tab v n = b

/-- The conditions on a table of the atoms of the pairs of distinct extended digits, which are
the digits below `n` and `n` itself, under which the first differing extended digits of two nodes
label a network. -/
def IsNodeTable (C : CycleCode) (n : ℕ) (tab : ℕ → ℕ → ℕ) : Prop :=
  0 < n ∧
  (∀ u < n + 1, ∀ w < n + 1, u = w ∨
    tab u w ≠ 0 ∧ tab u w < C.k ∧ tab w u = C.conv (tab u w)) ∧
  (∀ u < n + 1, ∀ v < n + 1, ∀ w < n + 1, u = v ∨ v = w ∨ u = w ∨
    C.cyc (tab u v) (tab v w) (tab u w) = true) ∧
  (∀ u < n + 1, ∀ v < n, ∀ p < n + 1, ∀ q < n + 1, u = v ∨ p = q ∨
    C.cyc (tab u v) (tab p q) (tab u v) = true) ∧
  (∀ v < n, ∀ w < n + 1, ∀ p < n + 1, ∀ q < n + 1, v = w ∨ p = q ∨
    C.cyc (tab p q) (tab v w) (tab v w) = true) ∧
  (∀ u < n, ∀ v < n + 1, ∀ p < n + 1, ∀ q < n + 1, u = v ∨ p = q ∨
    C.cyc (tab u v) (C.conv (tab u v)) (tab p q) = true) ∧
  (∀ a < C.k, a = 0 ∨ NodeOut n tab a) ∧
  ∀ u < n + 1, ∀ w < n + 1, ∀ a < C.k, ∀ b < C.k, u = w ∨ a = 0 ∨ b = 0 ∨
    C.cyc a b (tab u w) = false ∨
    (∃ v < n + 1, v ≠ u ∧ v ≠ w ∧ tab u v = a ∧ tab v w = b) ∨
    (u < n ∧ b = tab u w ∧ NodeOut n tab a) ∨
    (w < n ∧ a = tab u w ∧ NodeIn n tab b) ∨
    (b = C.conv a ∧ NodeOut₀ n tab a)

instance (n : ℕ) (tab : ℕ → ℕ → ℕ) (a : ℕ) : Decidable (NodeOut₀ n tab a) := by
  unfold NodeOut₀
  infer_instance

instance (n : ℕ) (tab : ℕ → ℕ → ℕ) (a : ℕ) : Decidable (NodeOut n tab a) := by
  unfold NodeOut
  infer_instance

instance (n : ℕ) (tab : ℕ → ℕ → ℕ) (a : ℕ) : Decidable (NodeIn n tab a) := by
  unfold NodeIn
  infer_instance

instance (C : CycleCode) (n : ℕ) (tab : ℕ → ℕ → ℕ) : Decidable (IsNodeTable C n tab) := by
  unfold IsNodeTable
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals first
    | infer_instance
    | exact @Nat.decidableBallLT _ _ fun _ _ => @Nat.decidableBallLT _ _ fun _ _ =>
        @Nat.decidableBallLT _ _ fun _ _ => @Nat.decidableBallLT _ _ fun _ _ =>
          @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ <|
          @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ <|
          @instDecidableOr _ _ _ inferInstance

open TreeNode in
/-- The representation of a tree of tables on its nodes. -/
noncomputable def nodeRep (hC : C.Lawful) (h : IsNodeTable C n tab) : C.Rep (TreeNode n) where
  L := label tab
  lt x y := by
    by_cases hxy : x = y
    · rw [hxy, label_self]
      exact hC.pos
    · have hl := isLead_lead hxy
      rw [hl.label_eq]
      exact ((h.2.1 _ (Nat.lt_succ_of_le (x.ext_le _)) _
        (Nat.lt_succ_of_le (y.ext_le _))).resolve_left hl.1).2.1
  eq_zero_iff x y := by
    refine ⟨fun h0 => ?_, fun hxy => by rw [hxy, label_self]⟩
    by_contra hxy
    have hl := isLead_lead hxy
    rw [hl.label_eq] at h0
    exact ((h.2.1 _ (Nat.lt_succ_of_le (x.ext_le _)) _
      (Nat.lt_succ_of_le (y.ext_le _))).resolve_left hl.1).1 h0
  cyc x y z := by
    obtain ⟨-, hlab, htri, hc₁, hc₂, hc₄, -, -⟩ := h
    have le (u : TreeNode n) (i : ℚ) : u.ext i < n + 1 := Nat.lt_succ_of_le (u.ext_le i)
    have lab {u v : TreeNode n} {i : ℚ} (hl : IsLead u v i) :=
      (hlab _ (le u i) _ (le v i)).resolve_left hl.1
    have lt (u v : TreeNode n) : label tab u v < C.k := by
      by_cases huv : u = v
      · rw [huv, label_self]
        exact hC.pos
      · have hl := isLead_lead huv
        rw [hl.label_eq]
        exact (lab hl).2.1
    -- a node that differs from another one at a later index has a digit at the earlier index
    have digit {u v : TreeNode n} {i j : ℚ} (hl : IsLead u v j) (hij : i < j) : u.ext i < n :=
      ext_lt_iff.mpr (hij.trans_le hl.le_left)
    by_cases hxz : x = z
    · rw [hxz, label_self]
      exact (hC.cyc_zero_left (lt _ _) (lt _ _)).mpr rfl
    by_cases hzy : z = y
    · rw [hzy, label_self]
      exact (hC.cyc_zero_right (lt _ _) (lt _ _)).mpr rfl
    have h₁ := isLead_lead hxz
    have h₂ := isLead_lead hzy
    rw [h₁.label_eq, h₂.label_eq]
    rcases lt_trichotomy (lead x z) (lead z y) with hlt | heq | hgt
    · -- `x` and `y` first differ where `x` and `z` do
      have hzy' : z.ext (lead x z) = y.ext (lead x z) := h₂.2 _ hlt
      have hl : IsLead x y (lead x z) :=
        ⟨hzy' ▸ h₁.1, fun j hj => (h₁.2 j hj).trans (h₂.2 j (hj.trans hlt))⟩
      rw [hl.label_eq, ← hzy']
      exact (hc₁ _ (le x _) _ (digit h₂ hlt) _ (le z _) _ (le y _)).resolve_left h₁.1
        |>.resolve_left h₂.1
    · rw [← heq] at h₂ ⊢
      by_cases hd : x.ext (lead x z) = y.ext (lead x z)
      · -- the digits of `x` and `y` agree there: the two atoms are converses
        rw [← hd, (lab h₁).2.2]
        by_cases hxy : x = y
        · have h0 : label tab x y = 0 := by rw [hxy, label_self]
          rw [h0]
          exact (hC.cyc_zero (lab h₁).2.1 (hC.conv_lt (lab h₁).2.1)).mpr rfl
        · have hl := isLead_lead hxy
          rw [hl.label_eq]
          -- `x` and `y` differ later, so `x` has a digit at this index
          have hlt : lead x z < lead x y := by
            by_contra hle
            rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq'
            · exact hl.1 ((h₁.2 _ hlt).trans (h₂.2 _ hlt))
            · exact hl.1 (by rw [heq']; exact hd)
          exact (hc₄ _ (digit hl hlt) _ (le z _) _ (le x _) _ (le y _)).resolve_left h₁.1
            |>.resolve_left hl.1
      · -- three distinct extended digits
        have hl : IsLead x y (lead x z) := ⟨hd, fun j hj => (h₁.2 j hj).trans (h₂.2 j hj)⟩
        rw [hl.label_eq]
        exact (htri _ (le x _) _ (le z _) _ (le y _)).resolve_left h₁.1
          |>.resolve_left h₂.1 |>.resolve_left hd
    · -- `x` and `y` first differ where `z` and `y` do
      have hxz' : x.ext (lead z y) = z.ext (lead z y) := h₁.2 _ hgt
      have hl : IsLead x y (lead z y) :=
        ⟨hxz' ▸ h₂.1, fun j hj => (h₁.2 j (hj.trans hgt)).trans (h₂.2 j hj)⟩
      rw [hl.label_eq, hxz']
      exact (hc₂ _ (digit h₁.symm hgt) _ (le y _) _ (le x _) _ (le z _)).resolve_left h₂.1
        |>.resolve_left h₁.1
  wit x y a b ha hb hcyc := by
    obtain ⟨hn, hlab, -, -, -, -, hout, hwit⟩ := h
    have le (u : TreeNode n) (i : ℚ) : u.ext i < n + 1 := Nat.lt_succ_of_le (u.ext_le i)
    have lt (u v : TreeNode n) : label tab u v < C.k := by
      by_cases huv : u = v
      · rw [huv, label_self]
        exact hC.pos
      · have hl := isLead_lead huv
        rw [hl.label_eq]
        exact ((hlab _ (le u _) _ (le v _)).resolve_left hl.1).2.1
    -- a new node that starts a pair labelled `c` at `u`, below a given index
    have out (u : TreeNode n) (i : ℚ) (hi : i < u.L) {c : ℕ} (hc : NodeOut n tab c) :
        ∃ j v, i < j ∧ j ≤ u.L ∧ v ≤ n ∧ u.ext j ≠ v ∧ tab (u.ext j) v = c := by
      rcases hc with ⟨v, hv, hv0, hvc⟩ | ⟨v, hv, hvc⟩
      · obtain ⟨j, hij, hjL, hj0⟩ := u.exists_between_eq_zero hi
        exact ⟨j, v, hij, hjL.le, Nat.le_of_lt_succ hv, by rw [ext_of_lt hjL, hj0]; exact hv0.symm,
          by rw [ext_of_lt hjL, hj0, hvc]⟩
      · exact ⟨u.L, v, hi, le_rfl, hv.le, by rw [ext_of_le le_rfl]; exact hv.ne',
          by rw [ext_of_le le_rfl, hvc]⟩
    by_cases ha0 : a = 0
    · subst ha0
      exact ⟨x, label_self _ _, (hC.cyc_zero_left hb (lt _ _)).mp hcyc⟩
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨y, (hC.cyc_zero_right ha (lt _ _)).mp hcyc, label_self _ _⟩
    by_cases hxy : x = y
    · -- a new node below or beside `x`
      subst hxy
      rw [label_self] at hcyc
      obtain rfl := (hC.cyc_zero ha hb).mp hcyc
      obtain ⟨j, v, -, hjL, hv, hne, hc⟩ :=
        out x (x.L - 1) (by linarith) ((hout a ha).resolve_left ha0)
      have hl := x.isLead_point hv hjL hne
      refine ⟨x.point j v, ?_, ?_⟩
      · rw [hl.label_eq, point_ext_self x j hv, hc]
      · rw [hl.symm.label_eq, point_ext_self x j hv,
          ((hlab _ (le x j) _ (Nat.lt_succ_of_le hv)).resolve_left hne).2.2, hc]
    have hl := isLead_lead hxy
    rw [hl.label_eq] at hcyc
    rcases (hwit _ (le x _) _ (le y _) a ha b hb).resolve_left hl.1 |>.resolve_left ha0
      |>.resolve_left hb0 with hf | ⟨v, hv, hvu, hvw, hva, hvb⟩ | ⟨hu, hbc, hoa⟩ | ⟨hw, hac, hib⟩ |
        ⟨hba, hoa⟩
    · exact absurd hcyc (by simp [hf])
    · -- a new node with another extended digit at the index
      have hv' := Nat.le_of_lt_succ hv
      have hl' := x.isLead_point hv' hl.le_left (Ne.symm hvu)
      refine ⟨x.point (lead x y) v, ?_, ?_⟩
      · rw [hl'.label_eq, point_ext_self x _ hv', hva]
      · have hlz : IsLead (x.point (lead x y) v) y (lead x y) :=
          ⟨by rw [point_ext_self x _ hv']; exact hvw,
            fun j hj => (point_ext_of_lt x v hl.le_left hj).trans (hl.2 j hj)⟩
        rw [hlz.label_eq, point_ext_self x _ hv', hvb]
    · -- a new node that leaves the branch of `x` after the index
      obtain ⟨j, v, hij, hjL, hv, hne, hc⟩ := out x (lead x y) (ext_lt_iff.mp hu) hoa
      have hl' := x.isLead_point hv hjL hne
      refine ⟨x.point j v, ?_, ?_⟩
      · rw [hl'.label_eq, point_ext_self x j hv, hc]
      · have hlz : IsLead (x.point j v) y (lead x y) :=
          ⟨by rw [point_ext_of_lt x v hjL hij]; exact hl.1,
            fun k hk => (point_ext_of_lt x v hjL (hk.trans hij)).trans (hl.2 k hk)⟩
        rw [hlz.label_eq, point_ext_of_lt x v hjL hij, hbc]
    · -- a new node that leaves the branch of `y` after the index
      have hib' : NodeOut n tab (C.conv b) := by
        rcases hib with ⟨v, hv, hv0, hvb⟩ | ⟨v, hv, hvb⟩
        · exact Or.inl ⟨v, hv, hv0, by
            rw [← hvb, ((hlab _ hv 0 (Nat.succ_pos n)).resolve_left hv0).2.2]⟩
        · exact Or.inr ⟨v, hv, by
            rw [← hvb, ((hlab _ (Nat.lt_succ_of_lt hv) n (Nat.lt_succ_self n)).resolve_left
              hv.ne).2.2]⟩
      obtain ⟨j, v, hij, hjL, hv, hne, hc⟩ := out y (lead x y) (ext_lt_iff.mp hw) hib'
      have hl' := y.isLead_point hv hjL hne
      refine ⟨y.point j v, ?_, ?_⟩
      · have hlz : IsLead x (y.point j v) (lead x y) :=
          ⟨by rw [point_ext_of_lt y v hjL hij]; exact hl.1,
            fun k hk => (hl.2 k hk).trans (point_ext_of_lt y v hjL (hk.trans hij)).symm⟩
        rw [hlz.label_eq, point_ext_of_lt y v hjL hij, hac]
      · rw [hl'.symm.label_eq, point_ext_self y j hv,
          ((hlab _ (le y j) _ (Nat.lt_succ_of_le hv)).resolve_left hne).2.2, hc, hC.conv_conv hb]
    · -- a new node that leaves the common branch of `x` and `y` before the index
      obtain ⟨v, hv, hv0, hva⟩ := hoa
      have hv' := Nat.le_of_lt_succ hv
      obtain ⟨j, -, hji, hj0⟩ := x.exists_between_eq_zero (sub_one_lt (lead x y))
      have hjL : j < x.L := hji.trans_le hl.le_left
      have hxj : x.ext j = 0 := by rw [ext_of_lt hjL, hj0]
      have hl' := x.isLead_point hv' hjL.le (by rw [hxj]; exact hv0.symm)
      refine ⟨x.point j v, ?_, ?_⟩
      · rw [hl'.label_eq, point_ext_self x j hv', hxj, hva]
      · have hyj : y.ext j = 0 := (hl.2 j hji).symm.trans hxj
        have hlz : IsLead (x.point j v) y j :=
          ⟨by rw [point_ext_self x j hv', hyj]; exact hv0,
            fun k hk => (point_ext_of_lt x v hjL.le hk).trans (hl.2 k (hk.trans hji))⟩
        rw [hlz.label_eq, point_ext_self x j hv', hyj,
          ((hlab 0 (Nat.succ_pos n) _ hv).resolve_left hv0.symm).2.2, hva, hba]

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when there is a table, given by its rows
with the row and the column of the end of a node last, that satisfies
`CycleCode.IsNodeTable`. -/
theorem representable_of_nodeTable {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (t : List (List ℕ))
    (h : decide (CycleCode.IsNodeTable (cycleCode g) (t.length - 1)
      (fun d e => (t.getD d []).getD e 0)) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  have h := of_decide_eq_true h
  exact (cycleCodeSound g).representable_iff.mpr
    ⟨TreeNode (t.length - 1),
      ⟨⟨fun _ => 0, 0, fun _ => h.1, by simp [Function.support], fun _ _ => rfl⟩⟩,
      ⟨CycleCode.nodeRep (cycleCodeSound g).lawful h⟩⟩

end IntegralAtom

end Cslib.RelationAlgebra
