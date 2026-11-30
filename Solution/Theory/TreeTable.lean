/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.CycleCode
public import Mathlib.Order.Int.LeastGreatest

/-!
# Representations from trees of tables

The points of the representations in this file are the sequences of digits, indexed by the
integers, with finite support. Two distinct points first differ at some index, and the atom that
labels the pair is the entry of a table `tab` at their digits at that index. The points are the
branches of a tree, and the table labels the pairs of children of a node.

The digits are the elements of a type that satisfy a predicate `P`, and the conditions on the
table under which this is a network are `CycleCode.IsTreeTableOn`, with the representation
`CycleCode.treeRepOn`. For the digits below a number `n` this generalizes the valuation colourings
of `Solution.Theory.Valuation`, where the digits are the integers modulo `p` and the entry of the
table depends on the difference of the two digits. The conditions are then finite,
`CycleCode.IsTreeTable`, which is decidable, and the main result is
`IntegralAtom.representable_of_treeTable`. `Solution.Theory.CircleTable` uses infinitely many
digits.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

/-- The sequences of digits that satisfy `P`, indexed by the integers, with finite support. -/
def TreeSeq {D : Type} [Zero D] (P : D → Prop) : Type :=
  {f : ℤ → D // (∀ i, P (f i)) ∧ ∃ N M : ℤ, ∀ i, i < N ∨ M < i → f i = 0}

namespace TreeSeq

variable {D : Type} [Zero D] {P : D → Prop} {x y z : TreeSeq P} {i j : ℤ}

/-- `i` is the first index at which `x` and `y` differ. -/
def IsLead (x y : TreeSeq P) (i : ℤ) : Prop := x.val i ≠ y.val i ∧ ∀ j < i, x.val j = y.val j

theorem IsLead.ne (h : IsLead x y i) : x ≠ y := fun hxy => h.1 (hxy ▸ rfl)

theorem IsLead.symm (h : IsLead x y i) : IsLead y x i :=
  ⟨h.1.symm, fun j hj => (h.2 j hj).symm⟩

theorem IsLead.unique (h : IsLead x y i) (h' : IsLead x y j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact absurd (h'.2 i hlt) h.1
  · rfl
  · exact absurd (h.2 j hlt) h'.1

theorem exists_isLead (h : x ≠ y) : ∃ i, IsLead x y i := by
  obtain ⟨Nx, _, hx⟩ := x.property.2
  obtain ⟨Ny, _, hy⟩ := y.property.2
  have hne : ∃ i, x.val i ≠ y.val i := by
    by_contra hall
    exact h (Subtype.ext (funext fun i => not_not.mp fun hi => hall ⟨i, hi⟩))
  classical
  obtain ⟨i, hi, hmin⟩ := Int.exists_least_of_bdd (P := fun i => x.val i ≠ y.val i)
    ⟨min Nx Ny, fun i hi => by
      by_contra hlt
      have hlt := not_le.mp hlt
      exact hi (by
        rw [hx i (Or.inl (hlt.trans_le (min_le_left _ _))),
          hy i (Or.inl (hlt.trans_le (min_le_right _ _)))])⟩
    hne
  exact ⟨i, hi, fun j hj => not_not.mp fun hj' => absurd (hmin j hj') (not_le.mpr hj)⟩

/-- The first index at which `x` and `y` differ. -/
noncomputable def lead (x y : TreeSeq P) : ℤ :=
  open Classical in if h : x = y then 0 else (exists_isLead h).choose

theorem isLead_lead (h : x ≠ y) : IsLead x y (lead x y) := by
  simp only [lead, h, ↓reduceDIte]
  exact (exists_isLead h).choose_spec

theorem IsLead.lead_eq (h : IsLead x y i) : lead x y = i := (isLead_lead h.ne).unique h

/-- The sequence `x` with its digit at `i` replaced by `d`. -/
def set (x : TreeSeq P) (i : ℤ) (d : D) (hd : P d) : TreeSeq P :=
  ⟨fun j => if j = i then d else x.val j, fun j => by
    by_cases hj : j = i
    · simp only [hj, ↓reduceIte]
      exact hd
    · simp only [hj, ↓reduceIte]
      exact x.property.1 j, by
    obtain ⟨N, M, h⟩ := x.property.2
    refine ⟨min N i, max M i, fun j hj => ?_⟩
    have hji : j ≠ i := by
      rcases hj with hj | hj
      · exact (hj.trans_le (min_le_right _ _)).ne
      · exact ((le_max_right _ _).trans_lt hj).ne'
    simp only [hji, ↓reduceIte]
    exact h j (hj.imp (fun h => h.trans_le (min_le_left _ _))
      (fun h => (le_max_left _ _).trans_lt h))⟩

theorem set_val_self (x : TreeSeq P) (i : ℤ) {d : D} (hd : P d) : (x.set i d hd).val i = d := by
  simp [set]

theorem set_val_of_ne (x : TreeSeq P) {d : D} (hd : P d) (h : j ≠ i) :
    (x.set i d hd).val j = x.val j := by
  simp [set, h]

theorem isLead_set (x : TreeSeq P) {d : D} (hd : P d) (h : x.val i ≠ d) :
    IsLead x (x.set i d hd) i :=
  ⟨by rwa [set_val_self], fun j hj => (set_val_of_ne x hd hj.ne).symm⟩

/-- Every sequence vanishes at some index above a given one. -/
theorem exists_gt_eq_zero (x : TreeSeq P) (i : ℤ) : ∃ m, i < m ∧ x.val m = 0 := by
  obtain ⟨_, M, h⟩ := x.property.2
  exact ⟨max i M + 1, by omega, h _ (Or.inr (by omega))⟩

/-- Every sequence vanishes at some index below a given one. -/
theorem exists_lt_eq_zero (x : TreeSeq P) (i : ℤ) : ∃ m, m < i ∧ x.val m = 0 := by
  obtain ⟨N, _, h⟩ := x.property.2
  exact ⟨min i N - 1, by omega, h _ (Or.inl (by omega))⟩

/-- The label of a pair of sequences: `0` for a pair of equal sequences, and otherwise the entry
of the table at their digits at the first index at which they differ. -/
noncomputable def label (tab : D → D → ℕ) (x y : TreeSeq P) : ℕ :=
  open Classical in if x = y then 0 else tab (x.val (lead x y)) (y.val (lead x y))

theorem label_self (tab : D → D → ℕ) (x : TreeSeq P) : label tab x x = 0 := by
  simp [label]

theorem IsLead.label_eq (h : IsLead x y i) (tab : D → D → ℕ) :
    label tab x y = tab (x.val i) (y.val i) := by
  simp only [label, h.ne, ↓reduceIte, h.lead_eq]

end TreeSeq

namespace CycleCode

variable {C : CycleCode} {D : Type} [Zero D] {P : D → Prop} {tab : D → D → ℕ}

/-- The conditions on a table of the atoms of the pairs of distinct digits that satisfy `P` under
which the first differing digits of two sequences label a network: the table is a consistent
network on the digits; atoms at different indices are compatible; every atom labels a pair that
starts at the digit `0`; and a cycle on the atom of a pair of digits is witnessed by a third
digit, unless one of its two other atoms is the atom of the pair or they are converses, in which
case it is witnessed at another index. -/
def IsTreeTableOn (C : CycleCode) (P : D → Prop) (tab : D → D → ℕ) : Prop :=
  P 0 ∧
  (∀ d, P d → ∀ e, P e → d = e ∨
    tab d e ≠ 0 ∧ tab d e < C.k ∧ tab e d = C.conv (tab d e)) ∧
  (∀ d, P d → ∀ e, P e → ∀ g, P g → d = e ∨ g = d ∨ g = e ∨
    C.cyc (tab d g) (tab g e) (tab d e) = true) ∧
  (∀ d, P d → ∀ e, P e → ∀ d', P d' → ∀ e', P e' → d = e ∨ d' = e' ∨
    C.cyc (tab d e) (tab d' e') (tab d e) = true ∧
    C.cyc (tab d e) (tab d' e') (tab d' e') = true ∧
    C.cyc (tab d e) (C.conv (tab d e)) (tab d' e') = true) ∧
  (∀ a < C.k, a = 0 ∨ ∃ e, P e ∧ e ≠ 0 ∧ tab 0 e = a) ∧
  ∀ d, P d → ∀ e, P e → ∀ a < C.k, ∀ b < C.k, d = e ∨ a = 0 ∨ b = 0 ∨
    C.cyc a b (tab d e) = false ∨ a = tab d e ∨ b = tab d e ∨ b = C.conv a ∨
    ∃ g, P g ∧ g ≠ d ∧ g ≠ e ∧ tab d g = a ∧ tab g e = b

/-- The conditions of `IsTreeTableOn` for the digits below `n`, which are finite. -/
def IsTreeTable (C : CycleCode) (n : ℕ) (tab : ℕ → ℕ → ℕ) : Prop :=
  0 < n ∧
  (∀ d < n, ∀ e < n, d = e ∨
    tab d e ≠ 0 ∧ tab d e < C.k ∧ tab e d = C.conv (tab d e)) ∧
  (∀ d < n, ∀ e < n, ∀ g < n, d = e ∨ g = d ∨ g = e ∨
    C.cyc (tab d g) (tab g e) (tab d e) = true) ∧
  (∀ d < n, ∀ e < n, ∀ d' < n, ∀ e' < n, d = e ∨ d' = e' ∨
    C.cyc (tab d e) (tab d' e') (tab d e) = true ∧
    C.cyc (tab d e) (tab d' e') (tab d' e') = true ∧
    C.cyc (tab d e) (C.conv (tab d e)) (tab d' e') = true) ∧
  (∀ a < C.k, a = 0 ∨ ∃ e < n, e ≠ 0 ∧ tab 0 e = a) ∧
  ∀ d < n, ∀ e < n, ∀ a < C.k, ∀ b < C.k, d = e ∨ a = 0 ∨ b = 0 ∨
    C.cyc a b (tab d e) = false ∨ a = tab d e ∨ b = tab d e ∨ b = C.conv a ∨
    ∃ g < n, g ≠ d ∧ g ≠ e ∧ tab d g = a ∧ tab g e = b

theorem IsTreeTable.on {n : ℕ} {tab : ℕ → ℕ → ℕ} (h : IsTreeTable C n tab) :
    IsTreeTableOn C (fun d => d < n) tab := h

instance (C : CycleCode) (n : ℕ) (tab : ℕ → ℕ → ℕ) : Decidable (IsTreeTable C n tab) := by
  unfold IsTreeTable
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals first
    | infer_instance
    | exact @Nat.decidableBallLT _ _ fun d _ => @Nat.decidableBallLT _ _ fun e _ => inferInstance
    | exact @Nat.decidableBallLT _ _ fun d _ => @Nat.decidableBallLT _ _ fun e _ =>
        @Nat.decidableBallLT _ _ fun a _ => @Nat.decidableBallLT _ _ fun b _ =>
          @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ <|
          @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ <|
          @instDecidableOr _ _ _ inferInstance

open TreeSeq in
/-- The representation of a tree of tables on the sequences of digits. -/
noncomputable def treeRepOn (hC : C.Lawful) (h : IsTreeTableOn C P tab) : C.Rep (TreeSeq P) where
  L := label tab
  lt x y := by
    by_cases hxy : x = y
    · rw [hxy, label_self]
      exact hC.pos
    · have hl := isLead_lead hxy
      rw [hl.label_eq]
      exact ((h.2.1 _ (x.property.1 _) _ (y.property.1 _)).resolve_left hl.1).2.1
  eq_zero_iff x y := by
    refine ⟨fun h0 => ?_, fun hxy => by rw [hxy, label_self]⟩
    by_contra hxy
    have hl := isLead_lead hxy
    rw [hl.label_eq] at h0
    exact ((h.2.1 _ (x.property.1 _) _ (y.property.1 _)).resolve_left hl.1).1 h0
  cyc x y z := by
    obtain ⟨-, hlab, htri, hcross, -, -⟩ := h
    have lt (u v : TreeSeq P) : label tab u v < C.k := by
      by_cases huv : u = v
      · rw [huv, label_self]
        exact hC.pos
      · have hl := isLead_lead huv
        rw [hl.label_eq]
        exact ((hlab _ (u.property.1 _) _ (v.property.1 _)).resolve_left hl.1).2.1
    have conv {u v : TreeSeq P} {i : ℤ} (hl : IsLead u v i) :
        tab (v.val i) (u.val i) = C.conv (tab (u.val i) (v.val i)) :=
      ((hlab _ (u.property.1 _) _ (v.property.1 _)).resolve_left hl.1).2.2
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
      have hzy' : z.val (lead x z) = y.val (lead x z) := h₂.2 _ hlt
      have hl : IsLead x y (lead x z) :=
        ⟨hzy' ▸ h₁.1, fun j hj => (h₁.2 j hj).trans (h₂.2 j (hj.trans hlt))⟩
      rw [hl.label_eq, ← hzy']
      exact ((hcross _ (x.property.1 _) _ (z.property.1 _) _ (z.property.1 _) _
        (y.property.1 _)).resolve_left h₁.1 |>.resolve_left h₂.1).1
    · rw [← heq] at h₂ ⊢
      by_cases hd : x.val (lead x z) = y.val (lead x z)
      · -- the digits of `x` and `y` agree there: the two atoms are converses
        rw [← hd, conv h₁]
        by_cases hxy : x = y
        · have h0 : label tab x y = 0 := by rw [hxy, label_self]
          rw [h0]
          exact (hC.cyc_zero (((hlab _ (x.property.1 _) _ (z.property.1 _)).resolve_left
            h₁.1).2.1) (hC.conv_lt ((hlab _ (x.property.1 _) _
            (z.property.1 _)).resolve_left h₁.1).2.1)).mpr rfl
        · have hl := isLead_lead hxy
          rw [hl.label_eq]
          exact ((hcross _ (x.property.1 _) _ (z.property.1 _) _ (x.property.1 _) _
            (y.property.1 _)).resolve_left h₁.1 |>.resolve_left hl.1).2.2
      · -- three distinct digits
        have hl : IsLead x y (lead x z) := ⟨hd, fun j hj => (h₁.2 j hj).trans (h₂.2 j hj)⟩
        rw [hl.label_eq]
        exact (htri _ (x.property.1 _) _ (y.property.1 _) _ (z.property.1 _)).resolve_left hd
          |>.resolve_left h₁.1.symm |>.resolve_left h₂.1
    · -- `x` and `y` first differ where `z` and `y` do
      have hxz' : x.val (lead z y) = z.val (lead z y) := h₁.2 _ hgt
      have hl : IsLead x y (lead z y) :=
        ⟨hxz' ▸ h₂.1, fun j hj => (h₁.2 j (hj.trans hgt)).trans (h₂.2 j hj)⟩
      rw [hl.label_eq, hxz']
      exact ((hcross _ (x.property.1 _) _ (z.property.1 _) _ (z.property.1 _) _
        (y.property.1 _)).resolve_left h₁.1 |>.resolve_left h₂.1).2.1
  wit x y a b ha hb hcyc := by
    obtain ⟨hn, hlab, -, -, hout, hwit⟩ := h
    have lt (u v : TreeSeq P) : label tab u v < C.k := by
      by_cases huv : u = v
      · rw [huv, label_self]
        exact hC.pos
      · have hl := isLead_lead huv
        rw [hl.label_eq]
        exact ((hlab _ (u.property.1 _) _ (v.property.1 _)).resolve_left hl.1).2.1
    -- a digit `e` with a given atom on the pair `(0, e)`, and the converse on `(e, 0)`
    have out {c : ℕ} (hc : c < C.k) (hc0 : c ≠ 0) :
        ∃ e, ∃ he : P e, e ≠ 0 ∧ tab 0 e = c ∧ tab e 0 = C.conv c := by
      obtain ⟨e, he, he0, hce⟩ := (hout c hc).resolve_left hc0
      exact ⟨e, he, he0, hce, hce ▸ ((hlab 0 hn e he).resolve_left (Ne.symm he0)).2.2⟩
    by_cases ha0 : a = 0
    · subst ha0
      exact ⟨x, label_self _ _, (hC.cyc_zero_left hb (lt _ _)).mp hcyc⟩
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨y, (hC.cyc_zero_right ha (lt _ _)).mp hcyc, label_self _ _⟩
    by_cases hxy : x = y
    · -- a new sequence that differs from `x` beyond its support
      subst hxy
      rw [label_self] at hcyc
      obtain rfl := (hC.cyc_zero ha hb).mp hcyc
      obtain ⟨e, he, he0, hae, hea⟩ := out ha ha0
      obtain ⟨m, -, hm⟩ := x.exists_gt_eq_zero 0
      have hl := x.isLead_set (i := m) he (by rw [hm]; exact Ne.symm he0)
      refine ⟨x.set m e he, ?_, ?_⟩
      · rw [hl.label_eq, set_val_self, hm, hae]
      · rw [hl.symm.label_eq, set_val_self, hm, hea]
    have hl := isLead_lead hxy
    rw [hl.label_eq] at hcyc
    have hd := x.property.1 (lead x y)
    have he := y.property.1 (lead x y)
    rcases (hwit _ hd _ he a ha b hb).resolve_left hl.1 |>.resolve_left ha0 |>.resolve_left hb0
      with hf | hac | hbc | hba | ⟨g, hg, hgd, hge, hga, hgb⟩
    · exact absurd hcyc (by simp [hf])
    · -- a new sequence that differs from `y` beyond its support and beyond the index
      have hcb : C.conv b < C.k := hC.conv_lt hb
      have hcb0 : C.conv b ≠ 0 := fun h0 => hb0 (by
        have := hC.conv_conv hb
        rw [h0] at this
        have hz : C.conv 0 = 0 := ((hC.cyc_zero hC.pos hC.pos).mp
          ((hC.cyc_zero_left hC.pos hC.pos).mpr rfl)).symm
        rw [hz] at this
        exact this.symm)
      obtain ⟨e, he', he0, -, hea⟩ := out hcb hcb0
      rw [hC.conv_conv hb] at hea
      obtain ⟨m, hm, hm0⟩ := y.exists_gt_eq_zero (lead x y)
      have hl' := y.isLead_set (i := m) he' (by rw [hm0]; exact Ne.symm he0)
      refine ⟨y.set m e he', ?_, ?_⟩
      · have hlz : IsLead x (y.set m e he') (lead x y) :=
          ⟨by rw [set_val_of_ne y he' hm.ne]; exact hl.1,
            fun j hj => by rw [set_val_of_ne y he' (hj.trans hm).ne]; exact hl.2 j hj⟩
        rw [hlz.label_eq, set_val_of_ne y he' hm.ne, hac]
      · rw [hl'.symm.label_eq, set_val_self, hm0, hea]
    · -- a new sequence that differs from `x` beyond its support and beyond the index
      obtain ⟨e, he', he0, hae, -⟩ := out ha ha0
      obtain ⟨m, hm, hm0⟩ := x.exists_gt_eq_zero (lead x y)
      have hl' := x.isLead_set (i := m) he' (by rw [hm0]; exact Ne.symm he0)
      refine ⟨x.set m e he', ?_, ?_⟩
      · rw [hl'.label_eq, set_val_self, hm0, hae]
      · have hlz : IsLead (x.set m e he') y (lead x y) :=
          ⟨by rw [set_val_of_ne x he' hm.ne]; exact hl.1,
            fun j hj => by rw [set_val_of_ne x he' (hj.trans hm).ne]; exact hl.2 j hj⟩
        rw [hlz.label_eq, set_val_of_ne x he' hm.ne, hbc]
    · -- a new sequence that differs from `x` and from `y` before the index
      obtain ⟨e, he', he0, hae, hea⟩ := out ha ha0
      obtain ⟨m, hm, hm0⟩ := x.exists_lt_eq_zero (lead x y)
      have hym : y.val m = 0 := (hl.2 m hm).symm.trans hm0
      have hl' := x.isLead_set (i := m) he' (by rw [hm0]; exact Ne.symm he0)
      refine ⟨x.set m e he', ?_, ?_⟩
      · rw [hl'.label_eq, set_val_self, hm0, hae]
      · have hlz : IsLead (x.set m e he') y m :=
          ⟨by rw [set_val_self, hym]; exact he0,
            fun j hj => by rw [set_val_of_ne x he' hj.ne]; exact hl.2 j (hj.trans hm)⟩
        rw [hlz.label_eq, set_val_self, hym, hea, hba]
    · -- a new sequence with another digit at the index
      have hl' := x.isLead_set (i := lead x y) hg (Ne.symm hgd)
      refine ⟨x.set (lead x y) g hg, ?_, ?_⟩
      · rw [hl'.label_eq, set_val_self, hga]
      · have hlz : IsLead (x.set (lead x y) g hg) y (lead x y) :=
          ⟨by rw [set_val_self]; exact hge,
            fun j hj => by rw [set_val_of_ne x hg hj.ne]; exact hl.2 j hj⟩
        rw [hlz.label_eq, set_val_self, hgb]

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when there is a table, given by its rows,
that satisfies `CycleCode.IsTreeTable`. -/
theorem representable_of_treeTable {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (t : List (List ℕ))
    (h : decide (CycleCode.IsTreeTable (cycleCode g) t.length
      (fun d e => (t.getD d []).getD e 0)) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  have h := of_decide_eq_true h
  exact (cycleCodeSound g).representable_iff.mpr
    ⟨TreeSeq fun d => d < t.length, ⟨⟨fun _ => 0, fun _ => h.1, 0, 0, fun _ _ => rfl⟩⟩,
      ⟨CycleCode.treeRepOn (cycleCodeSound g).lawful h.on⟩⟩

end IntegralAtom

end Cslib.RelationAlgebra
