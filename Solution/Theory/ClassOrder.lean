/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.CycleCode
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-!
# Representations on dense linear orders divided into classes

The points of the representations in this file are the points of a dense linear order without
end points, divided into `m` classes, each of which is dense in the order: between two points
there is a point of every class. The atom of two points `x < y` depends only on the classes `i`
of `x` and `j` of `y`, through a matrix: it is the entry `M i j`, and the atom of `y` and `x` is
its converse. The order is a subset of the real numbers: the point `(i, q)` of the class `i` with
the rational number `q` is at `q + i * √2`, and these positions are distinct.

The witnesses of a cycle on a pair `x < y` are below `x`, between `x` and `y` or above `y`, in
any class. So whether this is a network is a finite condition on the matrix,
`CycleCode.IsClassOrder`, which is decidable: the entries are diversity atoms; the triangles of
the three shapes are cycles; every atom labels a pair at a point of every class; and every cycle
on the entry `M i j` has a class `l` and a shape of triangle that witness it. The representation
is `CycleCode.IsClassOrder.rep`, and the main result is `IntegralAtom.representable_of_classOrder`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

/-- The points of `m` dense classes: a class below `m` and a rational number. -/
def ClassPoint (m : ℕ) : Type := {x : ℕ × ℚ // x.1 < m}

namespace ClassPoint

variable {m : ℕ}

/-- The class of a point. -/
def cls (x : ClassPoint m) : ℕ := x.val.1

theorem cls_lt (x : ClassPoint m) : x.cls < m := x.property

/-- The position of a point in the real numbers: the point `(i, q)` is at `q + i * √2`. -/
noncomputable def pos (x : ClassPoint m) : ℝ := x.val.2 + x.val.1 * √2

theorem pos_injective : Function.Injective (pos (m := m)) := by
  intro x y h
  have key {i j : ℕ} {p q : ℚ} (h : (p : ℝ) + i * √2 = q + j * √2) : i = j ∧ p = q := by
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      have : (p : ℝ) = q := by linarith
      exact_mod_cast this
    · have hne : (i : ℝ) - j ≠ 0 := fun h0 => hij (by exact_mod_cast sub_eq_zero.mp h0)
      have h2 : √2 = ((q - p) / ((i : ℚ) - j) : ℚ) := by
        push_cast
        rw [eq_div_iff hne]
        linarith
      exact absurd h2 (irrational_sqrt_two.ne_rat _)
  obtain ⟨h₁, h₂⟩ := key h
  exact Subtype.ext (Prod.ext h₁ h₂)

/-- Between two real numbers there is a point of every class. -/
theorem exists_between {i : ℕ} (hi : i < m) {l u : ℝ} (h : l < u) :
    ∃ z : ClassPoint m, z.cls = i ∧ l < z.pos ∧ z.pos < u := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (sub_lt_sub_right h (i * √2))
  refine ⟨⟨(i, q), hi⟩, rfl, ?_, ?_⟩ <;> simp only [pos] <;> linarith

end ClassPoint

namespace CycleCode

variable {C : CycleCode} {m : ℕ} {M : ℕ → ℕ → ℕ}

/-- The conditions on a matrix of atoms under which `m` dense classes of a dense linear order are
a network, where `M i j` is the atom of a point of the class `i` and a greater point of the class
`j`: the entries are diversity atoms; for a pair `x < y` of the classes `i` and `j` and a third
point of the class `l` below `x`, between `x` and `y` or above `y`, the triangle is a cycle; at a
point of the class `i` every atom labels a pair with a greater or a smaller point; and a cycle
`(a, b, M i j)` with diversity atoms `a` and `b` is the triangle of some class `l` and position. -/
def IsClassOrder (C : CycleCode) (m : ℕ) (M : ℕ → ℕ → ℕ) : Prop :=
  0 < m ∧
  (∀ i < m, ∀ j < m, M i j ≠ 0 ∧ M i j < C.k) ∧
  (∀ i < m, ∀ j < m, ∀ l < m, C.cyc (C.conv (M l i)) (M l j) (M i j) = true ∧
    C.cyc (M i l) (M l j) (M i j) = true ∧ C.cyc (M i l) (C.conv (M j l)) (M i j) = true) ∧
  (∀ i < m, ∀ a < C.k, a = 0 ∨ ∃ l < m, M i l = a ∨ C.conv (M l i) = a) ∧
  ∀ i < m, ∀ j < m, ∀ a < C.k, ∀ b < C.k, a = 0 ∨ b = 0 ∨ C.cyc a b (M i j) = false ∨
    ∃ l < m, a = C.conv (M l i) ∧ b = M l j ∨ a = M i l ∧ b = M l j ∨
      a = M i l ∧ b = C.conv (M j l)

instance (C : CycleCode) (m : ℕ) (M : ℕ → ℕ → ℕ) : Decidable (IsClassOrder C m M) := by
  unfold IsClassOrder
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals first
    | infer_instance
    | exact @Nat.decidableBallLT _ _ fun _ _ => @Nat.decidableBallLT _ _ fun _ _ =>
        @Nat.decidableBallLT _ _ fun _ _ => @Nat.decidableBallLT _ _ fun _ _ =>
          @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ <| @instDecidableOr _ _ _ inferInstance

open ClassPoint

/-- The atom of two points of the classes: the entry of the matrix at their classes when the
first is below the second, and its converse when it is above. -/
noncomputable def classLabel (C : CycleCode) (M : ℕ → ℕ → ℕ) (x y : ClassPoint m) : ℕ :=
  if x.pos < y.pos then M x.cls y.cls else if y.pos < x.pos then C.conv (M y.cls x.cls) else 0

theorem classLabel_self (x : ClassPoint m) : classLabel C M x x = 0 := by simp [classLabel]

theorem classLabel_of_lt {x y : ClassPoint m} (h : x.pos < y.pos) :
    classLabel C M x y = M x.cls y.cls := ite_eq_left h

theorem classLabel_of_gt {x y : ClassPoint m} (h : y.pos < x.pos) :
    classLabel C M x y = C.conv (M y.cls x.cls) := by
  simp [classLabel, h, not_lt.mpr h.le]

namespace IsClassOrder

theorem entry_lt (h : IsClassOrder C m M) (x y : ClassPoint m) : M x.cls y.cls < C.k :=
  (h.2.1 _ x.cls_lt _ y.cls_lt).2

variable (hC : C.Lawful) (h : IsClassOrder C m M)
include hC h

theorem label_lt (x y : ClassPoint m) : classLabel C M x y < C.k := by
  rcases lt_trichotomy x.pos y.pos with hxy | hxy | hxy
  · rw [classLabel_of_lt hxy]
    exact h.entry_lt x y
  · rw [pos_injective hxy, classLabel_self]
    exact hC.pos
  · rw [classLabel_of_gt hxy]
    exact hC.conv_lt (h.entry_lt y x)

theorem label_conv (x y : ClassPoint m) : classLabel C M y x = C.conv (classLabel C M x y) := by
  rcases lt_trichotomy x.pos y.pos with hxy | hxy | hxy
  · rw [classLabel_of_lt hxy, classLabel_of_gt hxy]
  · rw [pos_injective hxy, classLabel_self, hC.conv_zero]
  · rw [classLabel_of_lt hxy, classLabel_of_gt hxy, hC.conv_conv (h.entry_lt y x)]

theorem cyc_of_lt {x y : ClassPoint m} (z : ClassPoint m) (hxy : x.pos < y.pos) :
    C.cyc (classLabel C M x z) (classLabel C M z y) (classLabel C M x y) = true := by
  have htri := h.2.2.1 _ x.cls_lt _ y.cls_lt _ z.cls_lt
  rw [classLabel_of_lt hxy]
  rcases lt_trichotomy z.pos x.pos with hzx | hzx | hzx
  · rw [classLabel_of_gt hzx, classLabel_of_lt (hzx.trans hxy)]
    exact htri.1
  · rw [pos_injective hzx, classLabel_self, classLabel_of_lt hxy]
    exact (hC.cyc_zero_left (h.entry_lt x y) (h.entry_lt x y)).mpr rfl
  rcases lt_trichotomy z.pos y.pos with hzy | hzy | hzy
  · rw [classLabel_of_lt hzx, classLabel_of_lt hzy]
    exact htri.2.1
  · rw [pos_injective hzy, classLabel_self, classLabel_of_lt hxy]
    exact (hC.cyc_zero_right (h.entry_lt x y) (h.entry_lt x y)).mpr rfl
  · rw [classLabel_of_lt (hxy.trans hzy), classLabel_of_gt hzy]
    exact htri.2.2

theorem cyc (x y z : ClassPoint m) :
    C.cyc (classLabel C M x z) (classLabel C M z y) (classLabel C M x y) = true := by
  rcases lt_trichotomy x.pos y.pos with hxy | hxy | hxy
  · exact h.cyc_of_lt hC z hxy
  · rw [pos_injective hxy, classLabel_self, h.label_conv hC y z]
    exact hC.cyc_conv_self (h.label_lt hC y z)
  · have hc := hC.cyc_conv (h.label_lt hC y z) (h.label_lt hC z x) (h.label_lt hC y x)
      (h.cyc_of_lt hC z hxy)
    rwa [← h.label_conv hC, ← h.label_conv hC, ← h.label_conv hC] at hc

theorem wit_of_lt {x y : ClassPoint m} (hxy : x.pos < y.pos) {a b : ℕ} (ha : a < C.k)
    (hb : b < C.k) (hab : C.cyc a b (classLabel C M x y) = true) :
    ∃ z, classLabel C M x z = a ∧ classLabel C M z y = b := by
  have hl := h.label_lt hC x y
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨x, classLabel_self x, (hC.cyc_zero_left hb hl).mp hab⟩
  by_cases hb0 : b = 0
  · subst hb0
    exact ⟨y, (hC.cyc_zero_right ha hl).mp hab, classLabel_self y⟩
  rw [classLabel_of_lt hxy] at hab
  rcases (h.2.2.2.2 _ x.cls_lt _ y.cls_lt a ha b hb).resolve_left ha0 |>.resolve_left hb0
    with hf | ⟨l, hl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact absurd hab (by simp [hf])
  · obtain ⟨z, rfl, -, hz⟩ := exists_between hl (sub_one_lt x.pos)
    exact ⟨z, classLabel_of_gt hz, classLabel_of_lt (hz.trans hxy)⟩
  · obtain ⟨z, rfl, hz₁, hz₂⟩ := exists_between hl hxy
    exact ⟨z, classLabel_of_lt hz₁, classLabel_of_lt hz₂⟩
  · obtain ⟨z, rfl, hz, -⟩ := exists_between hl (lt_add_one y.pos)
    exact ⟨z, classLabel_of_lt (hxy.trans hz), classLabel_of_gt hz⟩

theorem wit (x y : ClassPoint m) (a b : ℕ) (ha : a < C.k) (hb : b < C.k)
    (hab : C.cyc a b (classLabel C M x y) = true) :
    ∃ z, classLabel C M x z = a ∧ classLabel C M z y = b := by
  rcases lt_trichotomy x.pos y.pos with hxy | hxy | hxy
  · exact h.wit_of_lt hC hxy ha hb hab
  · obtain rfl := pos_injective hxy
    rw [classLabel_self] at hab
    obtain rfl := (hC.cyc_zero ha hb).mp hab
    by_cases ha0 : a = 0
    · subst ha0
      exact ⟨x, classLabel_self x, by rw [classLabel_self, hC.conv_zero]⟩
    rcases (h.2.2.2.1 _ x.cls_lt a ha).resolve_left ha0 with ⟨l, hl, hla | hla⟩
    · obtain ⟨z, rfl, hz, -⟩ := exists_between hl (lt_add_one x.pos)
      refine ⟨z, ?_, ?_⟩
      · rw [classLabel_of_lt hz, hla]
      · rw [classLabel_of_gt hz, hla]
    · obtain ⟨z, rfl, -, hz⟩ := exists_between hl (sub_one_lt x.pos)
      refine ⟨z, ?_, ?_⟩
      · rw [classLabel_of_gt hz, hla]
      · rw [classLabel_of_lt hz, ← hla, hC.conv_conv (h.entry_lt z x)]
  · have hab' := hC.cyc_conv ha hb (h.label_lt hC x y) hab
    rw [← h.label_conv hC] at hab'
    obtain ⟨z, hz₁, hz₂⟩ := h.wit_of_lt hC hxy (hC.conv_lt hb) (hC.conv_lt ha) hab'
    refine ⟨z, ?_, ?_⟩
    · rw [h.label_conv hC z x, hz₂, hC.conv_conv ha]
    · rw [h.label_conv hC y z, hz₁, hC.conv_conv hb]

/-- The representation on the classes. -/
noncomputable def rep : C.Rep (ClassPoint m) where
  L := classLabel C M
  lt := h.label_lt hC
  eq_zero_iff x y := by
    refine ⟨fun h0 => ?_, fun hxy => hxy ▸ classLabel_self x⟩
    rcases lt_trichotomy x.pos y.pos with hxy | hxy | hxy
    · rw [classLabel_of_lt hxy] at h0
      exact absurd h0 (h.2.1 _ x.cls_lt _ y.cls_lt).1
    · exact pos_injective hxy
    · rw [classLabel_of_gt hxy, hC.conv_eq_zero_iff (h.entry_lt y x)] at h0
      exact absurd h0 (h.2.1 _ y.cls_lt _ x.cls_lt).1
  cyc := h.cyc hC
  wit := h.wit hC

end IsClassOrder

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when there is a matrix, given by its
rows, that satisfies `CycleCode.IsClassOrder`. -/
theorem representable_of_classOrder {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (t : List (List ℕ))
    (h : decide (CycleCode.IsClassOrder (cycleCode g) t.length
      (fun i j => (t.getD i []).getD j 0)) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  have h := of_decide_eq_true h
  exact (cycleCodeSound g).representable_iff.mpr
    ⟨ClassPoint t.length, ⟨⟨(0, 0), h.1⟩⟩, ⟨h.rep (cycleCodeSound g).lawful⟩⟩

end IntegralAtom

end Cslib.RelationAlgebra
