/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Intersection tables and closed walks

For a symmetric labelling `L : X → X → K` of the pairs of a finite set, the *intersection table*
of a pair `(x, y)` counts, for two labels `a` and `b`, the points `z` with `L y z = a` and
`L x z = b` (`entry`). In matrix terms it is an entry of the product of two adjacency matrices
(`hit`, `value`). This file collects the linear identities between such counts that do not
depend on the labelling:

* the rows and columns of a table add up to the degrees of `y` and `x` (`margins`), the table of
  `(x, x)` is diagonal (`diagonal`), and the table of `(y, x)` is the transpose (`transposed`);
* *edge balance*: at a point `x`, counting the edges of a label `a` between the points at `i`
  and the points at `j` from `x` in either direction gives the same number (`edges`);
* *trace identities*: the number of closed walks with the labels `a, b, c, d` is invariant
  under rotation and reflection of the word (`rotate`, `reflect`), and is a sum over pairs of
  products of two entries (`trace_sum`); hence a difference of two such sums vanishes
  (`cycle_zero`);
* `contradict_charge`: two score functions whose sums are large but whose values on every pair
  in both orientations are small cannot exist.

These identities and their use are due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Trace

open Finset Matrix

variable {X K : Type*} [Fintype X] [DecidableEq K]

/-- The adjacency matrix of the label `a`. -/
def adjacency (L : X → X → K) (a : K) : Matrix X X ℤ := fun x y => if L x y = a then 1 else 0

/-- The number of points `z` with `L y z = a` and `L x z = b`, as a product of adjacency
matrices. The first label belongs to the second point. -/
def hit (L : X → X → K) (x y : X) (a b : K) : ℤ :=
  (adjacency L b * adjacency L a) x y

omit [Fintype X] in
theorem adjacency_transpose {L : X → X → K} (h : ∀ x y, L x y = L y x) (a : K) :
    (adjacency L a)ᵀ = adjacency L a := by
  ext x y
  simp only [transpose_apply, adjacency, h y x]

theorem hit_reverse {L : X → X → K} (h : ∀ x y, L x y = L y x) (x y : X) (a b : K) :
    hit L y x a b = hit L x y b a := by
  change ((adjacency L b * adjacency L a)ᵀ) x y = _
  rw [transpose_mul, adjacency_transpose h, adjacency_transpose h]
  rfl

theorem diag_mul {A B : Matrix X X ℤ} (x : X) : (A * B) x x = (Bᵀ * Aᵀ) x x := by
  change ((A * B)ᵀ) x x = _
  rw [transpose_mul]

/-- Edge balance: the edges of the label `a` between the points at `i` and at `j` from `x`,
counted from either side. -/
theorem edges {L : X → X → K} (h : ∀ x y, L x y = L y x) (x : X) (a i j : K) :
    ∑ y, adjacency L i x y * hit L x y a j = ∑ y, adjacency L j x y * hit L x y a i := by
  let A := adjacency L
  have form (i j : K) : ∑ y, adjacency L i x y * hit L x y a j = (A i * (A a * A j)) x x := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro y _
    rw [← hit_reverse h]
    rfl
  rw [form, form, diag_mul, transpose_mul]
  simp only [A, adjacency_transpose h, mul_assoc]

/-- The number of closed walks with the labels `a, b, c, d`. -/
def closed (L : X → X → K) (a b c d : K) : ℤ :=
  Matrix.trace ((adjacency L a * adjacency L b) * (adjacency L c * adjacency L d))

theorem rotate (L : X → X → K) (a b c d : K) : closed L a b c d = closed L b c d a := by
  unfold closed
  rw [mul_assoc, trace_mul_comm (adjacency L a)]
  simp only [mul_assoc]

theorem reflect {L : X → X → K} (h : ∀ x y, L x y = L y x) (a b c d : K) :
    closed L a b c d = closed L d c b a := by
  unfold closed
  rw [← trace_transpose ((adjacency L a * adjacency L b) * (adjacency L c * adjacency L d))]
  simp only [transpose_mul, adjacency_transpose h]

/-- The closed walks as a sum of products of two entries of intersection tables. -/
theorem trace_sum {L : X → X → K} (h : ∀ x y, L x y = L y x) (a b c d : K) :
    closed L a b c d = ∑ x, ∑ y, hit L x y b a * hit L x y c d := by
  unfold closed Matrix.trace
  apply Finset.sum_congr rfl
  intro x _
  change ((_ * _ : Matrix X X ℤ) x x) = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg (fun z => hit L x y b a * z) (hit_reverse h x y d c)

/-! ### Totals over pairs -/

/-- The sum of a function over all pairs. -/
def total (f : X → X → ℤ) : ℤ := ∑ x, ∑ y, f x y

theorem total_add (f g : X → X → ℤ) : total (fun x y => f x y + g x y) = total f + total g := by
  simp [total, sum_add_distrib]

theorem total_mul (q : ℤ) (f : X → X → ℤ) : total (fun x y => q * f x y) = q * total f := by
  simp [total, mul_sum]

/-- A trace identity as a vanishing total. -/
theorem cycle_zero {L : X → X → K} (sym : ∀ x y, L x y = L y x) {a b c d e f g h : K}
    (same : closed L a b c d = closed L e f g h) :
    total (fun x y => hit L x y b a * hit L x y c d - hit L x y f e * hit L x y g h) = 0 := by
  simpa only [total, sum_sub_distrib, ← trace_sum sym, sub_eq_zero] using same

/-- Two score functions `p` and `q` on pairs, with corrections `a` and `b` on points: if each
total is at least `|Y| * lower` but the four values of a pair in both orientations add up to at
most `4 * upper` and the corrections of a point to at most `2 * upper`, then
`(|Y| + 1) * upper < lower` is impossible. -/
theorem contradict_charge {Y : Type*} [Fintype Y] [Nonempty Y]
    (p q : Y → Y → ℤ) (a b : Y → ℤ) (lower upper : ℤ)
    (first : (Fintype.card Y : ℤ) * lower ≤ (∑ x, ∑ y, p x y) + ∑ x, a x)
    (second : (Fintype.card Y : ℤ) * lower ≤ (∑ x, ∑ y, q x y) + ∑ x, b x)
    (pair : ∀ x y, p x y + p y x + q x y + q y x ≤ 4 * upper)
    (aux : ∀ x, a x + b x ≤ 2 * upper)
    (gap : (Fintype.card Y + 1 : ℤ) * upper < lower) : False := by
  have pp := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ => pair x y))
  have aa := sum_le_sum (s := univ) (fun x _ => aux x)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at pp aa
  rw [show (∑ x, ∑ y, p y x) = ∑ x, ∑ y, p x y from sum_comm,
    show (∑ x, ∑ y, q y x) = ∑ x, ∑ y, q x y from sum_comm] at pp
  have pos : 0 < (Fintype.card Y : ℤ) := by exact_mod_cast Fintype.card_pos
  have bad := mul_lt_mul_of_pos_left gap pos
  linarith

/-- The number of points at the label `c` from `x`. -/
def degree (L : X → X → K) (x : X) (c : K) : ℕ := (univ.filter fun z => L x z = c).card

/-- The intersection table of `(x, y)`: the number of points `z` with `L y z = a` and
`L x z = b`. -/
def entry (L : X → X → K) (x y : X) (a b : K) : ℕ :=
  (univ.filter fun z => L y z = a ∧ L x z = b).card

theorem value {L : X → X → K} (symm : ∀ u v, L u v = L v u) (x y : X) (a b : K) :
    (entry L x y a b : ℤ) = hit L x y a b := by
  simp only [entry, Finset.card_filter, Nat.cast_sum, hit, Matrix.mul_apply]
  apply sum_congr rfl
  intro z _
  by_cases h : L y z = a <;> by_cases g : L x z = b <;> simp [adjacency, symm z y, h, g]

theorem margins [Fintype K] (L : X → X → K) (x y : X) (a : K) :
    (∑ b, entry L x y a b) = degree L y a ∧ (∑ b, entry L x y b a) = degree L x a := by
  simp only [entry, degree, Finset.card_filter]
  constructor
  · rw [sum_comm]
    apply sum_congr rfl
    intro z _
    by_cases h : L y z = a <;> simp [h]
  · rw [sum_comm]
    apply sum_congr rfl
    intro z _
    by_cases h : L x z = a <;> simp [h]

theorem diagonal (L : X → X → K) (x : X) (a b : K) :
    entry L x x a b = if a = b then degree L x a else 0 := by
  by_cases h : a = b
  · subst b
    simp [entry, degree]
  · simp [entry, h, show ∀ z, ¬(L x z = a ∧ L x z = b) from fun z ⟨i, j⟩ => h (i.symm.trans j)]

theorem transposed (L : X → X → K) (x y : X) (a b : K) : entry L y x a b = entry L x y b a := by
  simp only [entry, and_comm]

theorem entry_le_left (L : X → X → K) (x y : X) (a b : K) : entry L x y a b ≤ degree L y a :=
  card_le_card fun _ hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩

theorem entry_le_right (L : X → X → K) (x y : X) (a b : K) : entry L x y a b ≤ degree L x b :=
  card_le_card fun _ hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.2⟩

end Trace

end Cslib.RelationAlgebra
