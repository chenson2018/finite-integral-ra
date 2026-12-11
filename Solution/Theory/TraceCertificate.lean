/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.TraceTables
public import Solution.Theory.TraceSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Trace certificates

This file excludes symmetric labellings `L : X → X → Fin 5` of the pairs of a finite set with
prescribed degrees by a linear *trace certificate*. The labels are `0` (the diagonal), two
middle labels `1` and `2`, a star label `3` with five neighbours at every point, and a far label
`4`. The *profile* of a point is the triple of its degrees at `1`, `2` and `4` (`sample`); the
degrees of all labels are given by the profile (`deg`, `Laws`).

A certificate (`Cert`) gives every pair `(x, y)` a *score* that depends only on the profile of
`x`, the label of `(x, y)` and the intersection table of `(x, y)` (`table`). It is a combination
of the following terms, each of which adds up to zero over all pairs or over the pairs at one
point: the degrees (`Local.size`), the edge balances (`Local.edge`, `Trace.edges`) and the
differences of two trace sums of the same closed walks up to rotation and reflection (`Trace`,
`WalkPair.valid`); plus a normalization `norm` on the diagonal, a bonus per profile and a term that
depends on the number of star neighbours of a far point among the far points (`far`). So the
total score is `|X| * norm` plus the bonus and far terms (`overall`), which are bounded below
using the possible degree sequences of the far graph (`histOK`).

The same holds for the labelling with the middle labels exchanged (`flip`). Bounding the four
scores of a pair in both orientations and both labellings (`Cert.pair`) by `4 * U` then gives a
contradiction when `(|X| + 1) * U < norm` (`impossible`). The bound on pairs is a finite check:
the intersection table of a pair fits a `Problem` given by the two profiles, the label of the
pair and some known bounds of its entries (`Limits`, `World`), and every table that fits it has
a small score (`pairCheck`, evaluated by the kernel). An `Order` collects the data for one size
of `X`, and `Order.impossible` is the resulting theorem.

The certificates and the method are due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Trace

open Finset

/-- The degrees of a point at the labels `1`, `2` and `4`. -/
abbrev Profile := ℕ × ℕ × ℕ

/-- The degrees of all labels at a point with a given profile. -/
def deg (p : Profile) : Fin 5 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => p.1
  | ⟨2, _⟩ => p.2.1
  | ⟨3, _⟩ => 5
  | ⟨_ + 4, _⟩ => p.2.2

/-- The profile after exchanging the labels `1` and `2`. -/
def swapP (p : Profile) : Profile := (p.2.1, p.1, p.2.2)

/-- The exchange of the labels `1` and `2`. -/
def swapC : Fin 5 → Fin 5
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | k => k

/-- The indicator of `k = c`. -/
def mark (k c : Fin 5) : ℤ := if k = c then 1 else 0

/-- A term of a certificate that adds up to zero over the pairs at each point. -/
inductive Local where
  /-- The degree of the label `i` at points of the profile `p`. -/
  | size (p : Profile) (i : Fin 5)
  /-- The edge balance of the label `a` between the labels `i` and `j`, at points of the profile
  `p`. -/
  | edge (p : Profile) (i j a : Fin 5)

/-- The value of a local term on a pair from a point of the profile `p`, with the label `k` and
the table `t`. -/
def Local.cost (r : Local) (p : Profile) (k : Fin 5) (t : Table) : ℤ :=
  match r with
  | .size q i => if p = q then mark k i - mark k 0 * deg q i else 0
  | .edge q i j a => if p = q then mark k i * t.get a j - mark k j * t.get a i else 0

/-- Two words `a b c d` and `e f g h` of closed walks; the term is the difference of their trace
sums. -/
structure WalkPair where
  /-- Letter 1 of the first word. -/
  a : Fin 5
  /-- Letter 2 of the first word. -/
  b : Fin 5
  /-- Letter 3 of the first word. -/
  c : Fin 5
  /-- Letter 4 of the first word. -/
  d : Fin 5
  /-- Letter 1 of the second word. -/
  e : Fin 5
  /-- Letter 2 of the second word. -/
  f : Fin 5
  /-- Letter 3 of the second word. -/
  g : Fin 5
  /-- Letter 4 of the second word. -/
  h : Fin 5

/-- The value of a trace term on a pair with the table `t`. -/
def WalkPair.cost (r : WalkPair) (t : Table) : ℤ :=
  (t.get r.b r.a : ℤ) * t.get r.c r.d - (t.get r.f r.e : ℤ) * t.get r.g r.h

/-- The second word is a rotation or a reflection of the first. -/
def WalkPair.valid (r : WalkPair) : Bool :=
  let w := (r.e, r.f, r.g, r.h)
  w == (r.a, r.b, r.c, r.d) || w == (r.b, r.c, r.d, r.a) || w == (r.c, r.d, r.a, r.b) ||
    w == (r.d, r.a, r.b, r.c) || w == (r.d, r.c, r.b, r.a) || w == (r.c, r.b, r.a, r.d) ||
    w == (r.b, r.a, r.d, r.c) || w == (r.a, r.d, r.c, r.b)

/-- A weighted sum of terms. -/
def terms {α : Type} (f : α → ℤ) (l : List (ℤ × α)) : ℤ :=
  l.foldr (fun a v => a.1 * f a.2 + v) 0

/-- A trace certificate. -/
structure Cert where
  /-- The score of the diagonal pairs. -/
  norm : ℤ
  /-- The local terms with their weights. -/
  localRows : List (ℤ × Local)
  /-- The trace terms with their weights. -/
  traces : List (ℤ × WalkPair)
  /-- The score of a pair at the far label, by the profile: the score `w` for each `(d, w)` in
  the list when the entry `(3, 4)` is `d` (`farSum`). -/
  far : Profile → List (ℕ × ℤ)
  /-- An additional score of the diagonal pair, by the profile. -/
  bonus : Profile → ℤ

/-- The sum of the scores `w` of the pairs `(d, w)` of a list with `d = x`. -/
def farSum (l : List (ℕ × ℤ)) (x : ℕ) : ℤ := l.foldr (fun m v => (if x = m.1 then m.2 else 0) + v) 0

/-- The score of a pair from a point of the profile `p`, with the label `k` and the table `t`. -/
def Cert.score (c : Cert) (p : Profile) (k : Fin 5) (t : Table) : ℤ :=
  c.norm * mark k 0 + terms (fun r => r.cost p k t) c.localRows +
    terms (fun r => r.cost t) c.traces + mark k 0 * c.bonus p +
    mark k 4 * farSum (c.far p) (t.get 3 4)

/-- A function given by a table of values on finitely many profiles, `d` elsewhere. -/
def lookup {α : Type} (d : α) (l : List (Profile × α)) (p : Profile) : α :=
  match l.find? (fun e => e.1 == p) with
  | some e => e.2
  | none => d

/-! ### The identities -/

section Labelling

variable {X : Type*} [Fintype X]

theorem closed_of_valid {L : X → X → Fin 5} (sym : ∀ x y, L x y = L y x) (r : WalkPair)
    (v : r.valid = true) : closed L r.a r.b r.c r.d = closed L r.e r.f r.g r.h := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := r
  simp only [WalkPair.valid, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at v
  have r1 := rotate L a b c d
  have r2 := rotate L b c d a
  have r3 := rotate L c d a b
  have f0 := reflect sym a b c d
  have f1 := rotate L d c b a
  have f2 := rotate L c b a d
  have f3 := rotate L b a d c
  rcases v with ((((((⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl, rfl⟩) |
    ⟨rfl, rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl, rfl⟩) |
    ⟨rfl, rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl, rfl⟩
  · rfl
  · exact r1
  · exact r1.trans r2
  · exact r1.trans (r2.trans r3)
  · exact f0
  · exact f0.trans f1
  · exact f0.trans (f1.trans f2)
  · exact f0.trans (f1.trans (f2.trans f3))

/-- The intersection table of a pair. -/
def table (L : X → X → Fin 5) (x y : X) : Table := Table.ofFn (entry L x y)

/-- The profile of a point. -/
def sample (L : X → X → Fin 5) (x : X) : Profile := (degree L x 1, degree L x 2, degree L x 4)

theorem sumMark (L : X → X → Fin 5) (x : X) (k : Fin 5) :
    (∑ y, mark (L x y) k) = (degree L x k : ℤ) := by
  unfold mark degree
  rw [← Finset.sum_filter]
  simp

theorem raw_value {L : X → X → Fin 5} (sym : ∀ x y, L x y = L y x) (x y : X) (a b : Fin 5) :
    ((table L x y).get a b : ℤ) = hit L x y a b := by
  simp only [table, Table.get_ofFn, value sym]

/-- The labelling is symmetric and the degrees are given by the profiles. -/
structure Laws (L : X → X → Fin 5) : Prop where
  sym : ∀ x y, L x y = L y x
  counts : ∀ x j, degree L x j = deg (sample L x) j

theorem Local.zero {L : X → X → Fin 5} (H : Laws L) (r : Local) (x : X) :
    (∑ y, r.cost (sample L x) (L x y) (table L x y)) = 0 := by
  cases r with
  | size p i =>
    by_cases hp : sample L x = p
    · simp only [Local.cost, hp, ite_true, sum_sub_distrib, ← sum_mul, sumMark, H.counts]
      change (deg p i : ℤ) - 1 * deg p i = 0
      ring
    · simp [Local.cost, hp]
  | edge p i j a =>
    by_cases hp : sample L x = p
    · simp only [Local.cost, hp, ite_true, raw_value H.sym, sum_sub_distrib]
      change (∑ y, adjacency L i x y * hit L x y a j) - (∑ y, adjacency L j x y * hit L x y a i) = 0
      exact sub_eq_zero.mpr (edges H.sym x a i j)
    · simp [Local.cost, hp]

theorem WalkPair.zero {L : X → X → Fin 5} (H : Laws L) (r : WalkPair) (v : r.valid = true) :
    total (fun x y => r.cost (table L x y)) = 0 := by
  simp only [WalkPair.cost, raw_value H.sym]
  exact cycle_zero H.sym (closed_of_valid H.sym r v)

theorem sum_terms {α : Type} (ls : List (ℤ × α)) (f : α → X → ℤ)
    (h : ∀ e ∈ ls, (∑ y, f e.2 y) = 0) : (∑ y, terms (fun z => f z y) ls) = 0 := by
  induction ls with
  | nil => simp [terms]
  | cons e ls ih =>
    have a := h e (by simp)
    have b := ih (fun v m => h v (.tail _ m))
    change (∑ y, (e.1 * f e.2 y + terms (fun z => f z y) ls)) = 0
    rw [sum_add_distrib, ← mul_sum, a, b]
    ring

theorem trace_terms {L : X → X → Fin 5} (H : Laws L) (ls : List (ℤ × WalkPair))
    (h : ∀ e ∈ ls, e.2.valid = true) :
    total (fun x y => terms (fun r => r.cost (table L x y)) ls) = 0 := by
  induction ls with
  | nil => simp [terms, total]
  | cons e ls ih =>
    have a := e.2.zero H (h _ (by simp))
    have b := ih (fun v m => h v (.tail _ m))
    change total (fun x y => e.1 * e.2.cost (table L x y) +
      terms (fun r => r.cost (table L x y)) ls) = 0
    rw [total_add, total_mul, a, b]
    ring

/-- The bonus and far terms of a point. -/
def aux (c : Cert) (L : X → X → Fin 5) (x : X) : ℤ :=
  c.bonus (sample L x) + ∑ y, mark (L x y) 4 * farSum (c.far (sample L x)) ((table L x y).get 3 4)

/-- The total score is `|X| * norm` plus the bonus and far terms. -/
theorem overall (c : Cert) {L : X → X → Fin 5} (H : Laws L) (h : ∀ e ∈ c.traces, e.2.valid = true) :
    total (fun x y => c.score (sample L x) (L x y) (table L x y)) =
      (Fintype.card X : ℤ) * c.norm + ∑ x, aux c L x := by
  have z (x : X) := sum_terms c.localRows (fun r y => r.cost (sample L x) (L x y) (table L x y))
    (fun e _ => e.2.zero H x)
  have q := trace_terms H c.traces h
  unfold total at q ⊢
  unfold Cert.score aux
  have z0 (x : X) : degree L x 0 = 1 := H.counts x 0
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sumMark, z0, Nat.cast_one, mul_one, one_mul,
    z, add_zero, q, sum_const, card_univ, nsmul_eq_mul]
  ring

/-! ### Exchanging the middle labels -/

/-- The labelling with the labels `1` and `2` exchanged. -/
def flip (L : X → X → Fin 5) (x y : X) : Fin 5 := swapC (L x y)

theorem swap_inv (k : Fin 5) : swapC (swapC k) = k := by
  revert k
  decide

theorem swap_eq (k j : Fin 5) : swapC k = j ↔ k = swapC j :=
  ⟨fun z => by rw [← z, swap_inv], fun z => by rw [z, swap_inv]⟩

omit [Fintype X] in
theorem flip_twice (L : X → X → Fin 5) : flip (flip L) = L := by
  funext x y
  exact swap_inv _

theorem flip_degree (L : X → X → Fin 5) (x : X) (k : Fin 5) :
    degree (flip L) x k = degree L x (swapC k) := by
  simp only [degree, flip, swap_eq]

theorem flip_sample (L : X → X → Fin 5) (x : X) : sample (flip L) x = swapP (sample L x) := by
  simp only [sample, flip_degree]
  rfl

theorem flip_entry (L : X → X → Fin 5) (x y : X) (i j : Fin 5) :
    entry (flip L) x y i j = entry L x y (swapC i) (swapC j) := by
  simp only [entry, flip, swap_eq]

theorem Laws.flipped {L : X → X → Fin 5} (H : Laws L) : Laws (flip L) := by
  constructor
  · intro x y
    exact congrArg swapC (H.sym x y)
  · intro x j
    rw [flip_degree, H.counts, flip_sample]
    fin_cases j <;> rfl

/-- The score of a pair. -/
def Cert.point (c : Cert) (L : X → X → Fin 5) (x y : X) : ℤ :=
  c.score (sample L x) (L x y) (table L x y)

/-- The four scores of a pair, in both orientations and both labellings. -/
def Cert.pair (c : Cert) (L : X → X → Fin 5) (x y : X) : ℤ :=
  c.point L x y + c.point L y x + c.point (flip L) x y + c.point (flip L) y x

theorem Cert.reverse (c : Cert) (L : X → X → Fin 5) (x y : X) : c.pair L x y = c.pair L y x := by
  unfold Cert.pair
  ring

theorem Cert.swapped (c : Cert) (L : X → X → Fin 5) (x y : X) :
    c.pair (flip L) x y = c.pair L x y := by
  simp only [Cert.pair, flip_twice]
  ring

/-- The contradiction: bounds on the bonus and far terms of every point in both labellings, and
on the four scores of every pair. -/
theorem impossible (c : Cert) {L : X → X → Fin 5} [Nonempty X] (H : Laws L) (U : ℤ)
    (valid : ∀ e ∈ c.traces, e.2.valid = true)
    (far : ∀ x, -U ≤ aux c L x) (other : ∀ x, -U ≤ aux c (flip L) x)
    (pair : ∀ x y, c.pair L x y ≤ 4 * U) (gap : (Fintype.card X + 1 : ℤ) * U < c.norm) :
    False := by
  have bound (L : X → X → Fin 5) (hh : Laws L) (f : ∀ x, -U ≤ aux c L x) :
      (Fintype.card X : ℤ) * c.norm ≤ (∑ x, ∑ y, c.point L x y) + ∑ _ : X, U := by
    have z := overall c hh valid
    have a := sum_le_sum (s := univ) (fun x _ => f x)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_neg] at a ⊢
    change (∑ x, ∑ y, c.point L x y) = _ at z
    omega
  apply contradict_charge (c.point L) (c.point (flip L)) (fun _ => U) (fun _ => U) c.norm U
    (bound L H far) (bound _ H.flipped other) pair _ gap
  intro _
  omega

end Labelling

/-! ### Bounds on the tables -/

/-- Known facts about the intersection tables: the triples `(k, i, j)` with a positive entry
`(i, j)` in the table of a pair with the label `k` (`enabled`), and bounds of the entries of
the row `3`: `low k j ≤ entry 3 j ≤ high k j`, except that the lower bound of the entry `(3, 4)`
of a pair at the label `4` is `farLow` of the far degree. -/
structure Limits where
  /-- The positive entries. -/
  enabled : Fin 5 → Fin 5 → Fin 5 → Bool
  /-- Lower bounds of the row `3`. -/
  low : Fin 5 → Fin 5 → ℕ
  /-- Upper bounds of the row `3`. -/
  high : Fin 5 → Fin 5 → ℕ
  /-- The lower bound of the entry `(3, 4)` at the label `4`, by the far degree. -/
  farLow : ℕ → ℕ

/-- The lower bound of the entry `(3, j)` of a pair with the label `k` from a point of the
profile `p`. -/
def Limits.sLo (lim : Limits) (p : Profile) (k j : Fin 5) : ℕ :=
  if k = 4 ∧ j = 4 then lim.farLow p.2.2 else lim.low k j

/-- The facts are invariant under the exchange of the middle labels. -/
def Limits.symmetric (lim : Limits) : Bool :=
  decide (∀ k i j, lim.enabled k (swapC i) (swapC j) = lim.enabled (swapC k) i j) &&
  decide (∀ k j, lim.low (swapC k) j = lim.low k (swapC j)) &&
  decide (∀ k j, lim.high (swapC k) j = lim.high k (swapC j))

section World

variable {X : Type*} [Fintype X]

/-- A labelling with the degrees of its profiles and the facts `lim` about its tables. -/
structure World (lim : Limits) (L : X → X → Fin 5) : Prop extends Laws L where
  zero : ∀ x y, L x y = 0 ↔ x = y
  pos : ∀ x y i j, 0 < entry L x y i j ↔ lim.enabled (L x y) i j = true
  sparse : ∀ x y j, lim.sLo (sample L x) (L x y) j ≤ entry L x y 3 j ∧
    entry L x y 3 j ≤ lim.high (L x y) j

theorem swapC_four (k : Fin 5) : swapC k = 4 ↔ k = 4 := by
  revert k
  decide

theorem World.flipped {lim : Limits} (sy : lim.symmetric = true) {L : X → X → Fin 5}
    (w : World lim L) : World lim (flip L) := by
  simp only [Limits.symmetric, Bool.and_eq_true, decide_eq_true_eq] at sy
  obtain ⟨⟨en, lo⟩, hi⟩ := sy
  refine ⟨w.toLaws.flipped, ?_, ?_, ?_⟩
  · intro x y
    change swapC _ = 0 ↔ _
    rw [swap_eq]
    exact w.zero x y
  · intro x y i j
    rw [flip_entry, w.pos, en]
    rfl
  · intro x y j
    rw [flip_entry, flip_sample]
    have u (p : Profile) (k v : Fin 5) : lim.sLo (swapP p) (swapC k) v = lim.sLo p k (swapC v) := by
      unfold Limits.sLo
      by_cases h : k = 4 ∧ swapC v = 4
      · have h' : swapC k = 4 ∧ v = 4 := by
          rw [swapC_four, ← swapC_four v]
          exact h
        simp only [h, h']
        rfl
      · have h' : ¬(swapC k = 4 ∧ v = 4) := by
          rw [swapC_four, ← swapC_four v]
          exact h
        simp only [h, h', ↓reduceIte, lo]
    change lim.sLo (swapP _) (swapC _) j ≤ entry L x y 3 (swapC j) ∧ _ ≤ lim.high (swapC _) j
    rw [u, hi]
    exact w.sparse x y (swapC j)

/-- The lower bound of the entry `(i, j)` of the table of a pair from a point of the profile `p`
to a point of the profile `q` with the label `k`. -/
def cellLo (lim : Limits) (p q : Profile) (k i j : Fin 5) : ℕ :=
  if k = 0 then if i = j then deg q i else 0
  else if i = 3 then lim.sLo p k j else if j = 3 then lim.sLo q k i
  else if lim.enabled k i j then 1 else 0

/-- The upper bound of the entry `(i, j)` (see `cellLo`). -/
def cellHi (lim : Limits) (p q : Profile) (k i j : Fin 5) : ℕ :=
  if k = 0 then if i = j then deg q i else 0
  else if i = 3 then lim.high k j else if j = 3 then lim.high k i
  else if lim.enabled k i j then min (deg q i) (deg p j) else 0

/-- The problem that the table of a pair satisfies. -/
def problem (lim : Limits) (p q : Profile) (k : Fin 5) : Problem :=
  ⟨.ofFn (deg q), .ofFn (deg p), .ofFn (cellLo lim p q k), .ofFn (cellHi lim p q k)⟩

theorem fits_of {t : Table} {g : Problem} (rs : ∀ i, (∑ j, t.get i j) = g.rows.get i)
    (cs : ∀ j, (∑ i, t.get i j) = g.cols.get j)
    (cells : ∀ i j, g.low.get i j ≤ t.get i j ∧ t.get i j ≤ g.high.get i j) : g.Fits t :=
  ⟨Row.ext_get fun j => (Table.cols_get t j).trans (cs j), fun i =>
    ⟨(Row.total_eq _).trans (rs i), (Row.le_iff_get _ _).mpr fun j => (cells i j).1,
      (Row.le_iff_get _ _).mpr fun j => (cells i j).2⟩⟩

theorem World.fits {lim : Limits} {L : X → X → Fin 5} (w : World lim L) (x y : X) :
    (problem lim (sample L x) (sample L y) (L x y)).Fits (table L x y) := by
  apply fits_of
  · intro i
    simp only [table, Table.get_ofFn, problem, Row.get_ofFn]
    exact (margins L x y i).1.trans (w.counts y i)
  · intro j
    simp only [table, Table.get_ofFn, problem, Row.get_ofFn]
    exact (margins L x y j).2.trans (w.counts x j)
  · intro i j
    simp only [problem, table, Table.get_ofFn]
    by_cases k : L x y = 0
    · have xy := (w.zero x y).1 k
      subst y
      simp [cellLo, cellHi, k, diagonal, w.counts]
    by_cases a : i = 3
    · subst i
      simpa [cellLo, cellHi, k] using w.sparse x y j
    by_cases b : j = 3
    · subst j
      rw [transposed]
      simpa [cellLo, cellHi, a, k, w.sym y x] using w.sparse y x i
    by_cases e : lim.enabled (L x y) i j = true
    · simp only [cellLo, cellHi, k, a, b, e, ite_false, ite_true]
      exact ⟨(w.pos _ _ _ _).2 e, le_min ((entry_le_left L x y i j).trans_eq (w.counts y i))
        ((entry_le_right L x y i j).trans_eq (w.counts x j))⟩
    · have z := Nat.eq_zero_of_not_pos (mt (w.pos _ _ _ _).1 e)
      simp [cellLo, cellHi, k, a, b, e, z]

/-- The transposed table. -/
def revT (t : Table) : Table := Table.ofFn fun i j => t.get j i

/-- The table with the middle labels exchanged. -/
def flipT (t : Table) : Table := Table.ofFn fun i j => t.get (swapC i) (swapC j)

/-- The four scores of a pair from a point of the profile `p` to a point of the profile `q`,
with the label `k` and the table `t`. -/
def score (c : Cert) (p q : Profile) (k : Fin 5) (t : Table) : ℤ :=
  c.score p k t + c.score q k (revT t) + c.score (swapP p) (swapC k) (flipT t) +
    c.score (swapP q) (swapC k) (revT (flipT t))

theorem pair_score (c : Cert) {lim : Limits} {L : X → X → Fin 5} (w : World lim L) (x y : X) :
    c.pair L x y = score c (sample L x) (sample L y) (L x y) (table L x y) := by
  have rev (T : X → X → Fin 5) : table T y x = revT (table T x y) := by
    unfold table revT
    congr 1
    funext i j
    simp only [Table.get_ofFn]
    apply transposed
  have fl (x y : X) : table (flip L) x y = flipT (table L x y) := by
    unfold table flipT
    congr 1
    funext i j
    simp only [Table.get_ofFn, flip_entry]
  simp only [Cert.pair, Cert.point, score, rev L, rev (flip L), fl, flip_sample, flip, w.sym y x]

/-! ### Far points -/

/-- The entries `(3, 4)` of the tables of the pairs at the label `4` from `x` are the numbers
`h`, with multiplicity. -/
def FarHist (L : X → X → Fin 5) (x : X) (h : List ℕ) : Prop :=
  ∀ cost : ℕ → ℤ, ∑ y, mark (L x y) 4 * cost (entry L x y 3 4) = (h.map cost).sum

theorem FarHist.flip {L : X → X → Fin 5} {x : X} {h : List ℕ} (f : FarHist L x h) :
    FarHist (flip L) x h := by
  intro cost
  have e (y : X) : mark (Trace.flip L x y) 4 = mark (L x y) 4 := by
    unfold mark Trace.flip
    simp only [swapC_four]
  simp only [e, flip_entry]
  exact f cost

/-- The bonus and far terms of a profile are at least `-U` for every possible list of far
entries `h` (of length the far degree of `p`). -/
def histOK (c : Cert) (U : ℤ) (hists : List (List ℕ)) (p : Profile) : Bool :=
  hists.all fun h => h.length != p.2.2 || decide (-U ≤ c.bonus p + (h.map (farSum (c.far p))).sum)

theorem aux_bound {c : Cert} {U : ℤ} {hists : List (List ℕ)} {L : X → X → Fin 5}
    (x : X) {h : List ℕ} (mem : h ∈ hists) (fh : FarHist L x h)
    (ok : histOK c U hists (sample L x) = true) : -U ≤ aux c L x := by
  have len : h.length = (sample L x).2.2 := by
    have one := fh fun _ => 1
    simp only [mul_one, sumMark, List.map_const', List.sum_replicate, nsmul_eq_mul] at one
    change h.length = degree L x 4
    omega
  have hh := List.all_eq_true.mp ok h mem
  simp only [len, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at hh
  unfold aux
  simp only [table, Table.get_ofFn]
  rw [fh]
  exact hh

/-! ### Scores as polynomials

For the finite checks, the four scores of a pair are expanded once into a polynomial in the
entries of the table (`compile`, `compile_eval`), which is split into terms with positive and
negative coefficients in natural numbers (`split`, `NPoly`), so that the kernel evaluates it on
each table with arithmetic on natural numbers only. -/

/-- A cell of a table. -/
inductive Cell where
  | c00 | c01 | c02 | c03 | c04 | c10 | c11 | c12 | c13 | c14 | c20 | c21 | c22 | c23 | c24
  | c30 | c31 | c32 | c33 | c34 | c40 | c41 | c42 | c43 | c44
  deriving DecidableEq

open Cell in
/-- The entry of a table at a cell. -/
def Cell.get : Cell → Table → ℕ
  | c00, t => t.r0.a | c01, t => t.r0.b | c02, t => t.r0.c | c03, t => t.r0.d | c04, t => t.r0.e
  | c10, t => t.r1.a | c11, t => t.r1.b | c12, t => t.r1.c | c13, t => t.r1.d | c14, t => t.r1.e
  | c20, t => t.r2.a | c21, t => t.r2.b | c22, t => t.r2.c | c23, t => t.r2.d | c24, t => t.r2.e
  | c30, t => t.r3.a | c31, t => t.r3.b | c32, t => t.r3.c | c33, t => t.r3.d | c34, t => t.r3.e
  | c40, t => t.r4.a | c41, t => t.r4.b | c42, t => t.r4.c | c43, t => t.r4.d | c44, t => t.r4.e

open Cell in
/-- The cell `(i, j)`. -/
def cellOf (i j : Fin 5) : Cell :=
  match i.val, j.val with
  | 0, 0 => c00 | 0, 1 => c01 | 0, 2 => c02 | 0, 3 => c03 | 0, _ => c04
  | 1, 0 => c10 | 1, 1 => c11 | 1, 2 => c12 | 1, 3 => c13 | 1, _ => c14
  | 2, 0 => c20 | 2, 1 => c21 | 2, 2 => c22 | 2, 3 => c23 | 2, _ => c24
  | 3, 0 => c30 | 3, 1 => c31 | 3, 2 => c32 | 3, 3 => c33 | 3, _ => c34
  | _, 0 => c40 | _, 1 => c41 | _, 2 => c42 | _, 3 => c43 | _, _ => c44

theorem cellOf_get (t : Table) (i j : Fin 5) : (cellOf i j).get t = t.get i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- A monomial in the entries of a table: an entry, a product of two entries, or the indicator
of an entry with a given value. -/
inductive Term where
  | lin (c : Cell)
  | quad (c d : Cell)
  | ind (c : Cell) (v : ℕ)
  deriving DecidableEq

/-- The value of a monomial on a table. -/
def Term.eval : Term → Table → ℕ
  | .lin c, t => c.get t
  | .quad c d, t => c.get t * d.get t
  | .ind c v, t => if c.get t = v then 1 else 0

/-- A polynomial in the entries of a table with integer coefficients. -/
structure Poly where
  /-- The constant term. -/
  const : ℤ
  /-- The monomials with their coefficients. -/
  terms : List (ℤ × Term)

/-- The value of monomials with integer coefficients. -/
def zsum (t : Table) (l : List (ℤ × Term)) : ℤ := l.foldr (fun m v => m.1 * (m.2.eval t : ℤ) + v) 0

/-- The value of a polynomial on a table. -/
def Poly.eval (P : Poly) (t : Table) : ℤ := P.const + zsum t P.terms

theorem zsum_append (t : Table) (l l' : List (ℤ × Term)) :
    zsum t (l ++ l') = zsum t l + zsum t l' := by
  induction l with
  | nil => simp [zsum]
  | cons a l ih =>
    simp only [zsum, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih]
    ring

/-- The sum of two polynomials. -/
def Poly.add (P Q : Poly) : Poly := ⟨P.const + Q.const, P.terms ++ Q.terms⟩

theorem Poly.eval_add (P Q : Poly) (t : Table) : (P.add Q).eval t = P.eval t + Q.eval t := by
  simp only [Poly.eval, Poly.add, zsum_append]
  ring

/-- The constant terms of the local terms at a point of the profile `p` and a pair with the
label `k`. -/
def localConst (p : Profile) (k : Fin 5) : List (ℤ × Local) → ℤ
  | [] => 0
  | (w, .size q i) :: l =>
    (if p = q then w * (mark k i - mark k 0 * deg q i) else 0) + localConst p k l
  | (_, .edge _ _ _ _) :: l => localConst p k l

/-- The linear terms of the local terms, with the cells moved by `σ`. -/
def localLin (p : Profile) (k : Fin 5) (σ : Fin 5 → Fin 5 → Cell) :
    List (ℤ × Local) → List (ℤ × Term)
  | [] => []
  | (_, .size _ _) :: l => localLin p k σ l
  | (w, .edge q i j a) :: l =>
    (if p = q then (if k = i then [(w, .lin (σ a j))] else []) ++
      (if k = j then [(-w, .lin (σ a i))] else []) else []) ++ localLin p k σ l

/-- The quadratic terms of the trace terms, with the cells moved by `σ`. -/
def traceQuad (σ : Fin 5 → Fin 5 → Cell) : List (ℤ × WalkPair) → List (ℤ × Term)
  | [] => []
  | (w, r) :: l =>
    (w, .quad (σ r.b r.a) (σ r.c r.d)) :: (-w, .quad (σ r.f r.e) (σ r.g r.h)) :: traceQuad σ l

/-- The score of a pair from a point of the profile `p` with the label `k`, on the table whose
entry `(i, j)` is the entry at the cell `σ i j` of the table. -/
def part (c : Cert) (p : Profile) (k : Fin 5) (σ : Fin 5 → Fin 5 → Cell) : Poly where
  const := c.norm * mark k 0 + localConst p k c.localRows + mark k 0 * c.bonus p
  terms := localLin p k σ c.localRows ++ traceQuad σ c.traces ++
    if k = 4 then (c.far p).map fun m => (m.2, .ind (σ 3 4) m.1) else []

theorem part_eval (c : Cert) (p : Profile) (k : Fin 5) (σ : Fin 5 → Fin 5 → Cell) (t T : Table)
    (h : ∀ i j, T.get i j = (σ i j).get t) : (part c p k σ).eval t = c.score p k T := by
  have loc : ∀ l : List (ℤ × Local), terms (fun r => r.cost p k T) l =
      localConst p k l + zsum t (localLin p k σ l) := by
    intro l
    induction l with
    | nil => simp [terms, localConst, localLin, zsum]
    | cons e l ih =>
      obtain ⟨w, r⟩ := e
      simp only [terms, List.foldr_cons] at ih ⊢
      rw [ih]
      cases r with
      | size q i =>
        simp only [localConst, localLin, Local.cost]
        split <;> ring
      | edge q i j a =>
        simp only [localConst, localLin, Local.cost, zsum_append]
        by_cases hp : p = q
        · simp only [hp, ↓reduceIte, mark, h]
          split_ifs <;> simp [zsum, Term.eval] <;> ring
        · simp only [hp, ↓reduceIte, zsum, List.foldr_nil]
          ring
  have tr : ∀ l : List (ℤ × WalkPair), terms (fun r => r.cost T) l = zsum t (traceQuad σ l) := by
    intro l
    induction l with
    | nil => simp [terms, traceQuad, zsum]
    | cons e l ih =>
      obtain ⟨w, r⟩ := e
      simp only [terms, List.foldr_cons, zsum] at ih ⊢
      rw [ih]
      simp only [traceQuad, List.foldr_cons, WalkPair.cost, h, Term.eval]
      push_cast
      ring
  have far (l : List (ℕ × ℤ)) :
      farSum l (T.get 3 4) = zsum t (l.map fun m => (m.2, .ind (σ 3 4) m.1)) := by
    induction l with
    | nil => simp [farSum, zsum]
    | cons e l ih =>
      simp only [farSum, zsum, List.map_cons, List.foldr_cons] at ih ⊢
      rw [ih]
      simp only [Term.eval, h, eq_comm (a := (σ 3 4).get t)]
      split <;> simp
  unfold Cert.score Poly.eval part
  dsimp only
  rw [zsum_append, zsum_append, loc, tr]
  by_cases k4 : k = 4
  · simp only [k4, ↓reduceIte, mark, ← far]
    ring
  · simp only [k4, ↓reduceIte, zsum, List.foldr_nil, mark]
    ring

/-- The four scores of a pair (`score`) as one polynomial. -/
def compile (c : Cert) (p q : Profile) (k : Fin 5) : Poly :=
  ((part c p k fun i j => cellOf i j).add (part c q k fun i j => cellOf j i)).add
    ((part c (swapP p) (swapC k) fun i j => cellOf (swapC i) (swapC j)).add
      (part c (swapP q) (swapC k) fun i j => cellOf (swapC j) (swapC i)))

theorem compile_eval (c : Cert) (p q : Profile) (k : Fin 5) (t : Table) :
    (compile c p q k).eval t = score c p q k t := by
  simp only [compile, Poly.eval_add, score]
  rw [part_eval c p k _ t t (fun i j => (cellOf_get t i j).symm),
    part_eval c q k _ t (revT t) ?_, part_eval c (swapP p) (swapC k) _ t (flipT t) ?_,
    part_eval c (swapP q) (swapC k) _ t (revT (flipT t)) ?_]
  · ring
  · intro i j
    simp only [revT, flipT, Table.get_ofFn, cellOf_get]
  · intro i j
    simp only [flipT, Table.get_ofFn, cellOf_get]
  · intro i j
    simp only [revT, Table.get_ofFn, cellOf_get]

/-- A polynomial with coefficients in natural numbers on both sides of an inequality: the
monomials `pos` with the constant `left` against the monomials `neg` with the constant
`right`. -/
structure NPoly where
  /-- The monomials on the left. -/
  pos : List (ℕ × Term)
  /-- The monomials on the right. -/
  neg : List (ℕ × Term)
  /-- The constant on the left. -/
  left : ℕ
  /-- The constant on the right. -/
  right : ℕ
  deriving DecidableEq

/-- The value of monomials with natural coefficients. -/
def nsum (t : Table) (l : List (ℕ × Term)) : ℕ := l.foldr (fun m v => m.1 * m.2.eval t + v) 0

/-- The inequality on a table. -/
def NPoly.ok (N : NPoly) (t : Table) : Bool :=
  Nat.ble (nsum t N.pos + N.left) (nsum t N.neg + N.right)

/-- The inequality `P ≤ B` with natural coefficients. -/
def split (P : Poly) (B : ℤ) : NPoly where
  pos := P.terms.filterMap fun m => if 0 < m.1 then some (m.1.toNat, m.2) else none
  neg := P.terms.filterMap fun m => if m.1 < 0 then some ((-m.1).toNat, m.2) else none
  left := (P.const - B).toNat
  right := (B - P.const).toNat

theorem split_sound {P : Poly} {B : ℤ} {t : Table} (h : (split P B).ok t = true) :
    P.eval t ≤ B := by
  have parts : ∀ l : List (ℤ × Term), zsum t l =
      (nsum t (l.filterMap fun m => if 0 < m.1 then some (m.1.toNat, m.2) else none) : ℤ) -
      nsum t (l.filterMap fun m => if m.1 < 0 then some ((-m.1).toNat, m.2) else none) := by
    intro l
    induction l with
    | nil => simp [zsum, nsum]
    | cons e l ih =>
      obtain ⟨w, r⟩ := e
      simp only [zsum, List.foldr_cons] at ih ⊢
      rw [ih]
      have cons (x : ℕ × Term) (l : List (ℕ × Term)) :
          nsum t (x :: l) = x.1 * x.2.eval t + nsum t l := rfl
      rcases lt_trichotomy w 0 with hw | rfl | hw
      · have hn : ((-w).toNat : ℤ) = -w := Int.toNat_of_nonneg (by omega)
        simp only [List.filterMap_cons, hw, not_lt.mpr hw.le, ↓reduceIte, cons]
        push_cast
        rw [hn]
        ring
      · simp
      · have hn : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (by omega)
        simp only [List.filterMap_cons, hw, not_lt.mpr hw.le, ↓reduceIte, cons]
        push_cast
        rw [hn]
        ring
  simp only [NPoly.ok, split, Nat.ble_eq] at h
  unfold Poly.eval
  rw [parts]
  omega

/-! ### Pairs -/

/-- `f` holds on the five labels. -/
def allColors (f : Fin 5 → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4

theorem allColors_sound {f : Fin 5 → Bool} (h : allColors f = true) (k : Fin 5) : f k = true := by
  simp only [allColors, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  fin_cases k <;> assumption

/-- The finite check that the four scores of a pair from a point of the profile `p` to a point
of the profile `q` are at most `4 * U`, for every label and every table that fits the problem;
the label `0` only occurs when `p = q`. For each label `k` the list `cases` gives the problem
and the split polynomial, as literals, which are compared with `problem` and `split` once. -/
def pairCheck (lim : Limits) (c : Cert) (U : ℤ) (p q : Profile)
    (cases : List (Fin 5 × Problem × NPoly)) : Bool :=
  allColors fun k => (k == 0 && p != q) ||
    match cases.find? (fun e => e.1 == k) with
    | some (_, g, N) =>
      problem lim p q k == g && split (compile c p q k) (4 * U) == N && g.check N.ok
    | none => false

theorem pair_bound {lim : Limits} {c : Cert} {U : ℤ} {L : X → X → Fin 5} (w : World lim L)
    (x y : X) {cases : List (Fin 5 × Problem × NPoly)}
    (h : pairCheck lim c U (sample L x) (sample L y) cases = true) : c.pair L x y ≤ 4 * U := by
  rw [pair_score c w]
  have hk := allColors_sound h (L x y)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hk
  rcases hk with ⟨z, ne⟩ | ok
  · obtain rfl := (w.zero x y).1 z
    exact absurd rfl ne
  · split at ok
    · rename_i g N _
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨hg, hN⟩, hc⟩ := ok
      rw [← compile_eval]
      apply split_sound
      rw [hN]
      rw [← hg] at hc
      exact Problem.sound hc (w.fits x y)
    · exact absurd ok Bool.false_ne_true

/-- The pair of profiles `(p, q)` is one of the pairs `reps`, up to orientation and the exchange
of the middle labels. -/
def covered (reps : List (Profile × Profile)) (p q : Profile) : Bool :=
  reps.any fun r => r == (p, q) || r == (q, p) || r == (swapP p, swapP q) || r == (swapP q, swapP p)

/-- The pair checks of a list of pairs of profiles. -/
def PairsOK (lim : Limits) (c : Cert) (U : ℤ) : List (Profile × Profile) → Prop
  | [] => True
  | r :: l => (∃ cases, pairCheck lim c U r.1 r.2 cases = true) ∧ PairsOK lim c U l

theorem PairsOK.nil {lim : Limits} {c : Cert} {U : ℤ} : PairsOK lim c U [] := trivial

theorem PairsOK.cons {lim : Limits} {c : Cert} {U : ℤ} {r : Profile × Profile}
    {l : List (Profile × Profile)} {cases : List (Fin 5 × Problem × NPoly)}
    (h : pairCheck lim c U r.1 r.2 cases = true) (t : PairsOK lim c U l) :
    PairsOK lim c U (r :: l) := ⟨⟨cases, h⟩, t⟩

theorem PairsOK.mem {lim : Limits} {c : Cert} {U : ℤ} {reps : List (Profile × Profile)}
    (h : PairsOK lim c U reps) {r : Profile × Profile} (m : r ∈ reps) :
    ∃ cases, pairCheck lim c U r.1 r.2 cases = true := by
  induction reps with
  | nil => simp at m
  | cons a l ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact ih h.2 m

theorem covered_bound {lim : Limits} {c : Cert} {U : ℤ} {reps : List (Profile × Profile)}
    (sy : lim.symmetric = true) (ok : PairsOK lim c U reps) {L : X → X → Fin 5} (w : World lim L)
    (x y : X) (h : covered reps (sample L x) (sample L y) = true) : c.pair L x y ≤ 4 * U := by
  obtain ⟨r, m, e⟩ := List.any_eq_true.mp h
  obtain ⟨cases, hr⟩ := ok.mem m
  simp only [Bool.or_eq_true, beq_iff_eq] at e
  rcases e with ((rfl | rfl) | rfl) | rfl
  · exact pair_bound w x y hr
  · rw [c.reverse L x y]
    exact pair_bound w y x hr
  · rw [← c.swapped L]
    exact pair_bound (w.flipped sy) x y (by rw [flip_sample, flip_sample]; exact hr)
  · rw [c.reverse L x y, ← c.swapped L]
    exact pair_bound (w.flipped sy) y x (by rw [flip_sample, flip_sample]; exact hr)

/-! ### One order -/

/-- The data that excludes labellings of a set of `n` points: the facts `lim`, the certificate
`cert` with the bound `U`, the possible profiles, the possible lists of far entries `hists`
(`FarHist`), and the pairs of profiles `reps` that are checked by `pairCheck`. -/
structure Order where
  /-- Facts about the tables. -/
  lim : Limits
  /-- The certificate. -/
  cert : Cert
  /-- The bound of the scores of a pair. -/
  U : ℤ
  /-- The number of points. -/
  n : ℕ
  /-- The possible profiles. -/
  profiles : List Profile
  /-- The possible lists of far entries. -/
  hists : List (List ℕ)
  /-- The pairs of profiles that are checked. -/
  reps : List (Profile × Profile)

/-- The checks of an order other than the pairs. -/
def Order.check (o : Order) : Bool :=
  o.cert.traces.all (fun e => e.2.valid) && o.lim.symmetric &&
  o.profiles.all (fun p => histOK o.cert o.U o.hists p && histOK o.cert o.U o.hists (swapP p)) &&
  o.profiles.all (fun p => o.profiles.all fun q => covered o.reps p q) &&
  decide ((o.n + 1 : ℤ) * o.U < o.cert.norm)

/-- The checks of the pairs of an order. -/
def Order.Pairs (o : Order) : Prop := PairsOK o.lim o.cert o.U o.reps

/-- No labelling of a set of `o.n` points satisfies the facts of a checked order, when the
profiles of its points are among `o.profiles` and the far entries of its points among
`o.hists`. -/
theorem Order.impossible (o : Order) (check : o.check = true) (pairs : o.Pairs)
    {L : X → X → Fin 5} (w : World o.lim L) (size : Fintype.card X = o.n)
    (allowed : ∀ x, sample L x ∈ o.profiles) (far : ∀ x, ∃ h ∈ o.hists, FarHist L x h) (x₀ : X) :
    False := by
  have : Nonempty X := ⟨x₀⟩
  simp only [Order.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨valid, sy⟩, hist⟩, cover⟩, gap⟩ := check
  apply Trace.impossible o.cert w.toLaws o.U (fun e m => valid e m)
  · intro x
    obtain ⟨h, m, fh⟩ := far x
    exact aux_bound x m fh (hist _ (allowed x)).1
  · intro x
    obtain ⟨h, m, fh⟩ := far x
    refine aux_bound x m fh.flip ?_
    rw [flip_sample]
    exact (hist _ (allowed x)).2
  · intro x y
    exact covered_bound sy pairs w x y (cover _ (allowed x) _ (allowed y))
  · rw [size]
    exact gap

end World

end Trace

end Cslib.RelationAlgebra
