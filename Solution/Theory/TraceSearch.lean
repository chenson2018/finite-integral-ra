/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Search over tables with given margins

A `Table` is a 5 × 5 matrix of natural numbers, stored as five `Row`s. A `Problem` prescribes
the row sums, the column sums and a lower and an upper bound for every entry; a table `Fits` the
problem when it satisfies all of them. `Problem.check g p` enumerates the tables that fit `g`
row by row, bounding each row by the bounds and by what is left of the column sums, and
evaluates the Boolean `p` on each of them; `Problem.sound` says that then `p` holds on every
table that fits `g`. The check is evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Trace

/-- A row of five natural numbers. -/
structure Row where
  /-- Entry `0`. -/
  a : ℕ
  /-- Entry `1`. -/
  b : ℕ
  /-- Entry `2`. -/
  c : ℕ
  /-- Entry `3`. -/
  d : ℕ
  /-- Entry `4`. -/
  e : ℕ
  deriving DecidableEq

namespace Row

/-- The entry `j` of a row. -/
def get (v : Row) : Fin 5 → ℕ
  | ⟨0, _⟩ => v.a
  | ⟨1, _⟩ => v.b
  | ⟨2, _⟩ => v.c
  | ⟨3, _⟩ => v.d
  | ⟨_ + 4, _⟩ => v.e

/-- The row with the entries `v j`. -/
def ofFn (v : Fin 5 → ℕ) : Row := ⟨v 0, v 1, v 2, v 3, v 4⟩

theorem get_ofFn (v : Fin 5 → ℕ) (j : Fin 5) : (ofFn v).get j = v j := by
  fin_cases j <;> rfl

/-- The sum of the entries. -/
def total (v : Row) : ℕ := v.a + v.b + v.c + v.d + v.e

/-- Entrywise order, as a Boolean. -/
def le (u v : Row) : Bool := u.a ≤ v.a && u.b ≤ v.b && u.c ≤ v.c && u.d ≤ v.d && u.e ≤ v.e

/-- Entrywise difference (truncated). -/
def sub (u v : Row) : Row := ⟨u.a - v.a, u.b - v.b, u.c - v.c, u.d - v.d, u.e - v.e⟩

/-- Entrywise sum. -/
def add (u v : Row) : Row := ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d, u.e + v.e⟩

/-- Entrywise minimum. -/
def min (u v : Row) : Row :=
  ⟨Nat.min u.a v.a, Nat.min u.b v.b, Nat.min u.c v.c, Nat.min u.d v.d, Nat.min u.e v.e⟩

theorem le_iff (u v : Row) :
    u.le v = true ↔ u.a ≤ v.a ∧ u.b ≤ v.b ∧ u.c ≤ v.c ∧ u.d ≤ v.d ∧ u.e ≤ v.e := by
  simp [le, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem add_sub (u v : Row) : (u.add v).sub u = v := by
  cases u
  cases v
  simp [add, sub]

theorem le_add (u v : Row) : u.le (u.add v) = true := by
  simp [le_iff, add]

theorem le_min {u v w : Row} (h : u.le v = true) (k : u.le w = true) : u.le (v.min w) = true := by
  rw [le_iff] at h k ⊢
  simp only [min, Nat.min_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split <;> omega

theorem sum_five (v : Fin 5 → ℕ) : ∑ j, v j = v 0 + v 1 + v 2 + v 3 + v 4 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem total_eq (r : Row) : r.total = ∑ j, r.get j := by
  rw [sum_five]
  rfl

theorem le_iff_get (u v : Row) : u.le v = true ↔ ∀ j, u.get j ≤ v.get j := by
  rw [le_iff]
  constructor
  · rintro ⟨a, b, c, d, e⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4⟩

theorem ext_get {u v : Row} (h : ∀ j, u.get j = v.get j) : u = v := by
  obtain ⟨_, _, _, _, _⟩ := u
  obtain ⟨_, _, _, _, _⟩ := v
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  have := h 4
  simp_all [get]

theorem get_add (u v : Row) (j : Fin 5) : (u.add v).get j = u.get j + v.get j := by
  fin_cases j <;> rfl

end Row

/-- A 5 × 5 table of natural numbers, by rows. -/
structure Table where
  /-- Row `0`. -/
  r0 : Row
  /-- Row `1`. -/
  r1 : Row
  /-- Row `2`. -/
  r2 : Row
  /-- Row `3`. -/
  r3 : Row
  /-- Row `4`. -/
  r4 : Row
  deriving DecidableEq

namespace Table

/-- The row `i` of a table. -/
def row (t : Table) : Fin 5 → Row
  | ⟨0, _⟩ => t.r0
  | ⟨1, _⟩ => t.r1
  | ⟨2, _⟩ => t.r2
  | ⟨3, _⟩ => t.r3
  | ⟨_ + 4, _⟩ => t.r4

/-- The entry `(i, j)` of a table. -/
def get (t : Table) (i j : Fin 5) : ℕ := (t.row i).get j

/-- The table with the entries `v i j`. -/
def ofFn (v : Fin 5 → Fin 5 → ℕ) : Table :=
  ⟨.ofFn (v 0), .ofFn (v 1), .ofFn (v 2), .ofFn (v 3), .ofFn (v 4)⟩

theorem get_ofFn (v : Fin 5 → Fin 5 → ℕ) (i j : Fin 5) : (ofFn v).get i j = v i j := by
  fin_cases i <;> apply Row.get_ofFn

/-- The column sums. -/
def cols (t : Table) : Row := t.r0.add (t.r1.add (t.r2.add (t.r3.add t.r4)))

theorem cols_get (t : Table) (j : Fin 5) : t.cols.get j = ∑ i, t.get i j := by
  rw [Row.sum_five]
  simp only [cols, Row.get_add, get, row, add_assoc]

end Table

/-- Row sums, column sums and bounds of the entries of a table. -/
structure Problem where
  /-- The row sums. -/
  rows : Row
  /-- The column sums. -/
  cols : Row
  /-- Lower bounds of the entries. -/
  low : Table
  /-- Upper bounds of the entries. -/
  high : Table
  deriving DecidableEq

/-- A row with sum `n` between `lo` and `hi`. -/
def Row.Ok (r : Row) (n : ℕ) (lo hi : Row) : Prop := r.total = n ∧ lo.le r = true ∧ r.le hi = true

/-- A table that satisfies a problem. -/
def Problem.Fits (g : Problem) (t : Table) : Prop :=
  t.cols = g.cols ∧ ∀ i, (t.row i).Ok (g.rows.get i) (g.low.row i) (g.high.row i)

/-- `p` holds on all numbers from `lo` to `hi`. -/
def boundedAll (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec true (fun i acc => acc && p (lo + i)) (hi + 1 - lo)

theorem boundedAll_sound {lo hi p v} (h : boundedAll lo hi p = true) (hl : lo ≤ v) (hh : v ≤ hi) :
    p v = true := by
  unfold boundedAll at h
  generalize hn : hi + 1 - lo = n at h
  have lt : v < lo + n := by omega
  clear hn hh
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨prev, last⟩ := Bool.and_eq_true_iff.mp h
    by_cases z : v = lo + n
    · simpa [z] using last
    · exact ih prev (by omega)

/-- `p` holds on all rows with sum `n` between `lo` and `hi`. -/
def rowAll (n : ℕ) (lo hi : Row) (p : Row → Bool) : Bool :=
  boundedAll lo.a (Nat.min hi.a (n - lo.b - lo.c - lo.d - lo.e)) fun a =>
  boundedAll lo.b (Nat.min hi.b (n - a - lo.c - lo.d - lo.e)) fun b =>
  boundedAll lo.c (Nat.min hi.c (n - a - b - lo.d - lo.e)) fun c =>
  boundedAll lo.d (Nat.min hi.d (n - a - b - c - lo.e)) fun d =>
  let e := n - a - b - c - d
  if a + b + c + d + e = n ∧ lo.e ≤ e ∧ e ≤ hi.e then p ⟨a, b, c, d, e⟩ else true

theorem rowAll_sound {n lo hi p r} (check : rowAll n lo hi p = true) (ok : r.Ok n lo hi) :
    p r = true := by
  obtain ⟨sum, lower, upper⟩ := ok
  rcases r with ⟨a, b, c, d, e⟩
  rw [Row.le_iff] at lower upper
  obtain ⟨la, lb, lc, ld, le⟩ := lower
  obtain ⟨ha, hb, hc, hd, he⟩ := upper
  change a + b + c + d + e = n at sum
  simp only at la lb lc ld le ha hb hc hd he
  have one := boundedAll_sound check la (Nat.le_min.mpr ⟨ha, by omega⟩)
  have two := boundedAll_sound one lb (Nat.le_min.mpr ⟨hb, by omega⟩)
  have three := boundedAll_sound two lc (Nat.le_min.mpr ⟨hc, by omega⟩)
  have four := boundedAll_sound three ld (Nat.le_min.mpr ⟨hd, by omega⟩)
  have last : n - a - b - c - d = e := by omega
  simp only [last] at four
  simpa [sum, le, he] using four

/-- The check of `p` on every table that fits `g`, by enumerating the rows one after the other
within the bounds and what is left of the column sums. -/
def Problem.check (g : Problem) (p : Table → Bool) : Bool :=
  rowAll g.rows.a g.low.r0 (g.high.r0.min g.cols) fun u =>
  let c₁ := g.cols.sub u
  rowAll g.rows.b g.low.r1 (g.high.r1.min c₁) fun v =>
  let c₂ := c₁.sub v
  rowAll g.rows.c g.low.r2 (g.high.r2.min c₂) fun w =>
  let c₃ := c₂.sub w
  rowAll g.rows.d g.low.r3 (g.high.r3.min c₃) fun z =>
  let last := c₃.sub z
  if last.total = g.rows.e ∧ g.low.r4.le last = true ∧ last.le g.high.r4 = true then
    p ⟨u, v, w, z, last⟩
  else true

theorem Problem.sound {g : Problem} {p t} (cert : g.check p = true) (fit : g.Fits t) :
    p t = true := by
  obtain ⟨col, rows⟩ := fit
  rcases t with ⟨u, v, w, z, l⟩
  obtain ⟨su, lu, hu⟩ : u.Ok g.rows.a g.low.r0 g.high.r0 := rows 0
  obtain ⟨sv, lv, hv⟩ : v.Ok g.rows.b g.low.r1 g.high.r1 := rows 1
  obtain ⟨sw, lw, hw⟩ : w.Ok g.rows.c g.low.r2 g.high.r2 := rows 2
  obtain ⟨sz, lz, hz⟩ : z.Ok g.rows.d g.low.r3 g.high.r3 := rows 3
  obtain ⟨sl, ll, hl⟩ : l.Ok g.rows.e g.low.r4 g.high.r4 := rows 4
  change Table.cols ⟨u, v, w, z, l⟩ = g.cols at col
  simp only [Table.cols] at col
  unfold Problem.check at cert
  rw [← col] at cert
  have one := rowAll_sound cert ⟨su, lu, Row.le_min hu (Row.le_add _ _)⟩
  simp only [Row.add_sub] at one
  have two := rowAll_sound one ⟨sv, lv, Row.le_min hv (Row.le_add _ _)⟩
  simp only [Row.add_sub] at two
  have three := rowAll_sound two ⟨sw, lw, Row.le_min hw (Row.le_add _ _)⟩
  simp only [Row.add_sub] at three
  have four := rowAll_sound three ⟨sz, lz, Row.le_min hz (Row.le_add _ _)⟩
  simp only [Row.add_sub] at four
  simpa [sl, ll, hl] using four

end Trace

end Cslib.RelationAlgebra
